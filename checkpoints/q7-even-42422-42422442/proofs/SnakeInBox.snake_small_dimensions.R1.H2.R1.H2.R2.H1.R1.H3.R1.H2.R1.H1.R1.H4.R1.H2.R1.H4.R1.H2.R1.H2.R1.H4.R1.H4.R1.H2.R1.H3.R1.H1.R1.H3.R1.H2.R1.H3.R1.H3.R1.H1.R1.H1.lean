import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s35089 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 57349) (lf 57349)) (node (lf 125905692565637) (lf 8855337954478412857360) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 14161084424) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129453998121) (lf 8781695105466144456742) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 110512261177481) (lf 3359067) (lf 110512261177481) (lf 110512261177481)) (node (lf 15906218155) (lf 109963645616186) (lf 15906218155) (lf 15906218155)) (node (lf 53331750363153) (lf 8781388844198808289288) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826572574799) (lf 1153052362060709992) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113810124972175) (lf 1135014318145765392) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702322573461) (lf 927843783054671900) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827015) (lf 91268994875406) (lf 1827015) (lf 1827015)) (lf 139104664576181)) (node (node (lf 10671546503) (lf 1008913531397734458) (lf 10671546503) (lf 10671546503)) (node (lf 97926681115941660810297348) (lf 7822257251347178405932) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457315920) (lf 15839002732) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141304358985919))) (node (node (node (lf 1335443) (lf 3309867) (lf 1335443) (lf 1335443)) (node (lf 1892519) (lf 16912449564) (lf 1892519) (lf 1892519)) (node (lf 130306155323589) (lf 116009618112550) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175145129) (lf 129754318340146) (lf 16175145129) (lf 16175145129))) (node (node (lf 10403045515) (lf 3211625) (lf 10403045515) (lf 10403045515)) (node (lf 1564815) (lf 112163608428616) (lf 1564815) (lf 1564815)) (node (lf 114912724066449) (lf 17180983304) (lf 114912724066449) (lf 114912724066449)) (lf 62129856946257)) (node (node (lf 1225023080250834952) (lf 13087752250) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 34638576115755) (lf 954875276826345500) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007691) (lf 738678309751390228) (lf 1007691) (lf 1007691)) (lf 17248887001)) (node (node (lf 1279038238836817932) (lf 1135019269370642508) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 6912811079) (lf 1144016568389730362) (lf 6912811079) (lf 6912811079)) (node (lf 1925349) (lf 140753327358060) (lf 1925349) (lf 1925349)) (lf 1157564759124345056))) (node (node (node (lf 11074084997) (lf 3375425) (lf 11074084997) (lf 11074084997)) (node (lf 15637749927) (lf 98967321215016) (lf 15637749927) (lf 15637749927)) (node (lf 61028331806735) (lf 1826872) (lf 61028331806735) (lf 61028331806735)) (node (lf 15772246187) (lf 134153170223166) (lf 15772246187) (lf 15772246187))) (node (node (lf 80999653353768227677749252) (lf 3506545) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611218065) (lf 138552290541646) (lf 11611218065) (lf 11611218065)) (node (lf 1745107) (lf 10738565132) (lf 1745107) (lf 1745107)) (lf 141303419347177)) (node (node (lf 114909770817673) (lf 16913031292) (lf 114909770817673) (lf 114909770817673)) (node (lf 9224227823600260169882) (lf 1135039055815114780) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1663131) (lf 104463537258516) (lf 1663131) (lf 1663131)) (lf 16980598971)) (node (node (lf 8191210140627843104918) (lf 113259361976336) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99135754527527676485877768) (lf 1135019264605519936) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258149) (lf 114360215797796) (lf 7047258149) (lf 7047258149)) (lf 3178765))) (node (node (node (lf 13355786375) (lf 3244363) (lf 13355786375) (lf 13355786375)) (node (lf 15772000427) (lf 116559775957036) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412365) (lf 7231754255613330292744) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091597) (lf 17181769832) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 918828891447050372) (lf 3359103) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308986035) (lf 1080950779503951900) (lf 16308986035) (lf 16308986035)) (node (lf 9002984002601856041108) (lf 127552744914956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16443662515)) (node (node (lf 46732801187861) (lf 837759151492251678) (lf 46732801187861) (lf 46732801187861)) (node (lf 175926223028280) (lf 9371900839435329765406) (lf 175926223028280) (lf 175926223028280)) (node (lf 14832804045) (lf 1098968479770247204) (lf 14832804045) (lf 14832804045)) (lf 141304224719085)) (node (node (lf 1368227) (lf 756683906530738192) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443769540) (lf 8265069198701746569292) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 93469628776486) (lf 15369543845) (lf 15369543845)) (lf 3178773)))) (node (node (node (node (lf 1106053) (lf 3309861) (lf 1106053) (lf 1106053)) (node (lf 8412526037914533249156) (lf 10603446300) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928820162573) (lf 14161117196) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282128667113555558440) (lf 107763548586026) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 900812293645844612) (lf 3375457) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11611185293) (lf 123157785346106) (lf 11611185293) (lf 11611185293)) (node (lf 114912858317001) (lf 8781397851398063046664) (lf 114912858317001) (lf 114912858317001)) (lf 132507192090831)) (node (node (lf 10671480967) (lf 1597468) (lf 10671480967) (lf 10671480967)) (node (lf 134152566636692) (lf 112155286831132) (lf 134152566636692) (lf 134152566636692)) (node (lf 6510288981) (lf 9529917454) (lf 6510288981) (lf 6510288981)) (lf 16443547861)) (node (node (lf 2080612379) (lf 109964249595968) (lf 2080612379) (lf 2080612379)) (node (lf 112713432342661) (lf 8855446056262632734764) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345375905) (lf 882809991307231294) (lf 141302345375905) (lf 141302345375905)) (lf 9445881521099197104318))) (node (node (node (lf 872488965) (lf 3162419) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 98966650126366) (lf 22542605918217) (lf 22542605918217)) (node (lf 130306155323533) (lf 127557510103144) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449976939) (lf 12751192120) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 3178861) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16040419495) (lf 131954818023496) (lf 16040419495) (lf 16040419495)) (node (lf 132506252353737) (lf 8707908112678497615880) (lf 132506252353737) (lf 132506252353737)) (lf 1657386792662171752)) (node (node (lf 114908697059469) (lf 13423370312) (lf 114908697059469) (lf 114908697059469)) (node (lf 94905178124557991190806554) (lf 1144026463994478620) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827037) (lf 936836693356052500) (lf 1827037) (lf 1827037)) (lf 16376463576)) (node (node (lf 10478164980977407000588) (lf 1135030264486920288) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15503843527) (lf 9298113878533520130106) (lf 15503843527) (lf 15503843527)) (node (lf 1925351) (lf 7674593222366639472676) (lf 1925351) (lf 1925351)) (lf 3227907))) (node (node (node (lf 13221601413) (lf 3506497) (lf 13221601413) (lf 13221601413)) (node (lf 128104447385737) (lf 113260972589096) (lf 128104447385737) (lf 128104447385737)) (node (lf 100949364644900102929432590) (lf 15839420524) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930637) (lf 129755526299716) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 81000834017453136196747268) (lf 3277173) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131952939434128) (lf 138552693194836) (lf 131952939434128) (lf 131952939434128)) (node (lf 1744981) (lf 90169349013516) (lf 1744981) (lf 1744981)) (lf 17248952557)) (node (node (lf 1204243) (lf 17047249022) (lf 1204243) (lf 1204243)) (node (lf 69823350956063) (lf 756691603112132638) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321741) (lf 129752305074196) (lf 6510321741) (lf 6510321741)) (lf 16846315707)) (node (node (lf 123705863954577) (lf 138548129792016) (lf 123705863954577) (lf 123705863954577)) (node (lf 110514274869385) (lf 1144027563506122816) (lf 110514274869385) (lf 110514274869385)) (node (lf 7852564549) (lf 134151425392676) (lf 7852564549) (lf 7852564549)) (lf 3326221))) (node (node (node (lf 7305658333200028598407) (lf 3457357) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772115115) (lf 139649520484396) (lf 15772115115) (lf 15772115115)) (node (lf 62127843434569) (lf 81372987424776) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127590573) (lf 134156391448686) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 43432789794823) (lf 3506559) (lf 43432789794823) (lf 43432789794823)) (node (lf 31339638579237) (lf 1008898681950502940) (lf 31339638579237) (lf 31339638579237)) (node (lf 974937) (lf 17181016076) (lf 974937) (lf 974937)) (lf 68727329415253)) (node (node (lf 10182981059645553156100) (lf 954870333990141982) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 21475369016) (lf 918826688061112360) (lf 21475369016) (lf 21475369016)) (node (lf 778319) (lf 1062940782262845478) (lf 778319) (lf 778319)) (lf 1153060609606975724)) (node (node (lf 29140078370853) (lf 9297915697060171284496) (lf 29140078370853) (lf 29140078370853)) (node (lf 8560262142083443769480) (lf 8265096221399022469198) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927719) (lf 1044926379994841126) (lf 7449927719) (lf 7449927719)) (lf 3326229)))) (node (node (node (node (lf 1597573) (lf 3227943) (lf 1597573) (lf 1597573)) (node (lf 1324114368224616482) (lf 12482723868) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 100344827939109294114947084) (lf 14161133582) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257865) (lf 130853293113386) (lf 15638257865) (lf 15638257865))) (node (node (lf 1006739467) (lf 3490145) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 13422362688) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085573321) (lf 1044909887320424456) (lf 123709085573321) (lf 123709085573321)) (lf 16175194319)) (node (node (lf 1187857) (lf 13087522846) (lf 1187857) (lf 1187857)) (node (lf 11946737814) (lf 139646432968732) (lf 11946737814) (lf 11946737814)) (node (lf 14564368585) (lf 127552879132686) (lf 14564368585) (lf 14564368585)) (lf 139104664461493)) (node (node (lf 3959644179) (lf 113254932701248) (lf 3959644179) (lf 3959644179)) (node (lf 117111747289221) (lf 9371783757939645825076) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746397716005126304) (lf 1062957274937262148) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 141304359002337))) (node (node (node (lf 1409392645) (lf 3309875) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 112160789856286) (lf 57727112241161) (lf 57727112241161)) (node (lf 130306960629901) (lf 14966620196) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449960491) (lf 15838576696) (lf 7449960491) (lf 7449960491))) (node (node (lf 42333143932939) (lf 3162479) (lf 42333143932939) (lf 42333143932939)) (node (lf 16040583311) (lf 116561923440716) (lf 16040583311) (lf 16040583311)) (node (lf 8855446076609906966728) (lf 720654015100207116) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 132507192107241)) (node (node (lf 10805715087) (lf 14228676692) (lf 10805715087) (lf 10805715087)) (node (lf 138001528610987) (lf 1135020364117164060) (lf 138001528610987) (lf 138001528610987)) (node (lf 1810587) (lf 7231862348601457147924) (lf 1810587) (lf 1810587)) (lf 8389615723)) (node (node (lf 10551960982613777399830) (lf 86871082516496) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1646665) (lf 918844280247222336) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 97867541135396) (lf 1925315) (lf 1925315)) (lf 3318163))) (node (node (node (lf 7231862348606289805445) (lf 3195205) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 58827831877675) (lf 138549740404776) (lf 58827831877675) (lf 58827831877675)) (node (lf 131405666967695) (lf 2097235) (lf 131405666967695) (lf 131405666967695)) (node (lf 110016824881924623630630988) (lf 127557308317776) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 95117487743109) (lf 3219847) (lf 95117487743109) (lf 95117487743109)) (node (lf 11289920815357093109794) (lf 139653010145376) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 102762089264516544363790356) (lf 7674593209172499939340) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16175145169)) (node (node (lf 12013707411) (lf 113260637044764) (lf 12013707411) (lf 12013707411)) (node (lf 17114325179) (lf 810734798640676894) (lf 17114325179) (lf 17114325179)) (node (lf 8389369941) (lf 1153025968144105492) (lf 8389369941) (lf 8389369941)) (lf 14020088513050675347548)) (node (node (lf 123156108132496) (lf 837748699420655632) (lf 123156108132496) (lf 123156108132496)) (node (lf 128107132035269) (lf 1144037459110920256) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443580645) (lf 8560226089090658467876) (lf 16443580645) (lf 16443580645)) (lf 3293455))) (node (node (node (lf 9740061023700435124228) (lf 3457359) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926403964965) (lf 112162266251316) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843434513) (lf 10738532360) (lf 62127843434513) (lf 62127843434513)) (node (lf 9298240007368016167084) (lf 1153035866567475262) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9961593097067841052678) (lf 13087408144) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 64324987412517) (lf 837764092583575580) (lf 64324987412517) (lf 64324987412517)) (node (lf 581655) (lf 720657313769357326) (lf 581655) (lf 581655)) (lf 13724936101522781798452)) (node (node (lf 116558232961156) (lf 1144003926154002462) (lf 116558232961156) (lf 116558232961156)) (node (lf 1614019) (lf 1134999473396121640) (lf 1614019) (lf 1614019)) (node (lf 1827023) (lf 11946688562) (lf 1827023) (lf 1827023)) (lf 1153060609204256988)) (node (node (lf 88255274414891845003001860) (lf 7600896307069098344464) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99740291179273090748661770) (lf 9298167936022699835476) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911047) (lf 127554489745446) (lf 16040911047) (lf 16040911047)) (lf 3473693)))) (node (node (node (node (lf 1597575) (lf 3162411) (lf 1597575) (lf 1597575)) (node (lf 1384615) (lf 13825064988) (lf 1384615) (lf 1384615)) (node (lf 114912724082829) (lf 9932890132) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638241481) (lf 140749434191922) (lf 15638241481) (lf 15638241481))) (node (node (lf 9597722763) (lf 3195235) (lf 9597722763) (lf 9597722763)) (node (lf 1958059) (lf 15033172032) (lf 1958059) (lf 1958059)) (node (lf 123709085573265) (lf 127552476479496) (lf 123709085573265) (lf 123709085573265)) (lf 17114718415)) (node (node (lf 44531361882121) (lf 13087703092) (lf 44531361882121) (lf 44531361882121)) (node (lf 1405158271937314856) (lf 1008916274136809500) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1777865) (lf 17181032462) (lf 1777865) (lf 1777865)) (lf 8523800679)) (node (node (lf 12550627475) (lf 1135017070347386952) (lf 12550627475) (lf 12550627475)) (node (lf 8412670170696942895236) (lf 9371864822732938641460) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876647) (lf 1071971071261786192) (lf 876647) (lf 876647)) (lf 17249050865))) (node (node (node (lf 4630683653) (lf 3391803) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 131951999451166) (lf 57728185999369) (lf 57728185999369)) (node (lf 8707854109071898132620) (lf 950373881725190182) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726059) (lf 140753863868472) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740957921293) (lf 3375473) (lf 24740957921293) (lf 24740957921293)) (node (lf 1974445) (lf 139651667968076) (lf 1974445) (lf 1974445)) (node (lf 8855446076609906933904) (lf 6051198665889813790732) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 132507192074449)) (node (node (lf 10805715085) (lf 16107462768) (lf 10805715085) (lf 10805715085)) (node (lf 1126004372998078634) (lf 1144030862041055260) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1728715) (lf 97866467393556) (lf 1728715) (lf 1728715)) (lf 8255332411)) (node (node (lf 105014166282395) (lf 102264245534736) (lf 105014166282395) (lf 105014166282395)) (node (lf 57729796874249) (lf 1135017065582231616) (lf 57729796874249) (lf 57729796874249)) (node (lf 8929278100447367282850) (lf 1044925280483213348) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211529))) (node (node (node (lf 2617368583) (lf 3342661) (lf 2617368583) (lf 2617368583)) (node (lf 90068884532266470469812234) (lf 11543248940) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092566125265038) (lf 1044951125986181200) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127639757) (lf 17181573200) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 774698310208405636) (lf 3441021) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16308936883) (lf 756691601501437980) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 936825693676175372) (lf 134704470204565) (lf 134704470204565)) (lf 7852679219)) (node (node (lf 1220629) (lf 131954482479132) (lf 1220629) (lf 1220629)) (node (lf 1564831) (lf 927828389891932190) (lf 1564831) (lf 1564831)) (node (lf 8389369885) (lf 90170691354660) (lf 8389369885) (lf 8389369885)) (lf 1711436585663037532)) (node (node (lf 319523) (lf 927820693310242832) (lf 319523) (lf 319523)) (node (lf 128106595131529) (lf 8855355999663247949896) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676933) (lf 8781695104366632828964) (lf 15906676933) (lf 15906676933)) (lf 3440913))) (node (node (node (lf 110510650499207) (lf 3391829) (lf 110510650499207) (lf 110510650499207)) (node (lf 1351139264859291660) (lf 131953475846196) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 62128917192781) (lf 140748226887688) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007367613317292) (lf 1153049061915164752) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 113809185431691) (lf 878304191582781456) (lf 113809185431691) (lf 113809185431691)) (node (lf 64325255864341) (lf 1080958476085461020) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777863) (lf 140748226936846) (lf 1777863) (lf 1777863)) (lf 16980549875)) (node (node (lf 116560313360516) (lf 1080971124496269356) (lf 116560313360516) (lf 116560313360516)) (node (lf 46734412161093) (lf 9372026945722454507560) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 12751994942) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884496544365527102)) (node (node (lf 125905692598437) (lf 1008885487811166224) (lf 125905692598437) (lf 125905692598437)) (node (lf 15772278987) (lf 9372081013107238862932) (lf 15772278987) (lf 15772278987)) (node (lf 1908841) (lf 17181229094) (lf 1908841) (lf 1908841)) (lf 3408159))))) (node (node (node (node (node (lf 90117) (lf 3195173) (lf 90117) (lf 90117)) (node (lf 6641602578041397330052) (lf 7600977371862391160848) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 59928551710733) (lf 14966390792) (lf 59928551710733) (lf 59928551710733)) (node (lf 13282160193960349040712) (lf 97867943788586) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 756683911430455428) (lf 3391835) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 95119232770189) (lf 112162668904506) (lf 95119232770189) (lf 95119232770189)) (node (lf 62127843385361) (lf 91268592222216) (lf 62127843385361) (lf 62127843385361)) (lf 69826438324303)) (node (node (lf 13892722831) (lf 1144021517400522768) (lf 13892722831) (lf 13892722831)) (node (lf 134702322458773) (lf 954865381221548060) (lf 134702322458773) (lf 134702322458773)) (node (lf 1630359) (lf 7674593210272011567118) (lf 1630359) (lf 1630359)) (lf 16980549861)) (node (node (lf 1302679) (lf 1080971125435793466) (lf 1302679) (lf 1302679)) (node (lf 97926681115943859833552900) (lf 8265060173910305767468) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 141302345474209) (lf 15973220462) (lf 141302345474209) (lf 141302345474209)) (lf 141304358887615))) (node (node (node (lf 1597587) (lf 3326251) (lf 1597587) (lf 1597587)) (node (lf 15503515783) (lf 17046683676) (lf 15503515783) (lf 15503515783)) (node (lf 114912724033677) (lf 1728672) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638012073) (lf 130853829984306) (lf 15638012073) (lf 15638012073))) (node (node (lf 11476787339) (lf 3228009) (lf 11476787339) (lf 11476787339)) (node (lf 1958079) (lf 113263120072776) (lf 1958079) (lf 1958079)) (node (lf 132506252353741) (lf 1153025967338799112) (lf 132506252353741) (lf 132506252353741)) (lf 62129856913489)) (node (node (lf 79724190736521) (lf 524323) (lf 79724190736521) (lf 79724190736521)) (node (lf 11585104751532957909018) (lf 1008918473160097820) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 614427) (lf 87970862792724) (lf 614427) (lf 614427)) (lf 140753864818904)) (node (node (lf 10478164980977407000588) (lf 1144026468625399884) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13893181639) (lf 9371873833230728282170) (lf 13893181639) (lf 13893181639)) (node (lf 1990885) (lf 140753461575790) (lf 1990885) (lf 1990885)) (lf 3162371))) (node (node (node (lf 13221568645) (lf 3408193) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402121) (lf 102265856147496) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644900102929465414) (lf 14161576004) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023324234301610) (lf 17181425726) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000833945388945089052676) (lf 3539313) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174653609) (lf 139651802185806) (lf 16174653609) (lf 16174653609)) (node (lf 1728707) (lf 1062937482385784844) (lf 1728707) (lf 1728707)) (lf 132507057856721)) (node (node (lf 14026940553) (lf 17046683683) (lf 14026940553) (lf 14026940553)) (node (lf 1564735) (lf 1144046255204073500) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 107762072190996) (lf 2056347) (lf 2056347)) (lf 17114816755)) (node (node (lf 8191210140627843104910) (lf 116557896908816) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485861384) (lf 1008919572671742016) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852630117) (lf 127554355527716) (lf 7852630117) (lf 7852630117)) (lf 3195149))) (node (node (node (lf 10134610055) (lf 3342667) (lf 10134610055) (lf 10134610055)) (node (lf 102815948431499) (lf 123156845821996) (lf 102815948431499) (lf 102815948431499)) (node (lf 62127843434573) (lf 1152998479547695112) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091565) (lf 130857722298476) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 918828891648401540) (lf 3383707) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16308920467) (lf 900812289282998300) (lf 16308920467) (lf 16308920467)) (node (lf 9003002017000365523092) (lf 129751768203276) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16846315699)) (node (node (lf 10182836931262867980292) (lf 878304192522305566) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 175926223028280) (lf 8855446048566051340318) (lf 175926223028280) (lf 175926223028280)) (node (lf 16980353237) (lf 91270202982438) (lf 16980353237) (lf 16980353237)) (lf 141304224653533)) (node (node (lf 1400995) (lf 7527028265980833103888) (lf 1400995) (lf 1400995)) (node (lf 7969930299079227113608) (lf 8855365009061525962828) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9003074085041038983332) (lf 97867675353126) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195157)))) (node (node (node (node (lf 1138821) (lf 3326245) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 11274616860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928551661581) (lf 14966423564) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282160193960348811304) (lf 114360618450986) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 900812294115631238) (lf 3408225) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 15906218149) (lf 131953878499386) (lf 15906218149) (lf 15906218149)) (node (lf 123709085573325) (lf 93467615510536) (lf 123709085573325) (lf 123709085573325)) (lf 16175194347)) (node (node (lf 13892706439) (lf 10603487262) (lf 13892706439) (lf 13892706439)) (node (lf 12819259543) (lf 113254932676636) (lf 12819259543) (lf 12819259543)) (node (lf 5973385289) (lf 936826793187803150) (lf 5973385289) (lf 5973385289)) (lf 16443547829)) (node (node (lf 1946378259) (lf 112163272884288) (lf 1946378259) (lf 1946378259)) (node (lf 125908377215173) (lf 837768491032854580) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746397716005191888) (lf 140750240350270) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 1153061708313116862))) (node (node (node (lf 1409359877) (lf 3195187) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 102265185058846) (lf 57727112241189) (lf 57727112241189)) (node (lf 130306960629957) (lf 134154579869812) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315742795) (lf 13153894456) (lf 7315742795) (lf 7315742795))) (node (node (lf 1155085) (lf 3244397) (lf 1155085) (lf 1155085)) (node (lf 16040583339) (lf 138551887888456) (lf 16040583339) (lf 16040583339)) (node (lf 123709085524113) (lf 8781695088973470040072) (lf 123709085524113) (lf 123709085524113)) (lf 1657386792662171728)) (node (node (lf 88520417992841) (lf 13691805772) (lf 88520417992841) (lf 88520417992841)) (node (lf 105015911276715) (lf 954876376337989660) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810643) (lf 1098966279941685268) (lf 1810643) (lf 1810643)) (lf 17181769944)) (node (node (lf 1279072873654419468) (lf 1135039060579942512) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 13893165191) (lf 9371900854828492554298) (lf 13893165191) (lf 13893165191)) (node (lf 1990887) (lf 8560036937906308562980) (lf 1990887) (lf 1990887)) (lf 3252619))) (node (node (node (lf 11074183301) (lf 3522881) (lf 11074183301) (lf 11074183301)) (node (lf 15637749897) (lf 116559507521576) (lf 15637749897) (lf 15637749897)) (node (lf 100949364644899552838074382) (lf 15839518828) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727060930605) (lf 130855037943876) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 81000834017453136398098436) (lf 3252619) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1466419) (lf 139652204838996) (lf 1466419) (lf 1466419)) (node (lf 64327403610133) (lf 7231862344203410636812) (lf 64327403610133) (lf 64327403610133)) (lf 16175177937)) (node (node (lf 3422724115) (lf 107212987154460) (lf 3422724115) (lf 3422724115)) (node (lf 69823216705567) (lf 6862963501421172195358) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389402717) (lf 130851816718356) (lf 8389402717) (lf 8389402717)) (lf 16846250171)) (node (node (lf 10805821584) (lf 139647641436176) (lf 10805821584) (lf 10805821584)) (node (lf 128107132035271) (lf 1080980466318344256) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564517) (lf 17181212708) (lf 7852564517) (lf 7852564517)) (lf 3162383))) (node (node (node (lf 1122313) (lf 3490125) (lf 1122313) (lf 1122313)) (node (lf 8633913990596238000266) (lf 102266661453876) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535523123217) (lf 1153002877594271752) (lf 44535523123217) (lf 44535523123217)) (node (lf 130307497500845) (lf 17181818990) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9961376916589078724614) (lf 3539327) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 31339638579221) (lf 1080956277062172700) (lf 31339638579221) (lf 31339638579221)) (node (lf 729111) (lf 7674728317161321299980) (lf 729111) (lf 729111)) (lf 64329148440629)) (node (node (lf 117110136283283) (lf 1080971123556745246) (lf 117110136283283) (lf 117110136283283)) (node (lf 1597507) (lf 927833887450071080) (lf 1597507) (lf 1597507)) (node (lf 1040479) (lf 140748629737510) (lf 1040479) (lf 1040479)) (lf 1153060609606975708)) (node (node (lf 88253503491431971867082756) (lf 6862963493724590800912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8560262142083443753096) (lf 8855446074954330406990) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040927463) (lf 104464745218086) (lf 16040927463) (lf 16040927463)) (lf 3375389)))) (node (node (node (node (lf 1138823) (lf 3260711) (lf 1138823) (lf 1138823)) (node (lf 10847144904496058220550) (lf 524316) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344827939107644646129676) (lf 14966439950) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257833) (lf 134151828045866) (lf 15638257833) (lf 15638257833))) (node (node (lf 2885787659) (lf 3514795) (lf 2885787659) (lf 2885787659)) (node (lf 1400999) (lf 13690830912) (lf 1400999) (lf 1400999)) (node (lf 132505178595529) (lf 104462731952136) (lf 132505178595529) (lf 132505178595529)) (lf 17114718443)) (node (node (lf 9346855575561) (lf 13087604776) (lf 9346855575561) (lf 9346855575561)) (node (lf 12752044182) (lf 918844280247222300) (lf 12752044182) (lf 12752044182)) (node (lf 1777877) (lf 129751902421006) (lf 1777877) (lf 1777877)) (lf 139104664330421)) (node (node (lf 10671579283) (lf 138551552344128) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172896167502018) (lf 1008905279020466228) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9445746397715736690848) (lf 140750643003460) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 17249067249))) (node (node (node (lf 2483134469) (lf 3178809) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 113260301500446) (lf 31338833158153) (lf 31338833158153)) (node (lf 8707854109071898132676) (lf 950373881590972452) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960235) (lf 15972810808) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217674763) (lf 3244399) (lf 42334217674763) (lf 42334217674763)) (node (lf 1071961176328683662) (lf 123158993305676) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8265082710607389065360) (lf 78074720927756) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 132507192107217)) (node (node (lf 14026940559) (lf 15033720928) (lf 14026940559) (lf 14026940559)) (node (lf 102816351084699) (lf 1144027563506122780) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827019) (lf 1153011674492731412) (lf 1827019) (lf 1827019)) (lf 8389615675)) (node (node (lf 10551960982613777399822) (lf 92368640737296) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874309) (lf 927851479636181056) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925283) (lf 1153019372147982372) (lf 1925283) (lf 1925283)) (lf 3326211))) (node (node (node (lf 1105927) (lf 3227973) (lf 1105927) (lf 1105927)) (node (lf 10994520700901422022666) (lf 139649252048936) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8781650092566125297862) (lf 2097363) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016382146554406048989228) (lf 129756331606096) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112709673787525) (lf 3375485) (lf 112709673787525) (lf 112709673787525)) (node (lf 11289920812058490978322) (lf 138554572243056) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 102762974726248130400632852) (lf 93467883945996) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 17248952529)) (node (node (lf 12013723795) (lf 116559171977244) (lf 12013723795) (lf 12013723795)) (node (lf 12819325087) (lf 7600896314765679738910) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 1153029266679037972) (lf 6241820701) (lf 6241820701)) (lf 1711436586065756268)) (node (node (lf 123156108132496) (lf 79169132396560) (lf 123156108132496) (lf 123156108132496)) (node (lf 114912455598217) (lf 1135039055815114816) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241477) (lf 8707800041680603316260) (lf 15638241477) (lf 15638241477)) (lf 3326223))) (node (node (node (lf 9740205138888510980100) (lf 3539279) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 59926403964941) (lf 113261777895476) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750395977) (lf 1044923083607834632) (lf 53331750395977) (lf 53331750395977)) (node (lf 8855504637150434525356) (lf 1153051259730493502) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9961593097067773902854) (lf 107212047613968) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 64324987412501) (lf 918828887084204060) (lf 64324987412501) (lf 64324987412501)) (node (lf 974871) (lf 81373390077966) (lf 974871) (lf 974871)) (lf 13724904574675183108148)) (node (node (lf 116560313360530) (lf 1144021518340046878) (lf 116560313360530) (lf 116560313360530)) (node (lf 1630403) (lf 1144006672785080360) (lf 1630403) (lf 1630403)) (node (lf 2089183) (lf 1310776) (lf 2089183) (lf 2089183)) (lf 2089087)) (node (node (lf 88255274414894044026257412) (lf 900799095143661584) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13893214411) (lf 9371954912317672259668) (lf 13893214411) (lf 13893214411)) (node (lf 16040911015) (lf 129753513033766) (lf 16040911015) (lf 16040911015)) (lf 3490077)))) (node (node (node (node (lf 1204363) (lf 3195179) (lf 1204363) (lf 1204363)) (node (lf 11342766215) (lf 14227767324) (lf 11342766215) (lf 11342766215)) (node (lf 130305886871749) (lf 14966489108) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638241449) (lf 104465550524466) (lf 15638241449) (lf 15638241449))) (node (node (lf 10403029131) (lf 3228003) (lf 10403029131) (lf 10403029131)) (node (lf 1564839) (lf 16107044928) (lf 1564839) (lf 1564839)) (node (lf 132505178595473) (lf 129751499767816) (lf 132505178595473) (lf 132505178595473)) (lf 9372026984762366017742)) (node (node (lf 10035389073414974177288) (lf 12482723875) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1405158271937314856) (lf 1080973869248479260) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 761931) (lf 8707800029585975410702) (lf 761931) (lf 761931)) (lf 17248985321)) (node (node (lf 12550627467) (lf 927853686511222860) (lf 12550627467) (lf 12550627467)) (node (lf 8412670172895966150788) (lf 9371900851529957670964) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942183) (lf 1062977066146562152) (lf 942183) (lf 942183)) (lf 17249050849))) (node (node (node (lf 4630814725) (lf 3506491) (lf 4630814725) (lf 4630814725)) (node (lf 11342766245) (lf 138549069316126) (lf 11342766245) (lf 11342766245)) (node (lf 8707854107422429315212) (lf 14161362986) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846282987) (lf 107764890763326) (lf 16846282987) (lf 16846282987))) (node (node (lf 42333143965709) (lf 3408241) (lf 42333143965709) (lf 42333143965709)) (node (lf 1384593) (lf 116562057658446) (lf 1384593) (lf 1384593)) (node (lf 8855446076609772716176) (lf 81373255860236) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16175194345)) (node (node (lf 114909770817677) (lf 16107044931) (lf 114909770817677) (lf 114909770817677)) (node (lf 1126004372998078618) (lf 1080987063388209180) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056403) (lf 1153019371074240532) (lf 2056403) (lf 2056403)) (lf 17114833147)) (node (node (lf 88521357582479) (lf 9664200720) (lf 88521357582479) (lf 88521357582479)) (node (lf 99135754527527676485877828) (lf 927853678659469376) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876069) (lf 140748494667812) (lf 1876069) (lf 1876069)) (lf 3227913))) (node (node (node (lf 9597689991) (lf 3408201) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 109962706092076) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092016033906830) (lf 140753327775852) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127639725) (lf 129757942218856) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918813498284261508) (lf 3473789) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 102816485367955) (lf 86865713807388) (lf 102816485367955) (lf 102816485367955)) (node (lf 9003002018649834406084) (lf 104463000387596) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 7986896947)) (node (node (lf 46731190509587) (lf 138551552344092) (lf 46731190509587) (lf 46731190509587)) (node (lf 2089151) (lf 8265096195010743402526) (lf 2089151) (lf 2089151)) (node (lf 15101305045) (lf 11007164452) (lf 15101305045) (lf 15101305045)) (lf 141304224768245)) (node (node (lf 352291) (lf 1008885487810871312) (lf 352291) (lf 352291)) (node (lf 128107668971721) (lf 8265069196502723313736) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676901) (lf 8781713118765142343716) (lf 15906676901) (lf 15906676901)) (lf 3457297))) (node (node (node (lf 110512261111943) (lf 3424597) (lf 110512261111943) (lf 110512261111943)) (node (lf 1351139264859242508) (lf 138550545711156) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 53331750395921) (lf 90169080578056) (lf 53331750395921) (lf 53331750395921)) (node (lf 1957999) (lf 8781713142954398154832) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 107212047908880) (lf 9731956871) (lf 9731956871)) (node (lf 64324987297813) (lf 837768490630152220) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777815) (lf 90169483231246) (lf 1777815) (lf 1777815)) (lf 16443662549)) (node (node (lf 1237015) (lf 1144021519279570988) (lf 1237015) (lf 1237015)) (node (lf 55531042054213) (lf 9372080988917983051816) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738600517712) (lf 13154648132) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14093884494345342271550)) (node (node (lf 125906229469349) (lf 1080943082922835984) (lf 125906229469349) (lf 125906229469349)) (node (lf 13893197963) (lf 9298240000213807661152) (lf 13893197963) (lf 13893197963)) (node (lf 62129454243881) (lf 8560226090190170095654) (lf 62129454243881) (lf 62129454243881)) (lf 3473695))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 90119) (lf 90119)) (node (lf 8412526040113757855906) (lf 8855355968876922372112) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 59928820162629) (lf 140751649439752) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282160193960349040680) (lf 11408965674) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 900799099506311300) (lf 3490139) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125925) (lf 113262180548666) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192721) (lf 8560036922513145774088) (lf 62128917192721) (lf 62128917192721)) (lf 13503521126143666995278)) (node (node (lf 10671480971) (lf 286748) (lf 10671480971) (lf 10671480971)) (node (lf 134152566751396) (lf 1008908577555300380) (lf 134152566751396) (lf 134152566751396)) (node (lf 999917878626533526) (lf 93468018163726) (lf 999917878626533526) (lf 999917878626533526)) (lf 16980549845)) (node (node (lf 1237127) (lf 1135014320964337722) (lf 1237127) (lf 1237127)) (node (lf 117111747322053) (lf 8855392013067104190508) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709622460577) (lf 16375873652) (lf 123709622460577) (lf 123709622460577)) (lf 1153061709118554334))) (node (node (node (lf 7158066364012550996100) (lf 3391789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 92369580261406) (lf 1384489) (lf 1384489)) (node (lf 130306960662733) (lf 1826976) (lf 130306960662733) (lf 130306960662733)) (node (lf 8855486620552901755048) (lf 134152364916786) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476885643) (lf 3309929) (lf 11476885643) (lf 11476885643)) (node (lf 1958031) (lf 116561655005256) (lf 1958031) (lf 1958031)) (node (lf 123709085556881) (lf 1153029265873731592) (lf 123709085556881) (lf 123709085556881)) (lf 62129722695761)) (node (node (lf 88520417992845) (lf 1335360) (lf 88520417992845) (lf 88520417992845)) (node (lf 11585104751532957843482) (lf 1080976068271767580) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1007643) (lf 10738630676) (lf 1007643) (lf 1007643)) (lf 17181868264)) (node (node (lf 1279072873654468628) (lf 1008922877850550356) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 15503794375) (lf 8265096210403906191418) (lf 15503794375) (lf 15503794375)) (node (lf 1876163) (lf 6272640672762163413028) (lf 1876163) (lf 1876163)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 3440961) (lf 10000375941) (lf 10000375941)) (node (lf 11342749833) (lf 11274813480) (lf 11342749833) (lf 11342749833)) (node (lf 100948774286038799349235726) (lf 14161674320) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941613) (lf 114362363281476) (lf 1941613) (lf 1941613))) (node (node (lf 81000834017446539126980612) (lf 3359091) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174653585) (lf 123159530176596) (lf 16174653585) (lf 16174653585)) (node (lf 1990867) (lf 1071944681640542220) (lf 1990867) (lf 1990867)) (lf 16175177961)) (node (node (lf 14027071633) (lf 17046986878) (lf 14027071633) (lf 14027071633)) (node (lf 35738356244511) (lf 1144052852273938460) (lf 35738356244511) (lf 35738356244511)) (node (lf 9224371956932425629850) (lf 114359142055956) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17114816747)) (node (node (lf 8191210140627843072142) (lf 123154966773776) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 114912455614661) (lf 1080977167783411776) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693637) (lf 129753378816036) (lf 7315693637) (lf 7315693637)) (lf 3244301))) (node (node (node (lf 13355835527) (lf 3375437) (lf 13355835527) (lf 13355835527)) (node (lf 129205167038635) (lf 131952938975276) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535523155985) (lf 720654014831771656) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507057627309) (lf 134156257230956) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 8929061900174174208146) (lf 918826688060915740) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 729171) (lf 130851279847436) (lf 729171) (lf 729171)) (lf 1126034063570387122)) (node (node (lf 10182981059645083369476) (lf 900827138461597726) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 21475369022) (lf 837761893963087912) (lf 21475369022) (lf 21475369022)) (node (lf 16980353229) (lf 11141382182) (lf 16980353229) (lf 16980353229)) (lf 139104664527069)) (node (node (lf 1466531) (lf 7600815242275805528080) (lf 1466531) (lf 1466531)) (node (lf 8560226109437932765320) (lf 8855446073854818779212) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 11140530214) (lf 7449944167) (lf 7449944167)) (lf 3277077)))) (node (node (node (node (lf 1204357) (lf 3162407) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 11543085084) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947140) (lf 950367282910494732) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960214593576) (lf 127554758180906) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 900812294115631236) (lf 3440993) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 15906218125) (lf 138550948364346) (lf 15906218125) (lf 15906218125)) (node (lf 132505178595533) (lf 97865662087176) (lf 132505178595533) (lf 132505178595533)) (lf 16175194343)) (node (node (lf 13892837519) (lf 10940039198) (lf 13892837519) (lf 13892837519)) (node (lf 12752142502) (lf 123151745286172) (lf 12752142502) (lf 12752142502)) (node (lf 6510288969) (lf 107761669537806) (lf 6510288969) (lf 6510288969)) (lf 16443416757)) (node (node (lf 3959660571) (lf 113254932676643) (lf 3959660571) (lf 3959660571)) (node (lf 117111478853765) (lf 7527109350565335220276) (lf 117111478853765) (lf 117111478853765)) (node (lf 8302034753247350751392) (lf 936856485370658884) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 1148555359906676926))) (node (node (node (lf 2483101701) (lf 3227955) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174537) (lf 10603724830) (lf 31338833174537) (lf 31338833174537)) (node (lf 121509793800333) (lf 17181597856) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742763) (lf 13959299128) (lf 7315742763) (lf 7315742763))) (node (node (lf 15944059559947) (lf 3309933) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040419471) (lf 139651399532616) (lf 16040419471) (lf 16040419471)) (node (lf 132505178546321) (lf 1153049057083326472) (lf 132505178546321) (lf 132505178546321)) (lf 1657386792662138960)) (node (node (lf 9731956873) (lf 13826023502) (lf 9731956873) (lf 9731956873)) (node (lf 105015911276699) (lf 1008919572671741980) (lf 105015911276699) (lf 105015911276699)) (node (lf 1810635) (lf 140748226986004) (lf 1810635) (lf 1810635)) (lf 2056315)) (node (node (lf 1302559) (lf 1144052856904466556) (lf 1302559) (lf 1302559)) (node (lf 15503777927) (lf 8855446063959214129210) (lf 15503777927) (lf 15503777927)) (node (lf 1892547) (lf 8781397866791225835556) (lf 1892547) (lf 1892547)) (lf 3285391))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (node (lf 1044928033423917192) (lf 123156577386536) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912858300615) (lf 15973638254) (lf 114912858300615) (lf 114912858300615)) (node (lf 62129722466349) (lf 134153572876356) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112709673787531) (lf 3449251) (lf 112709673787531) (lf 112709673787531)) (node (lf 63225878437907) (lf 131956428636256) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327135043605) (lf 7674584201973245181964) (lf 64327135043605) (lf 64327135043605)) (lf 141303419314385)) (node (node (lf 10134659219) (lf 102265520603164) (lf 10134659219) (lf 10134659219)) (node (lf 1564859) (lf 7822194193255813709854) (lf 1564859) (lf 1564859)) (node (lf 6510321693) (lf 134150351650836) (lf 6510321693) (lf 6510321693)) (lf 9372081034555501134010)) (node (node (lf 123156108132496) (lf 756683904920027152) (lf 123156108132496) (lf 123156108132496)) (node (lf 114912455614601) (lf 1080987063388209216) (lf 114912455614601) (lf 114912455614601)) (node (lf 6778560549) (lf 7674728330355460833316) (lf 6778560549) (lf 6778560549)) (lf 3211535))) (node (node (node (lf 40133315338247) (lf 3359055) (lf 40133315338247) (lf 40133315338247)) (node (lf 1417261) (lf 12080119860) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 738678308946083848) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104127393965) (lf 17181868148) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9961593089371192508422) (lf 1597475) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 64325255864371) (lf 1134999473395925020) (lf 64325255864371) (lf 64325255864371)) (node (lf 778263) (lf 8781587004781436207116) (lf 778263) (lf 778263)) (lf 68727329300565)) (node (node (lf 117110136283269) (lf 1134996726899245086) (lf 117110136283269) (lf 117110136283269)) (node (lf 565315) (lf 1008898681950699560) (lf 565315) (lf 565315)) (node (lf 778271) (lf 11409817642) (lf 778271) (lf 778271)) (lf 1153060609606910172)) (node (node (lf 88255274414894044227608610) (lf 810727102059282448) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1663051) (lf 9298167932724164952142) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 107763280150566) (lf 15638257863) (lf 15638257863)) (lf 3391773)))) (node (node (node (node (lf 1204359) (lf 3309863) (lf 1204359) (lf 1204359)) (node (lf 10847144904496058220550) (lf 13422362652) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724082885) (lf 116009215361044) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108608430249) (lf 17181261866) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 5033271307) (lf 3539297) (lf 5033271307) (lf 5033271307)) (node (lf 1564843) (lf 13825065024) (lf 1564843) (lf 1564843)) (node (lf 114912858284177) (lf 107761266884616) (lf 114912858284177) (lf 114912858284177)) (lf 17114718439)) (node (node (lf 44531361898509) (lf 12080021539) (lf 44531361898509) (lf 44531361898509)) (node (lf 104465551376534) (lf 927851479636181020) (lf 104465551376534) (lf 104465551376534)) (node (lf 15101272265) (lf 130851414065166) (lf 15101272265) (lf 15101272265)) (lf 9298262528114529304756)) (node (node (lf 10671579275) (lf 918844288233209928) (lf 10671579275) (lf 10671579275)) (node (lf 7822338331541218279556) (lf 1144013269854847028) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843877) (lf 1044949473497514064) (lf 843877) (lf 843877)) (lf 17249067233))) (node (node (node (lf 4630618117) (lf 3277113) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999397) (lf 116558836432926) (lf 57728185999397) (lf 57728185999397)) (node (lf 8117504253868195217548) (lf 14161330214) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846266603) (lf 16375513144) (lf 16846266603) (lf 16846266603))) (node (node (lf 15944059559941) (lf 3285391) (lf 15944059559941) (lf 15944059559941)) (node (lf 1417385) (lf 131955086458956) (lf 1417385) (lf 1417385)) (node (lf 8855378520966094717072) (lf 8707502790911056789516) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16175194349)) (node (node (lf 9731940489) (lf 15033983072) (lf 9731940489) (lf 9731940489)) (node (lf 138001260109995) (lf 1080980466318344220) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056415) (lf 91269397528596) (lf 2056415) (lf 2056415)) (lf 8523833459)) (node (node (lf 10551960982613777367054) (lf 94567664025616) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 44535120437257) (lf 1008916274136809536) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990851) (lf 11006312484) (lf 1990851) (lf 1990851)) (lf 3350935))) (node (node (node (lf 1006706695) (lf 3260741) (lf 1006706695) (lf 1006706695)) (node (lf 10994736881380184383522) (lf 98967589650476) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8191291231262545068174) (lf 2097375) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016824868412175078228012) (lf 130855843250256) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 112711552868493) (lf 3391869) (lf 112711552868493) (lf 112711552868493)) (node (lf 12550840499) (lf 139654083887216) (lf 12550840499) (lf 12550840499)) (node (lf 102762974726246480931749908) (lf 97865930522636) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 9445818464107210014928)) (node (node (lf 12013756563) (lf 116561319460892) (lf 12013756563) (lf 12013756563)) (node (lf 17114325179) (lf 7822257243650597011486) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 1153055654958497812) (lf 8389369933) (lf 8389369933)) (lf 1711436586065756252)) (node (node (lf 15033704592) (lf 900799095143366672) (lf 15033704592) (lf 15033704592)) (node (lf 128107668906181) (lf 7600977402648716738632) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241445) (lf 1153035864822644772) (lf 15638241445) (lf 15638241445)) (lf 3375377))) (node (node (node (lf 79791760605864921497911300) (lf 3244369) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 116560312827956) (lf 59926403915789) (lf 59926403915789)) (node (lf 62127843418185) (lf 1062937482117349384) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298240007368015970476) (lf 8707800059272789360708) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 87420906365067) (lf 878288798419763216) (lf 87420906365067) (lf 87420906365067)) (node (lf 31339638464533) (lf 927836086473162780) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777875) (lf 10738581518) (lf 1777875) (lf 1777875)) (lf 112434676543674628493180980)) (node (node (lf 954862087049461892) (lf 1135014319756378152) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1663171) (lf 8265060171711282511912) (lf 1663171) (lf 1663171)) (node (lf 1826975) (lf 127554087092280) (lf 1826975) (lf 1826975)) (lf 14093884496544902529118)) (node (node (lf 99517413531813) (lf 918813493921579024) (lf 99517413531813) (lf 99517413531813)) (node (lf 15772262603) (lf 9298239993616737894484) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 130853024677926) (lf 15503777959) (lf 15503777959)) (lf 3522845)))) (node (node (node (node (lf 1335435) (lf 3244331) (lf 1335435) (lf 1335435)) (node (lf 15503532199) (lf 15033171996) (lf 15503532199) (lf 15503532199)) (node (lf 112713566560397) (lf 140751649538068) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108474212521) (lf 107764085456946) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476770955) (lf 3342691) (lf 11476770955) (lf 11476770955)) (node (lf 1368207) (lf 16912449600) (lf 1368207) (lf 1368207)) (node (lf 123709085556937) (lf 130851011411976) (lf 123709085556937) (lf 123709085556937)) (lf 1974385)) (node (node (lf 1225023080250851340) (lf 12483584058) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 171527639564328) (lf 1135017065582231580) (lf 171527639564328) (lf 171527639564328)) (node (lf 1007709) (lf 8781587005880947834894) (lf 1007709) (lf 1007709)) (lf 17248985305)) (node (node (lf 837756402512576650) (lf 954875284275494988) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1630279) (lf 927843783054721082) (lf 1630279) (lf 1630279)) (node (lf 106994141370981130044981282) (lf 140753058922600) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304224686305))) (node (node (node (lf 9463472261) (lf 3522875) (lf 9463472261) (lf 9463472261)) (node (lf 92919941079177) (lf 139648580960286) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854109071898083468) (lf 14966669354) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943819) (lf 127556100358206) (lf 16040943819) (lf 16040943819))) (node (node (lf 42334217707533) (lf 3457393) (lf 42334217707533) (lf 42334217707533)) (node (lf 1974441) (lf 123159127523406) (lf 1974441) (lf 1974441)) (node (lf 696403) (lf 7231790286609372577804) (lf 696403) (lf 696403)) (lf 17248952559)) (node (node (lf 14026940557) (lf 16107724912) (lf 14026940557) (lf 14026940557)) (node (lf 1126004372998013082) (lf 1135030259721961500) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1728667) (lf 9932570644) (lf 1728667) (lf 1728667)) (lf 16980599027)) (node (node (lf 105014166282383) (lf 109960827043856) (lf 105014166282383) (lf 105014166282383)) (node (lf 99135164195684672269221896) (lf 1008918473160097856) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315726437) (lf 104464611000356) (lf 7315726437) (lf 7315726437)) (lf 3293449))) (node (node (node (lf 10134560903) (lf 3424585) (lf 10134560903) (lf 10134560903)) (node (lf 12550774955) (lf 112161729380396) (lf 12550774955) (lf 12550774955)) (node (lf 1712209) (lf 720652915320127496) (lf 1712209) (lf 1712209)) (node (lf 130307900154029) (lf 130857453863016) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7527046280383705464964) (lf 3506557) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 133603213615283) (lf 927828389891653660) (lf 133603213615283) (lf 133603213615283)) (node (lf 8117540287063797563540) (lf 107761535320076) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 111830139851395719213236274)) (node (node (lf 46732801122323) (lf 139651063988252) (lf 46732801122323) (lf 46732801122323)) (node (lf 17114325151) (lf 8855392005370522796062) (lf 17114325151) (lf 17114325151)) (node (lf 15101305037) (lf 1044925284241702948) (lf 15101305037) (lf 15101305037)) (lf 141304224768237)) (node (node (lf 417827) (lf 1080943082922541072) (lf 417827) (lf 417827)) (node (lf 128107132035209) (lf 8855365006862502707272) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547845) (lf 1153051257985663012) (lf 16443547845) (lf 16443547845)) (lf 3490065))) (node (node (node (lf 110510650499205) (lf 3473749) (lf 110510650499205) (lf 110510650499205)) (node (lf 11611234469) (lf 139650057355316) (lf 11611234469) (lf 11611234469)) (node (lf 62127843418129) (lf 7231862342004387381256) (lf 62127843418129) (lf 62127843418129)) (node (lf 69826572574827) (lf 1153051260938453072) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 113809185431687) (lf 918841536031588368) (lf 113809185431687) (lf 113809185431687)) (node (lf 99517816152213) (lf 98960341893148) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728711) (lf 7674584203072756809742) (lf 1728711) (lf 1728711)) (lf 16443662517)) (node (node (lf 10671546515) (lf 1135014320561684532) (lf 10671546515) (lf 10671546515)) (node (lf 97926090784102505085681668) (lf 7822230229749414133804) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401457348696) (lf 13959954512) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 115457101795695841518534718)) (node (node (lf 99517413499013) (lf 7527172381168909221904) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 9372026976508780085344) (lf 1679437) (lf 1679437)) (node (lf 62129454227529) (lf 1153035864956862502) (lf 62129454227529) (lf 62129454227529)) (lf 3490079))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260709) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 8855364976076177129488) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535388872717) (lf 950340894631034892) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807456308923179341512744) (lf 104465013653546) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7379454313395251101828) (lf 3318163) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 130303739125901) (lf 116560715481146) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553901283135817486237712) (lf 8707610875103090622472) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 13503584176538450182222)) (node (node (lf 13892706443) (lf 1335324) (lf 13892706443) (lf 13892706443)) (node (lf 134152566751380) (lf 1080966172666970140) (lf 134152566751380) (lf 134152566751380)) (node (lf 1777753) (lf 97866064740366) (lf 1777753) (lf 1777753)) (lf 16980549813)) (node (node (lf 1269787) (lf 1144021520219095098) (lf 1269787) (lf 1269787)) (node (lf 125907840344261) (lf 9371900847131911159852) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345441441) (lf 2097312) (lf 141302345441441) (lf 141302345441441)) (lf 1153061709118423230))) (node (node (node (lf 1089541) (lf 3457325) (lf 1089541) (lf 1089541)) (node (lf 31338833174565) (lf 94568603549726) (lf 31338833174565) (lf 31338833174565)) (node (lf 121510062301325) (lf 116011631378500) (lf 121510062301325) (lf 121510062301325)) (node (lf 1925227) (lf 17181327410) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3342697) (lf 13624500363) (lf 13624500363)) (node (lf 11476983951) (lf 123158724870216) (lf 11476983951) (lf 11476983951)) (node (lf 132505178579089) (lf 8560226073697495678984) (lf 132505178579089) (lf 132505178579089)) (lf 13577312605488510992464)) (node (node (lf 9731956877) (lf 1597504) (lf 9731956877) (lf 9731956877)) (node (lf 11585104749883086422042) (lf 1135019264605519900) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584825608356753915930) (lf 855771900063236116) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17181868248)) (node (node (lf 1279072873654468620) (lf 1135030262339436640) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 13490512007) (lf 8855392020763685584954) (lf 13490512007) (lf 13490512007)) (node (lf 1876131) (lf 91270471270436) (lf 1876131) (lf 1876131)) (lf 3195139))) (node (node (node (lf 11074117765) (lf 3473729) (lf 11074117765) (lf 11074117765)) (node (lf 15637749925) (lf 112161460944936) (lf 15637749925) (lf 15637749925)) (node (lf 100949364644900102929465358) (lf 14966980688) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722662957) (lf 127556503011396) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 81000834017453136398098442) (lf 3195253) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16174620817) (lf 131955623329876) (lf 16174620817) (lf 16174620817)) (node (lf 1728659) (lf 140748226920460) (lf 1728659) (lf 1728659)) (lf 141303419347153)) (node (node (lf 7674566190327676371080) (lf 17046683715) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 69823350956091) (lf 6862945487022662680606) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510321749) (lf 127553281785876) (lf 6510321749) (lf 6510321749)) (lf 17114816699)) (node (node (lf 8191210140077751713934) (lf 131951059927056) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 128106595147973) (lf 1135020364117164096) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693605) (lf 130852890460196) (lf 7315693605) (lf 7315693605)) (lf 3293453))) (node (node (node (lf 11208417415) (lf 3391821) (lf 11208417415) (lf 11208417415)) (node (lf 12550758539) (lf 138550008840236) (lf 12550758539) (lf 12550758539)) (node (lf 53331750412361) (lf 78074452492296) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127590605) (lf 17181802604) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 43432789811215) (lf 3473791) (lf 43432789811215) (lf 43432789811215)) (node (lf 1482805) (lf 927833887449874460) (lf 1482805) (lf 1482805)) (node (lf 729159) (lf 134149814779916) (lf 729159) (lf 729159)) (lf 2007157)) (node (node (lf 83418980840616371454885892) (lf 918841536971112478) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 175926223028280) (lf 9371783751342576058408) (lf 175926223028280) (lf 175926223028280)) (node (lf 794719) (lf 1044926383753330726) (lf 794719) (lf 794719)) (lf 9445872513900345131228)) (node (node (lf 1351717) (lf 8855193839290336739344) (lf 1351717) (lf 1351717)) (node (lf 8560262138234951729288) (lf 9298167931624653324364) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 936839987327336486) (lf 7047274535) (lf 7047274535)) (lf 3293461)))) (node (node (node (node (lf 1335429) (lf 3211559) (lf 1335429) (lf 1335429)) (node (lf 1324080283297005574) (lf 12080021532) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 100344237589254090412032012) (lf 1062965519932293132) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175145191) (lf 129753781469226) (lf 16175145191) (lf 16175145191))) (node (node (lf 1138699) (lf 3473761) (lf 1138699) (lf 1138699)) (node (lf 130303739076749) (lf 139650460008506) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858316945) (lf 9127264264) (lf 114912858316945) (lf 114912858316945)) (lf 17114734831)) (node (node (lf 7600770206283894702214) (lf 10603749406) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12752142486) (lf 131948912050204) (lf 12752142486) (lf 12752142486)) (node (lf 15101272277) (lf 114358739402766) (lf 15101272277) (lf 15101272277)) (lf 139104664461525)) (node (node (lf 3959676955) (lf 113260637044800) (lf 3959676955) (lf 3959676955)) (node (lf 125908377247941) (lf 7600896326860307644468) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445746397716005191840) (lf 1044942876427747396) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 17249067261))) (node (node (node (lf 4630585349) (lf 3277107) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999399) (lf 109961766567966) (lf 57728185999399) (lf 57728185999399)) (node (lf 130305886822541) (lf 14161313828) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960523) (lf 15570108472) (lf 7449960523) (lf 7449960523))) (node (node (lf 24740152582155) (lf 3342701) (lf 24740152582155) (lf 24740152582155)) (node (lf 16040386703) (lf 113263388508236) (lf 16040386703) (lf 16040386703)) (node (lf 132506252353681) (lf 1153052355618258952) (lf 132506252353681) (lf 132506252353681)) (lf 1657386792527921232)) (node (node (lf 114908697059465) (lf 14228414548) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015911211163) (lf 1080977167783411740) (lf 105015911211163) (lf 105015911211163)) (node (lf 2056413) (lf 90169885884436) (lf 2056413) (lf 2056413)) (lf 8523849851)) (node (node (lf 10551960965571011592206) (lf 9663905808) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8486430125394151096454) (lf 9372026955618059157562) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990891) (lf 93469494558756) (lf 1990891) (lf 1990891)) (lf 3293443))) (node (node (node (lf 13221798021) (lf 3178821) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 131952670539816) (lf 1400875) (lf 1400875)) (node (lf 131405666967751) (lf 16376291444) (lf 131405666967751) (lf 131405666967751)) (node (lf 68726792233005) (lf 17181474884) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552835723) (lf 3187075) (lf 112711552835723) (lf 112711552835723)) (node (lf 11289668610479358230546) (lf 138553498501216) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 102762974726248130400632900) (lf 91268860657676) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17248952553)) (node (node (lf 10403094675) (lf 109964249595932) (lf 10403094675) (lf 10403094675)) (node (lf 12819325087) (lf 6862999530218191224862) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 17181081620) (lf 6241820749) (lf 6241820749)) (lf 2072701)) (node (node (lf 15033704606) (lf 774698303697944592) (lf 15033704606) (lf 15033704606)) (node (lf 128106595147913) (lf 1135030259721961536) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 1153029267752779812) (lf 15906709733) (lf 15906709733)) (lf 3244303))) (node (node (node (lf 40134926016521) (lf 3408207) (lf 40134926016521) (lf 40134926016521)) (node (lf 24741897609229) (lf 109963242962996) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412305) (lf 747685508200841224) (lf 53331750412305) (lf 53331750412305)) (node (lf 9298240007368016167116) (lf 1153029269497610302) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 9961593097067841052682) (lf 10939924496) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 29140480991253) (lf 1144006672784883740) (lf 29140480991253) (lf 29140480991253)) (node (lf 974919) (lf 1153035863212032012) (lf 974919) (lf 974919)) (lf 68727329169461)) (node (node (lf 98966046916740) (lf 1135014319085289502) (lf 98966046916740) (lf 98966046916740)) (node (lf 614467) (lf 1080956277062369320) (lf 614467) (lf 614467)) (node (lf 1843423) (lf 1062942981286101034) (lf 1843423) (lf 1843423)) (lf 1139548161054703836)) (node (node (lf 88255274378863047984037892) (lf 7527109330774125920272) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5302231115) (lf 8855446078252865290324) (lf 5302231115) (lf 5302231115)) (node (lf 15638257831) (lf 114360350015526) (lf 15638257831) (lf 15638257831)) (lf 3440925)))) (node (node (node (node (lf 1335431) (lf 3326247) (lf 1335431) (lf 1335431)) (node (lf 1324114368157466630) (lf 13690830876) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 130306155323595) (lf 14161182740) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175145189) (lf 11945836594) (lf 16175145189) (lf 16175145189))) (node (node (lf 2885804043) (lf 3162467) (lf 2885804043) (lf 2885804043)) (node (lf 1400975) (lf 14227767360) (lf 1400975) (lf 1400975)) (node (lf 132506252353743) (lf 114358336749576) (lf 132506252353743) (lf 132506252353743)) (lf 16040911055)) (node (node (lf 44531361898505) (lf 12080144436) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953542185) (lf 954873077803057180) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843417) (lf 134149948997646) (lf 1843417) (lf 1843417)) (lf 8523800691)) (node (node (lf 12550660251) (lf 927851487487967304) (lf 12550660251) (lf 12550660251)) (node (lf 8412634141899923931268) (lf 8265060178308352278580) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876645) (lf 1062963872007028816) (lf 876645) (lf 876645)) (lf 141304358904033))) (node (node (node (lf 2483200005) (lf 3359035) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 123155906297886) (lf 57727112224777) (lf 57727112224777)) (node (lf 8707800064226900869260) (lf 14966636582) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726091) (lf 2097208) (lf 15906726091) (lf 15906726091))) (node (node (lf 24740152582149) (lf 3342703) (lf 24740152582149) (lf 24740152582149)) (node (lf 1417361) (lf 138552156323916) (lf 1417361) (lf 1417361)) (node (lf 8855446076609906966672) (lf 8781289767206029213708) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 141303419363561)) (node (node (lf 114908697043081) (lf 16107044899) (lf 114908697043081) (lf 114908697043081)) (node (lf 855786745484361882) (lf 1135023662652096540) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826971) (lf 93468420816916) (lf 1826971) (lf 1826971)) (lf 8523833403)) (node (node (lf 88521357615247) (lf 98965710602256) (lf 88521357615247) (lf 88521357615247)) (node (lf 57729259970569) (lf 1080973869248479296) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990819) (lf 936838887815708708) (lf 1990819) (lf 1990819)) (lf 3178761))) (node (node (node (lf 2617319431) (lf 3293509) (lf 2617319431) (lf 2617319431)) (node (lf 10994736873683535806474) (lf 102266124582956) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8781650092566125297806) (lf 140751649882174) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091627) (lf 134154378182736) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112711552835717) (lf 3416479) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170899) (lf 139654889193596) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771141) (lf 9395699724) (lf 134704738771141) (lf 134704738771141)) (lf 1990771)) (node (node (lf 7748434236364146507923) (lf 123158389325852) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200551866527) (lf 9371783745845017919518) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241755165) (lf 747687708834709540) (lf 6241755165) (lf 6241755165)) (lf 1711436586065690716)) (node (node (lf 303139) (lf 918813493921284112) (lf 303139) (lf 303139)) (node (lf 119310502109321) (lf 8265060189303468556360) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443613413) (lf 8707908128071660404772) (lf 16443613413) (lf 16443613413)) (lf 3408145))) (node (node (node (lf 9740205152082650513412) (lf 3375445) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1351139264859291684) (lf 123157382692916) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 44535388905489) (lf 1071944681372106760) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298226494919463764140) (lf 1153052359644790852) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9731956875) (lf 878296495001272336) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864357) (lf 1008900880973791260) (lf 64325255864357) (lf 64325255864357)) (node (lf 1827033) (lf 936836692953399310) (lf 1827033) (lf 1827033)) (lf 13724936101521842143284)) (node (node (lf 954862087049461892) (lf 927848737165393964) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1613893) (lf 9371864816135868874792) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 134151156957240) (lf 1843297) (lf 1843297)) (lf 14093884496544902398014)) (node (node (lf 95119098552453) (lf 927820693310537744) (lf 95119098552453) (lf 95119098552453)) (node (lf 13758980235) (lf 9372026969911710318676) (lf 13758980235) (lf 13758980235)) (node (lf 1071984270166769830) (lf 134151559610406) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3359007)))) (node (node (node (node (lf 1597579) (lf 3260715) (lf 1597579) (lf 1597579)) (node (lf 1368199) (lf 16107044892) (lf 1368199) (lf 1368199)) (node (lf 130305886871693) (lf 116009483894820) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175145161) (lf 127555295051826) (lf 16175145161) (lf 16175145161))) (node (node (lf 13624254603) (lf 3178857) (lf 13624254603) (lf 13624254603)) (node (lf 1958055) (lf 17046683712) (lf 1958055) (lf 1958055)) (node (lf 132505178579145) (lf 134149546344456) (lf 132505178579145) (lf 132505178579145)) (lf 62129856946281)) (node (node (lf 1225023080250851336) (lf 12482797626) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1531963) (lf 927853678659469340) (lf 1531963) (lf 1531963)) (node (lf 761883) (lf 1153035863346249742) (lf 761883) (lf 761883)) (lf 16443580633)) (node (node (lf 15944730714125) (lf 1080976073842098252) (lf 15944730714125) (lf 15944730714125)) (node (lf 5302198343) (lf 1008908577555349562) (lf 5302198343) (lf 5302198343)) (node (lf 1892581) (lf 1071986464424575084) (lf 1892581) (lf 1892581)) (lf 17248952545))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 11342766217) (lf 94569274638376) (lf 11342766217) (lf 11342766217)) (node (lf 1695823) (lf 1728568) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 129755123646526) (lf 16846250155) (lf 16846250155))) (node (node (lf 42334217805837) (lf 3482023) (lf 42334217805837) (lf 42334217805837)) (node (lf 1974417) (lf 131955220676686) (lf 1974417) (lf 1974417)) (node (lf 942163) (lf 1153002877862707212) (lf 942163) (lf 942163)) (lf 16175194321)) (node (node (lf 10805715081) (lf 16912769148) (lf 10805715081) (lf 10805715081)) (node (lf 1126002723126591642) (lf 1144037459110920220) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056395) (lf 140747420925972) (lf 2056395) (lf 2056395)) (lf 16980599019)) (node (node (lf 8191075032088930599054) (lf 112159850332176) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 99135754491495030974873608) (lf 1080976068271767616) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7047258181) (lf 107763145932836) (lf 7047258181) (lf 7047258181)) (lf 3326217))) (node (node (node (lf 11208302727) (lf 3490121) (lf 11208302727) (lf 11208302727)) (node (lf 11611234443) (lf 113261241024556) (lf 11611234443) (lf 11611234443)) (node (lf 44535523156041) (lf 76974940848136) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091621) (lf 134155988795496) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 918828891648401546) (lf 3539325) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12550824083) (lf 1008893184392282140) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834406036) (lf 114358605185036) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16846332147)) (node (node (lf 46731190509573) (lf 878296495940796446) (lf 46731190509573) (lf 46731190509573)) (node (lf 17114325151) (lf 9298113863140357341214) (lf 17114325151) (lf 17114325151)) (node (lf 16980386013) (lf 1062939682751217700) (lf 16980386013) (lf 16980386013)) (lf 139105067245805)) (node (node (lf 1351843) (lf 1143993478645252112) (lf 1351843) (lf 1351843)) (node (lf 128107668906121) (lf 8855446071655795523656) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547813) (lf 1153055656032239652) (lf 16443547813) (lf 16443547813)) (lf 3522833))) (node (node (node (lf 110512261111941) (lf 3490133) (lf 110512261111941) (lf 110512261111941)) (node (lf 11611234445) (lf 12482773050) (lf 11611234445) (lf 11611234445)) (node (lf 62128917192777) (lf 8560027915313891016712) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574823) (lf 1153052360450097232) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10671497359) (lf 1080971122617221136) (lf 10671497359) (lf 10671497359)) (node (lf 134702322573477) (lf 918836583665713180) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728663) (lf 1153011674090078222) (lf 1728663) (lf 1728663)) (lf 139104664576213)) (node (node (lf 1237139) (lf 918841538850160698) (lf 1237139) (lf 1237139)) (node (lf 97926681079912863791333380) (lf 7527109346167288709164) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348688) (lf 15570567272) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304358985967)) (node (node (lf 125906229502117) (lf 7600959357463881646096) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388921869) (lf 116009215262728) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454227497) (lf 8707908129171172032550) (lf 62129454227497) (lf 62129454227497)) (lf 3522847))))))
set_option maxRecDepth 524288 in
private def p35089 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x158c26f4fa79f4e3d7a7efc2cb061d3f7607f81d49f3b210442488e311261fdc4488f9d03613cb628b84c11e591ffe42687fe9fb70b547ecc34d061d3dae44488e3106e0c8c1658f6a9faf35cc6c282f71ab53f562ae84a50b193f4e28b87269fa3150c3b54fcf91ae23543ab4fcd9082212447188930fee22440d8851f0af93d3e7a781b09e9b3d344704f899f121fda7e5c7450e8616e27e4c4c50e861b927e3c5cf0c491f9e26087e69f8b13042b084de9f8706b40e74fc18982137a7dfc38509b53ef624783f308693eee2e786709f7317e43564fb78982136a7dac89311213ece31986b11e753ec60c681a4811b15cc1af868f0f15022e045800901193ebe2b9835f0f0d3eb62af876a9f5723647d4c7f71f4f238c7d2c84106c93c162f585cf1e093e8e3c787269f4319ec3564f9f86b6390a7cec4eb0af93e6e37d87091f331a4c34a85b89f2f1bf438585b89ebb12f47ae4f9585aa0cda7c9c7330ea93e4616a833a9f1f1d547c6c8d511ae3e2e42183649f0b15ac7c24f8991c622227afc56b1ebd3e1e0c181c09f0b15f444488e31ebf1fdc4708f5e9ec315647b04f839122224c4244f818a32187c3954f7f91c623827bec5650cc21db27bdc34f03063de616a830e9ee70d3c2ba8f729eef22247444f7584d216e27b9c1831d193d861a48f609ee3088418a4f6f8eee2384471884106c53db62b78f509ed70d641874f6987460fa27b3c8d711a923662b68345031e06c2269c8d910f6134a43cc87f112623743aa485b90f2235c42d4f658eaa3abc744487b919a21ea75bc4bd0a12134c75b8e889ec715ac3978f4b0eee235446b88e49ec315ac3978f4b11aa235c3fc88e51ebf06c427987769ea3145c7a84f5d89a63d6e43d88cd0fde06927acc7550afa3abe75788d49eaf1be438185b88ffb224c3fe4f559d6206927a9c8d70fd93d462af879b0b1d3d3e1b187f71e9b238c4204f4b8e5e1d527a4c7f71e8f238c3f546798ade19e27a2c70d1e87144c39341ef807607ba7a0c561070a1372406c075101a233c3db45f58bea141279fc7470f0d3cf628183e29e77173c3394f39824e036279bc503061d0a1e31c809d050e09aa108c5e904213cd6052854481c7175c3b540df81be002c0714f338a321412798c80d119e20cc18e430183ca0c0240dc6311e5d084e02c81d71036084c2ca859903da3c94797481b83ae203440788cf11a2200440d81ed0b2e3cba180c15106023b42797c09704ad3cb62ad84de9e571464794c6230e5108460eb822704213c9e2a28e85083a0382792ced91001215e44388569e473bb44004f2181c23c7e20f84310a893c761d283e89e37054478cc04502dd3c5e2f386088cab18b432a4f1584fe09aa789c3a700493c4604980c89e1f0db426683809e1b14442824f0b8ba21892784c04d09b205da783cebf0c493c1635886249147232c4514f038c6619c2780c19b033200923e1c8d10f853bfe40e8811140d1e8e3d180069dfb066419d4efb83b20b423d3c7a7000d3be62ed86709def232c45548c7918e2344450439b86e210bc1cd4ef586da172426683829de710ac20d85449053233c414482d8a7e10e23b8c82d119620723b4c7690a5e1dc2032c0650a093bc61b8839a9ddf17ac31246f586da0e0c37a8ecf90aa232645a88c88f57024c12b881d0f5620b416948199032233c42748af83be3b3a3dac7b5115d3bb6467880c9dd7077c02785e104113ba645486528f4b20343d2889f0c0920463d58810913b16743da889c84ab18b412a4ee78c6a18dc2a242238b72009411180251dcb06141894ee38036098c1724ee1901e20be468881a8f5b1eb44174edf9db21f0276ec371009e17841cb4edb86e2013c2f083988fcf144c27047b183b208420b2c1650f621f9a76cc8cf103120ae468882a887b13ec1894437887a14b421b4ed7915a1f1e44387c69dab1f14769c8cb10a53b4637082e4842f076410b480583be013c2f082068c83232c40240a78c82029c1354ecf8bbe1b84172800d0415226e3d5889b0b393b3640c88cf115119e62ad850f0b1919d633a85a10cf1281e0ed80590425280e47187f693ff27fc7668a0308ea117c50349ff9d9e280c500846313fd3b3e7678bd908ca2f72767c47d08e22f52766c48308ee11ac5f14a039406281423489fc9d97370c17d8d4687d7015c1f54ec98ade1454255858c9d8f15bc260850f0a093b162b785170f3e163a761c56f09160fcc22a4ea18ae23a826d2c1d903ae076c6d24ec1813a09fc06c4ebf87aa0f1c282463d8c7a1a6a75ec74b0e9216e275dce93038e3ae60ca802487d7179c10a43e587d613e41f2463d8c7a18ec2a24eb79116183646b88788c1718342ca860a9d6b06540544eb390f623343f74eb18fda3abe46b888a9d5b0fbc2074eab87f6116a276c4f309da1dda754c57107460fcc24484549d4f1d04752c25d06793a8e2b784911d430e8c22c4e9f8ade12742ae858a9d3b1d043b74e9b8e8e1b8c1724e998eee1ff444988e89d2f063419143398c82151219bc3390a860cda74ac5e50c621a12749c17d0326071a748c6590cce16e2747c65b0cd216e2746c19703813a2e35186a11cb53a262b385090a8e15f2743c54908f6103a742c09b013e151263ec1d703dd318663e8033005a318263ecccb005231f2741c04501b5376e2e285cd1bb5) (ReplayFast.packedGroup 6 0x21a646888808f4f23443d3485191a221423f1c8d10fc5200e468880290cf22fc4344827917e209a3edc8bf0fb5218646b886090c7235c433482591ae209236ec8e30db920fe4718862906f238c41b47b3907e1eca443c83f116d221641f88a690b320fc42c47d1910e1f423dec8870f7920d645a88348fcb22d43f2459d919e16723d1c8cf0f45220e46788b08f97233c3e546dd918a1b722cec8970b39220644c859c8a4f221429348639102149a430c8830a4d0fc643083f08f67218c1f840078f66001a3d4c7a9000d403e39b818f201d42262f3821583b208522bcc5670af106c62b681b08af7159c2bd4fbf8a2215847df477b8ad61dea80ec56320393f562b78fd49fdb15cc7f64ef580723bd240dc1db10353b460f28ed0915f0bfc4574eab8ae23aaa74dc1e51d35082e0ef820a8413077c104439386e20e4a1ccc37107311b9626286e482af131c0ab420583be0812103c1df040d080e0ef82028b2315bc2c8458f8ade163a2c6c56f0b19162e2b7858a89c7130427144dd89821372270c4c109c10e561b88394872f0dc41cb44558ae211522c9c56f0b250ebe1b983ae84d7078c13544578ae2115a229c57108a511662b8845888b715c422d478d8ae61e323c2c5730f090b960f282e4838b15d40e241bf8aea06fa0e0c5750381070e2ba81c28f0f15cc3c3478b8ae61e2a837c51520dd402e1a7900aa0371cec80d428783c60a1a053c1e3014d3a7e28a8e9e9d2715d4749508782063b0a842c0430105420e28c861f0e5142060c1907f86b2071e2ba81c6a0fb0e942824e7d88f2192473e507b87e610e283cc5190f32187c3915077807a020a83ac14101154076260870f203941b63b9872f0f421d5430f906ca0e70be417d8db489a71bbc26950718f3e3e02837c56f0aba12742c648798e5e156443c4ef78ade14643cf84a90b25214e77b8852a0db1b9c394506b8ab23ec246ac6ef11a941a646e886b912621aa269c4bd0ab2134a251c56f0945419e26683baa0cb06240d250638baa1892830c7931e7d417e39785590ea93d662b38f5889a71d540b084d29ebf1b9c3934f4f90b60eea644c6491ccd23562ac90448afb159c2be47f791ae23543aa46db83be3d7a32fd05d14b21fdc51f86db0a0e145c32f8a628db728fc3fb8a590db63d3c644879b14c53d3e52c8a3f0fee295c36d8f4f14d13dbe1e6808a9e9f063439b834714c61e6c7b784f31e9e289c821c3591c851b6e52b86db14d1212e0ac8fc08db7159c39b83470db60d94274884b0eee213447550358e7e1cf42dc5017891e10ca466c5310a861dba42ec8cd10b9197e52b86db14d1195e32f86569913406464448e1912a3ec43fac84d0fe922462af90348fdb0d640c185750a62405c29446578cae16e23d5c8e30ad623843bb47898ae61a3c3c446db831a15342b38737068e15f4444888b1122238c46b8893106e23843f6884906460c943bb87791f62069c82181dd02961b6c31887aaa0bb1cec1ad901aa0b7153439b818d06963e167c28e9989d613a474c50598ae619ec1ad878ca0af15d482b478986be1e2282bc35f038140ce069802489a312f426847f7a06606b43fb8f518ade157c3cd8f510a2e072c0a2858a89b7136c7df838b0ce541562b7858f0b16414e25781caa09714142f68624a0073d4c4214b7d873e0f023fbc7f714c5137e28984de8fef40cc52c856d147e153482587f70a0e13ac27485090a1a2df45308a5514b6158c7df903914ba1e3c3cc8a6914ca0d24801847911c622242bf47f7a066296480f8a69147e412c2a681890ada0d242be888914aa238c16a87f7036205ec7ec504ba096407c5344f5d8aa63d725bec7070e0a2df2828c1df0609413e395904d8bda1412825c54d031215b41a48f9d208541260258170a08f05840d2503d860a40f4183504582c23d723d7c007110e1eba821c31706c541061a483629e7f15cc79f503f9116235c3f681a6a07b012c103503b9ea61f5a43fc89310fd1f7e42687de99130c5c52a4c81995632041158c8890db238c43650398e821c1c3b54f918e823e4281bc03d01b140d63ce8ffaa06740bc51350318a4a14740d2502f869e060c805829d062540b617981a489bf130426f4fbf89823efa815c0bb08ca04727a0c4c11e8140a61c38436917b22fc45e502789f61c9a812c5650cc21d9a811c60f0e45408628287230c3e0eba80fc74106a2406a80ec38b09b5406e2b9878f0f0d3a361a781831d194066383872689bf1c1426f4e8d832e15d474690179fba071a7bec7991ef940562b2876ca0272244449884906d13d3e2b68f4ea0233d9c421500f86963a662b58e989edf15ac7b7500d82da05ac012500b8aea060c0cb81c6a013158c3b7500787e61512802c5410875400e3fb88e1036214943bb50018fe6224c46e4e999d3206c27ffc3f309753cfe1a88f3e9f0f3d341b245298a6214a47c3483991ae20e27fec4bd06f2133a7fdc56f095214542c54ff9909a212a7fbc8e710e322fc4384ff59d0e3fce29181a69fe31c4c2b1876a9fdf02ec6614fed8f22157c2c74f759d7a3dd22bcc50d08fe15e27f5c1011d513fa626285449eeb0d3419d833d05c23dd27f3c5ef0c493f9624d845889471574251858a9fc7185c2dc86570e7e1d9a7afc5d504093d1e0c4872f069606947a38f5e9fc31434240857a89bf)) (q (ReplayFast.packedGroup 6 0xeac22a41818a06060422a91ef87f600928f6c45908ae140c2a081c69e8314447a051eb8a220fa28f4c0450092137275cd1db038a070c0c08eb8a347011c8d151e78c0e4796442880aa3c714fc21951e1832e070a8efc5311d4d47761bf88510f9903f61d580fd08a9476e0c9817d0381476637788a6a2b345641bf51d78aca19b43b651d58c0e01d48e9c7bd1149474622884b6a39f05846964ff39fe610428e6c6630ed9472e12e8336a3931d0419d50b5830242d27f2c47507de0e7c7f251c58aba47128e3c5150956164a8e2c4a50b21470632491c0a38702ec2ab81a6a3831ccc3ab51bf8b5e19ca8dec52711b946ee32087c4a373193c3ab51b7809646d62ef820aa367013477851b18d022a128d7c51d0af946b61ed83cb0a0946a68d48454a35714242858aa6a3530ac422951a78d2e115a8c2c5d1230946967368e2705e2372a8ced19d1b091eae3d5857aa347176c147820aa3430de4268519f812e094a8cecd7105e2356a8cdc5150b1d46661db8d92a32f06342ac81a6a32b12142bf50658a9a4192631c08b18c5464e0c681a68f571eac44451918c1e1c920bcc5650cc210ca0b9c179001a05ca8c7c10d1d51463628c861f07c145fe2a9917f1d11462e17082d50e293d2e88388d31e9546261f7883f0fd5461e02380d88147028c01243f191360fc28c2c5cf0ed1460e4118256a3031cbc2694ef98c723be28bfc88b1ea641928bec52d0b1545ee02f9076a2f31a3c3c5517780de047a8bac8950fbe047a8b9c5470af545c63778f92a2df17ac7e5516d84323b9418682df004945ae39587450e8617ac2e885b89f23065c7c8504985aa3e441838305029e41228b4c18f06961cdc7c2461d808e082a30ac6150c3a16e28b3c3f3054a114a8b2c1c7055e0c4a885c0e72216111a8b1c26906794586073811aa2bf039c0d7515d9da60dfa8adc64915e5456642c880aa2af17641cb4f4f82c23d3a8aac6810e5e3dfc883877901ca0d0c0e25153831206c28a8c3af0a09453e399883ea29b1bbc0b08d4ca2971fac501886d222344440d74ec38756042c76151498bba0e4a41ec323107a237a8a3c7950e4d45161fb843aa2873ed42be514181ce33da89fc09901b144f63a3878ca277086412651398746114a858cf531ece42c289bc6230e5544d62908410a2672374898cfb50afd44be1f7883ea25b150421c4c29809217741cc4c21873e426260fcc1f184208ac614512b81fa0092310c6210e4944a61cc85d9087104260e38105820a04240125127891a0fcc85c5125a1ee1dba891c6210e553ba62ce8ee8a2431cbc3fb462b8c5620fa84dc78f2135447e17086e499d702ec675511d8222074288dc61b0b7144661f9845aa22f178477851158f323e02889c871111d44462788444a21f118484c510d8d02112422384f12217148c0d75109874612da883cf7f10da1cbc340877509de1122349c6950d263d5a882c6330ce5440e29f876ea20301241cb50ff875a3b1a87ec09901b943ee3828fb6a1f3060c1ae830ea1ef14fc21d421d843a17da87ac043010943ce055843aa1e3219c3f850ef8c46186c1cb50ed80b60212875c01502dd43a643887faa1cf40d42a250e58e5e1dd2871c5f907cd4386291840ea1bf011406c50dd87ea16e284fc359213d436e16c86e4a1b314843ba50d78a4a1dda86ac2670679434e74280dc9d77143c75d50d1866a1512867c197038d433600d816ea1970f0c42dc85b099d212e373884aa1930e8c22a50c7a04640d43b550c580860e52861c5d70ce143061fa8544a17f145c3cf8592a17b157c85e4eb7830a3ada85ec5170f36162a85dc10308ad42e63488456a16f15342be81891112280c0d7487d90ce21f27a7c54f06f23d3c26850b582fa0092859c72f0eed42c68188754a15f192435550ad86be406a855c5dd072d42a61f98452a14f148c22250a58b8231f2851c5d3072d42862ac8f92a13f08641894ee584363b9284ec04f0bc2082a84dc73b0f0942661f78442a12f0b5418650959f6e3f040b68396a12710342908756a12301341cb508f8a261ca2846c7050e513f867f080c4a11703fc805506d8f2a3cfa822c4170a893f9634084429fc7188c1f24fe18f521f127e6c3a307c13e7605d88950fbe04827b2c1591f893d1e01f804309b93cbe0c280610a093c561c78fb69dc705642704ebb8ab6162a75bc17f0049238e2318649081a110c436886491af1d3c83648d1809a05da467c60f1fc5136e26084da9197154c82248c58a963d9245fc5591e8d22de2b38fcc916b159c7ce46f58b921bd2458c5751d75229e2a38eb6913315c47f248978ace3f820f7c5cd03dd224e0f18f1491030764797484d803a3b8a1f5c23107d509560ed8254836715b40d9420f83b2083a2c0c5670b010b4e0ee82d285a3077416842cf83ba0b3a12bc1db04ad094e0ed825284b3076c12c425b83b6096a1bfc36d06fd0e061b6838086fb0db41be438386da0e0a0f6c1d703d907ce0eb81f2888b15a422244cf897a133a26ac4bd09a915fe2b3857e8eef15ac3bb41af8ada06ba0dac56d03691de62b587788eeb15ac3ba477d8ad61df2225c569089511262b48448888715a422144478ad2111a0f8c1d703e107ae0eb81ea907b213441e45279126149a3eec8930fb91fce44987f290bf224c42f47a991961ea23ddc8cb0f75) (ReplayFast.packedGroup 6 0x3abc7c95313a2722a12988c3a50bed4c3e32780bd08214c362308bc4a2130f9c88483e4a36717648d9524187464902985c23f00be021a984c45708b60e8c25d4a0188e62802983c76f09b7144426d51c189f64aea423c8bd108d3e362aa8f8d238140468088368a26b44d43ab5305a602360289ac51d22694c0e3248752a603399c2c48e52a5ff0d3484b52fd9c7e383c1908e20a5f70dcc2618504a5f3193435552f1853e0a6c3c640fb81f6087c97852f7852a0a4c18952f5a41a08142ef8766a5e707940f08310a5e30e9c03452ef80b600f404352ed897a153c430495392a62554012485b90b60eea8a7c18f229d25b64b6896f004947861a991e0a5d7040c864c49521914ba628a84910b194b9e0c1835903894b96081869908b14b8e23186aaa34312642c684f909f611542a081be93d7153c8d049d193a227aa95fc5552381231637788c4a52718e495f524f82864a4a5eecbd517b92f5e2368bd69bd30bb46f446dd85f2493a25fc4bf0db91ece1b787b29ec306247b0516b8bba45aa8bdc23f22f5324604e8c90a423010490851478a2e451a82bc18320ad3e461a78f9083df075c0f752bd8a1e4af28dbc303236d4076288901ca5c31d047f852cd85ba3f228bfc16122fd3e1639783491f091ff6191883b10721ff447292cca5bf3ea40d951ef88b2115c1d591eea5bb15e423f888f25b722f43574f0d89823c3296cc467073e110a471c3ef0aaa238a96bc8d50a4a134a96ac1970aea1d042b28544a5a71c1c3b452d19c62399417b8dc49b5b143c2ad8fb699570dd41b98499020611524bcc37106ea1574252843292ef25dc4bd868112f132066558c81046208dc6d64e01848a081a6ecc5430ed932ae6558e0104523762967d22d1c154b360c792cb86964b263bb899b89e606c20bcc4a702f10cbe1978544932f12340bc499588ba46340bc899508c211cc4cb49959336119c4ca417986e20dd40bc518d86e20dcc8c6503f8a8e40fc8b952c7848e40f2962c24725514b0e28984dca583060c18952bf850219ca711ce231c660ba46e34893813a224a920c0f907f61152857d2410cde18d43c24fcd88fa42ba249c4931f994af62ad84dca57708641a68312a2d713641cc511b8c26446a3acc5170f2a451c3c5916b0f0d1d4e3a9851d0eb11a3632586aa873701242ec839a8d171a3434585b8a5730864188527fa4fe3092913c5710ade489a95bc2930bed4a869508c0aa56b190c2dc43eb83b20faa959cc03186208a461b52b19e4607c28bdc13522f54abe09b80d8a55b47943025225808e4892955c13903a14aa62ea92a7808e081a952c345151d4a8e2ea82490082081a950cc3104ea312a94fc8090f7a01c294ec07525371ef440452998c4a4a5e2d48672a52b1b3c394529384961b4416452918ae615bc36987a0a51f15cc2b786c90f414a3636282c891d30fbc39788e8a5170f74043528985fa0c42943c811042d1dc63b882d2a50b18b412b4b7d90ba2df2941c6290ca54a062208e94a4ff15bc2ba81cea4fb3c8c934527ba37603025b9c34b16e549e640887b0a4ef22d41b2527580ae497a168c32105a149ce04b8256a4e3015c10a526f8c62095a936c5e50c0d49ae08880daa4d3016492f526780b2083a932c34916cd498e02c8214a4c33bb4107525f8bd2085292ec69d2481496e32e85b8a113016484452598e561c9c3078f96a2e714248b95257a07e15fa92ac56f0aea0742929c2150c0e494644288169e4b3c9412b524f85ea3722926c03506fe3b54061524b805a31f28f3c5e50b82479c924c03318f9491e1e98edca48b01d4921c8590f7d4806086900a97c700f4091920097bb2f745ec846717c52f5623c8bd497af118c2348bd697ab11b423f8bd497bb11842398bdca48318cc337523180ba48c287dc5130ac643ea873c56521cd48fe1ec85d300860e6291ec5190e5145862329160a4771434233857aa473053c0508024a22714342c04f8995223efc5494efb89ce13c42bd8f89036123a6236868111d21dd427484ef0af6444c22148e991ce23a44388fb50886139c2bd461b8c361ca26f4c6d91df536e602185d307b20e5a6d5c6390bb60a143394c918506011c0704c85850a483263fcc851b7236ac1168c7e990b324411382331909324664882291bd148de2b185651de10076007801d01b148d62ec85dd0ed148ce6398d6704523572918c03f011148be6d88e0304de335290dd21b1b9548b66e0826f19bd4866916921919a609c4664521984e64862916cce31b8a09bc707522b84e6394a5bfc127027a1152578c00b003605c24f5c9eb15e202ec5bf52299c7e381c1398cdaa44f10a425b52258bb6081a65ec037007600cc65e522386423852910ce3d0642383290fc7df1129487605d8120a43733a41378e1493df177c10249d193a202fc05c89ee93a3274405e8afea43309d46d75217808e080a90ace8521bd484e0c688caa4230914101520f803605da906c5db0409482e0228176a413155c05f81a88357156c287858e8343068428f81aaa40f111c28d857aa40b15242bd52038a9211e42bd52018132036a7fac88b10c63d4c2a68ff4a3ff012c27151fd8096013c26e51fb917a1aaa8fcc50f0ab647ce7db91f31f8147de747876ca3eb3f047db815123e701340b751f18a5e14c419e41819d2606040e388b10a82))) (q (q (ReplayFast.packedGroup 6 0x516e24f861f0cc21b529ffc86d14064ffa903c7fb240e21c4273844890e715fc2c0851b10e550a62a5857ea1d350a444490e8a687152ca064f158e12144c78a51a183924682977c41b268527ae28589ea8247048c9775021a04640828b6c34d22d9233e3cc88ce9f0b152c7c24f4f8a163d3a865c50b21954ee69dc8434a8b3184439154578cf61df2a2ac3f50c854c562a59315270d514e3828fbea8a30bfca24c6e10e29503e2a5940ea597063c7bf8a030e6e4b2a99dc3490d02266a874c0e708de51242c0851f0a36139c0d990e9267521ce2758872a89f147c2bf487381ce21cc223510b81ce11bca24857f068622243c68a0310da19ec88553a1a7422252a26c46f2851512e18b8368a89311bc2bf94291111511e3089445874a0f82a21c69708b51fde3fb88429337280c7bf87790ef614944cd51af8bbe1c5245bc3491082212445b8f7f1f6a46bc27654418c024b72a1fc06f0c0232b2a1ec5d70e2950ee88d8728a8730dd41b8843a84470b8411154378e5e1d5aa1ac699283140a62509028a867406c564543184ce02a2a17cea9054a4fe27d0c3f326392ece5d98fa1176d2ece23f8bb2a843192ca1048d79f02146446b542d8a263f12a15c6190e5150a64368a0301ce429e0da81b309e2429a972c49525c9490624a9240a257011c895542789f60c52a12c3f70151508e9ea87010b721c449ea542188da1aaaa0fc4850b01506ea0d89f3090a2edaa0ec43b086e0fcc25c541b890211fc4fd54198206505e247941587e6115aa09c66d0edd504621b843909b2440aa07ceaf0ead1f963f28854a81b1ccca05c64b0ead401e2b89006a81311bc073911190da280c29285212221501e1c884dca21b039c8865319820e4c62a02c4190a89442e9fe910aa807181c1bf940190a22282885c46f22154ffe073910b27fb13c422453fb8c961aba1e0c06f07814fe61f9848922713fa62dc8ebd1fd14fae1f780e72221481e3fd8a0310e22224903415785be055a7d0c47f27d5374645e8fa0994f329c6e882291bf54fde1ad92f106252ece2368bb2a7eb0ea4282530d88f24c3286acf0121aa00929f9c68116153dc61a68f70a7e3003c010816e9f9347d47e453ef9d0a03829f6cfc109c6144476e4bb188fe11e45d853eb88ce2f129f4c5d91de14f9e2d182e4a7cb09c46b653e3948a07a453653e1805a171c0f853df9dda08528b5c04d22d54f7623f8580a7b7221c40b5265868a49929ecc4dd21563f02887c39f22262224436910ea287450c42453d78096080a9ead0db1d221dba9a9d35315054f4e0f281e10629416682c910ea7a30a949b653cf916a0d8a9e6c7131e594e6e16a939aa7971b9c7965349830a4d229e4ca0311b14f1e7df8a82a5cb0e8c97240fb80f2061407d4b8f83ca078c19b4b8d971a3aa45c750098e2640229e2cb0108c22bfa9e1c6e7277e3f129e0c5d90bae3eda9dfc15920c94ef60228170a7770adc52c487390e61ffc0d753b98bb219c29dbc5590c9e4e9c8008756a76b0b0452c53b38b5219c22d9c5b30ce14ec6250838508694ebe1b29003034d4eb601681f0a25344a421a53ab834a400c1b253a9894a19e29d3c557017e069a9d2c4a7086d4cde42082cb266d20ee76b865282cb052c0b245278a4e20ea9d1c3f3091e10e20f9c5c103e54e867fc836482cb0594418539f8816285a9cec0b9034d4e6e1a691caa6d3192c3a94751881a4da43a84051871a3d1c8f491fd00a14e667d481b0a72f19242ac80bb08fa069c89ac7f10fea219c46f91349843117c61053959f324db29c9c21906b60c4a878c3ef21e2103a9c8c3850a223c4c03c83e29f1f1ccc7c7538f81ce4b7a9c6c48b0b194e2e1c78daca7130fd41348642a70f152c2be53858d1e4db29c1d38308e2120c5515383937a11a44e0538195522afc23589c6a1271554849537fa002069a8a5c0e707de452c0d3537d868a0d6c6bc537b8c922cea4f8c46113e14d061a89340888b0fbc222512b850644aa869c26d21a544f61a8913c908f17641c94361908e0d828dcc55523714de640887c499871934661517986b645e29bbc4651d593e361a28f8ca6eb19ec89e444588ca11128e6d36908253c4e1b98f128f3b1e748e6537384324bfa9b8c5d90b9e0f829b7c7c30f714db61ad878ca2f31e5c8bc536b856a29629b4c3770dce36b29b3c35b0f152e86397873317414d961f792eca6c70fac02b880ca6c30a9467b470f8e1e19a43b7535f892a3a829aec047263d4d6e6da8e1705de34f241ec83d1f254d6629c845aa6af09149995355949601bc4e15117809e445a9a9c379150d32960378ca4a6a3012c10443298bae4a4a0eec1db03ba0ca2991c04b26454d3e0a882e4a69b169c2d98672a37f168c8df534b8c7209aa111c1e505be088a96dd2db11b5428e1e890a2a693087c18a534782a20cea9a2c151061d4d0e2ec86370cdd4d0634c913ca67f13ec187533d8dbe1d3299dc0e708894ce602d8082a66f20dc191533595960de455653338bbe0a249535331851619d2997c30d062605fc172532d843e0c4a995c27f22552ebe399872f175d4ca6185850489ef13dc2a2514f8ada453a993c3a707d14c962309204a647176c105512b813a037207cc0f922554c86131833ca63f177c104531d8756116a98dc49b0d2242ea98cc10b00494c5e2a08454a62b) (ReplayFast.packedGroup 6 0x44daa95d52b13d547fe02791feaa6f03fc9735535a16a1412a99c3491f4b4b2c7d2530f87de4c3aa98c18927320d94279884110863dfc7a990310eed54be39e90daaa5b159433694d6aa5721dc4368c20a0d341a43ab51cd8fe21fd443388df0eae1d4c29091ccaa534e9c29291b8a1a30ccc86853eb8abe40e28b0c0bb27d61f548b055278e1a50b2a89c6232a254dde2ab80bb26ed54968068fc0aa4706247c25521a002417aa8fc4eb0af9454e5019152aa3b1fac7a98f7f11161ddc274857c9fff3ffc22d551b83120d240d387eb14063dfc8a984f32165487e90f857ea297062405d846522951a4e349909aaa33174c3915391aa2e150429884a11e824ec40a791a1019a4e4480655178a8214c4250838901a610d2a8ac38900fa0f8a892c5650cda4492a89c51907d14d462ef9351066e47c417f86e11dd6332aa55c5df26a151b60f281e106193a062df946c86af065c3a38357067922062f48631295516667768ed9140e16644404e778a0213e428184fd209a092c1e78624994f39dc6d48231194d39de0f38237194d1e963d28214995f32bc74083b71ced31860178c608cc7198c3cc94d6aa230d5c80d550f8b9e19baa86c561070a10ca2c9c5170b25542e1af810d0f1a14fc2a1845b0a06071aa84c0a70c723cd413555078e0e1882a82c4b71f7e12e2a81c0332a0318b404980c929ff3b7c12b54fd83ca078c1a054fb898a0b92206c40d0d3e0eeaa7cc555261d53de42c87bf00e53b5676a80c8a9eb0edc92653b38b3e4eca9d6c5cb275953ce8268ebf29e3144c1cc4f339e661892a77d4ef1d16394434f8e52a9df395472e86a51cc553b609c8127037d53ae71b8dcb044e37e2a74c195037d41ce6b2822d18e1385e119822d1b4d34f68398d3c85e30bc417682f71b610bc66da82f11c2d41ce8398e34a9cf091c36d5321804a3c0499050cb88ee0de486553c98312235482384eb27921faa823c553208d539623893fea9c716e475e86fd1fe70b743724e75a80218226e9c5c704ea49226e6ce751ba617146e64e758b9a171c73a486b8ab202eca1b88dd0fe621ac7f9540b8d0211c43978fcd117242664368f7f213213bc3ba4b858c9e19245c2538d8aba4e32902c55928153abe38a87288ffb3abc902434b8e6e063c1a587fc9d2f1ccc74b4ea7832e3a9a969c6630f324b4a8a1d14306c95386373905ea1af2224501818f068a23640bd94728d1f1a3c86b54df8c261caaa6ec68129a1536e86085b89d4f0d4c75353678916505286bc79326cd22de1ad8758907b1ccc41e48b5908222dc45a8f7f09d2435aa6cce671b9609c470a4e999d324b2c44454d78e821db2a6ac0e90f5e2082a69cf53274d53461a4899b1f49533e06780d700493f760c181c183823f740e34eff9dfe220295ac4c3098a14e429d92b4a99b34946c282f91ae51bde2e486f6a997460c3c65355a6aa2a92939c62d24e5532620283b506fd531e1e883929d9f09b433946f7899a3c3c76786f68de713347878ecf0de5121e3508441090d531609e80dea98735e41908d6ca98316a431242598c5a096293ed27d03e152fe009800b010d38967128d2f1b920bcc6d84e259c4a34e41788d4c9c4b0bec1778e24a97b004c0058082a9771a8494154b9a97200dc01d8d42a97334bc01c8dbea96f04d401e8ec085a71b6416954b58b960bec01b81f0a53700bc94d8074a967025c40d94b181da1f4441054af8b8207c2a56c22703e152ae10a800504ad52a60c1878d294f150c0e354a58956528e28a858aa93b064c0df4fe5821a07549734fcf8c9215643978fe51f9e21ba9f5c86d140606249f550f18aae3cb46d6815906ee43c40d04ff789323fda70cc2710ca934ee69d82f505de386269dcd3f05d234ea0b1c14b02c54426a4e91090975528665083b71c9d527e00f801101b9527628c85170975526e01d880310a207bc326837ea9330fe422d54978d0251c2590c5470a921534590529ba53607baa4ac5570ab22f9aa49cf53111615fa90fd21f02395246776882924e2523e2cd82d2a487490c1bf548d9d6241aaa45c0410baa0822a44c4c7098205da9a8c30326a1521e02a8029022601d2a42c5bd0bce0ee43528606a90716fc1f5948186fe51fe428880ea8fb11bca14547ba01a3cb2028c51100a151e631f826aa8ef38946e482e91c6951d60738d1ca8e7222441b8fdf06453e9e397834903123e9aa38c86d1efe111a9e5c5591ea63d9c83593cb1f25513e3f588d320d642849e5c15927954cd67448eaf214134c631c86350679332e9618714997332f46988cb90072332a698c031006a34c28a8c5f522a138e62a4847b0afd110e45c88c110da3ed42bf85810a36139c2214ddfa66a2ae26aacd551c720bd46ef51a1829e05ba86cc4c1098a1c52224c49f071210cc21a86c1007a0f92223c449088e13bc86c4ff7820246840e4852d0a62115428181be90e71a44a0c477d88de4ffc444944f10e5112e0da81b309e213cc291852508963fdc3be546f805216f4205946d876e0dfaa35c189273151a625790bea8cf145c3ca858ea027404c8ca54658a16134a7b1c4e91ec5518e2a6857ca8c3063c1a281b2a8bf042c7d042b19d524fe415782b1062551767e59394a30718643088fca9d33063c39b8e990b012e8e3d99182973b2e741a5834517912e765ce83491745)) (q (ReplayFast.packedGroup 6 0x1eac328d23b0ca215fa3d5c35b21ad1a0e1b58911068a25044ca8e9920ba25221b5c92d06d61a0c85689408d0715d4399854b030656a497d85070a3224c44948683073e119c445888d1ea63d9c42e87552b664e4c49e89130c0224241dd84cd1f611a0e91d91730ca324a422e846d231a24f21b5c36b129224240c683470e66060cad485071ed64e1a1b5c36b128116762a685472b690dae496837106d643ec476894912621cdc1a385090a8e26548b987ab11121c6438b8f7f2b5234b43bc8519127a1a0c494879906b239bc1bc837b1256167433088a90ca239ca4cac92d08da24f4496846708ba26548c68998ab7312a48c655b78abe145c82a44a38a2e1e7c25144ad895a46328ccd1991b3934b639b86810ef126961b889a49353073c69649a5935243ec4d255b586e20044011801f0032254c87d895aab671e4c04655b186e2004401192bd1b5a56be386816eab5b145cad452fb8a264beaad5c56f0a2e4beaa45c2492915556eaad8d5aab5315d40c192faab4f142c46a55a58a7614d428255a384320b226ecc5311bb156862b18fb6ab3f15742c5559d8276037aa69d4d31115566e2af858a8fa718a43e940018f8e1f44062800101d556667738fbaa75b0bdc9d648e3873e0de447154518bbe5142acbc6e1265d565613e8e00ab27108c06d46878c621a1a3fdc4850ff50e861cf83a107e1564601a80c8a26f3ed4a14503da07a0dc487d512791163d4c8cb50c7a70e13a4859503d8a26431a7a7d051207922760ec85e911393d0e2b2900694ab29545334a5d8f36145c80c4a5b821a449a52aca0d0cbe56444da8a0d0f3642f428b9019226e1174252849914aa3d0c3958a5b14ba297c53085f9073e3d3aac8ca0d0cbe04447b6958fa13e072aa97c7012a5d484e2859212ab1b1cdc7c3558b8a8210ca879c64521e5560eac18e389eef02ec71c8eb103411ffe3ff8f76aa77063c1a2953aab1315f427588d8a247145c3cf9122889711c42255587ab0e49d29e8c10d25cd4ba689e829f25fd471e072900aa2c311948b051bd8d020d0c7c3444b8692112a8aac4630c921cbca1b86812132234a7f7d1bd257d112e340844701ce112a7f6c64908fa21aa77bd05725ce150c9e84cc588e21a04a3888409963296428a906f1dee29745068fef0abe3fb49748ec914d2297c06f89b50d0202ec66282a51962039c9738a269fdf41bc52e8a0d0aae1a7433a8a670c923fbc8e38a69286e234c7d38a271fee060c52f846322a9471e3ca91c69fdf283452e80df1fde26d27c3cf870ef1561e791924a9def3bdc532537789a221f49bb5469839251a284fc183213d56161ae878aa3fb47f48da485b8a160de422f839f10b53d260c490651e9206c2ac1ceb123850ce619c83409acf359c11a8d56ab03183c395557f84d20d027a1c7051e854b1e96383049d0702647414e81805e3a02abec5130e5555ee70b8c82aaf306bc44484eb0af555de2508438a2df1e2c8b78786aaeb428c39150c7a1f61c142b19235218d432e037854f219555ce90689ef0ed147fe4f791ff0405414e0d590531d751ac62e786b10ce155c62df83b30d461bc41bf53e58c661ad433942d1a7ca0b446ad556f8846428a793c0491e4d55b62e99100aad7025c22094b1a962096aaa6c81d04b51e962f3822f0f494f7eaa6948485a30b44322826d2a8e35ec2f088051c020894123823b18e235fc6b285e700ae559c6be948527be227aab4c02b00ed559e09e842301bd49462f39250aacb1794303954daa9a227aab1c5e7046249463039251140d1f4e35085e9088203b434288870fa55586368813d05911e8e0ed809700aa1e8aaaec26d258923264418684918f04d406f46f190ae1bc22cdc2310b3521564428608905300f409a913e85a34f946ad82d1044a0914123823b18e235fc6b2859b8bce0edc01785c52ab90b4632293e51ab6551c0238d6d04da080c95493331afe0b442cd8d248c171b4c164459b9b0a0b9c136860b0072171478786f70de6215c325859b0de3229430142d1a66636141368047255235fc10182e705fa35cc6b882d10c170ec41db956118e10b4636c85c504da1bc4638813505a2182c34e82c88c17182c301822f0bca359414f8d8285a31b642e2836d0c5a076c44f88290b3a0b442f28d790546360a378c5c5005e08e442a837f0c9e193437888c70c15215642a885711922294378864b0c153c3e01c8f0ea923052ca485561826a52fc06c47e59dea00e426687e4a4a708ac2f3805924a51e9602c87a49fcf09047f34f3981323ce2aafceed24e1557602b80770f721efc428888506fe19343035547aa8e3302403c5cb076e08dc9d688071016232444286f10b361822aadd3e51b013cee3628f3aaab3179c3d24e0180823802aabc04322ad5556203811913f9554e6b6826f1ab555462d78714aa9f4944304554d9dda0faaaa5d54b017a02fc4d7554b937e02e450b5549899a2ac2aa3cd8104e635b2aa2c26d01bd1f963f28168aa870ec40425151843e4542aa0c1c92a6d54fe08288b0aa7b0624a9dc54d24ed54e63e380c4a4af2014270499b83923dca475d3cb10851ffe1a4899a8ff715340c680b924ad111e3ff88eb0ff621c40738681088d4d9e28a849122fa44e23bdd3670cf61dea276c8e50ff21cdc27688d8a14f21bc3fc90a6a8e70634a3951378a32) (q (ReplayFast.packedGroup 6 0x102408a80c48d4f368c6d0869f1b39198e2b094068b63172437945ad8b4255422d2c5c72495167695f89128a8f1a64a8544e38816393a074c09101d23f82269c50909a5068e34c878c816b154c05a815f0345046e2d885a50235129ea699324881f157c3a0879c86d702e408e41b585fa0bfc271419f984221bc431855707de15a41bc952b25da067c2074019894e0064488411b92f2151c9034019924e0dac49080190b3a252200cc36b124216b408d81b506920d341b88011003224f43cf95b9224612bc73780891ce2328c1da8928836b0d2408d95ab02f624b447880e71f5206d22d6d4dd12591676836811a836706240d9444788e2111a08dc11b1269129e08d84a72b5a0dac25689808a9315548aa41798a2e1eaa08dc11b02f2129e84584a682f305e4495836b124205e408d859d127a16b4496901f227a19ec2a486518c92198a2a4d13d0cf611842a489930afe110c44a92f91ff2299c9cd82bb12fa512c4ba45ad927a16c42d6869b125a19443ff886708c215242bf844311121a9c99d92f9056e25ea353c461221e0dc41b989890a321a9c32693ba90cf1914331c4610cc51ffe49684610a9215fc44588630d020fbc15b89770c9a104405f895c8d4f39ec2218d9f0d4e050487146518b6216b44b5892d12ce11841b589630ca219ec34d901f11ee198e22186aa8ca3118489e89730ffe1a044ab9173111e22f497c82b712bd167615f811a881b1434610886d12d9046e0bc836b125a007c00c86510b3a043c206811b0cc625bc4d085492296256a331c66311d2152c23794291116218c43348e992fe41844d14867a61e219c347898690cf418415c897a8cc7152c331846f10ce43a4a1483491116218c47482b9261e2962474c46f21d20d244c548678b6216944b382b9293e257c33b864f017a32d2331c46f01ce259c4b1896f20c215244b9872f0572257c987886711b646e208dc40d0032007c08786510aee24b41b883730cc612cc28c861f07ce01ac08d80e70e9e255c4b3846f12963e748b9411b8e9e11bc474896712ae1524284894b0af602ec44a87df023523a61b890fb0e9e11bc47495b522c22672474d17522e5198e237918d0cc6039c48c8cf68cc71d3c1b88011003e259c4ab896506f2036c675894a881b24b4328846f0aee0dac1b88373096e198c3a788e901ce259c4b1896b12ae407c206917312e6259444786810a320f8445e8fb891d3198c2bb84b70032007c087892d0ca211bc2d885ad11ea347c3c7869b1a3a1a044b988e9134523d62bb896b133e23a60e88faa8cc715dc25b8019003e043c496865108de0dac2d885a50cde23d4331874711d2346c47c896b133e152488548f988de23dc874877d06864dd247bc9670c9225ba474c46f01ce259c4b5896f227a19ec2218fcc8cc716942d8866f0aee12dc00c801f021e24b4237866311d21e8473e8d1f01ce25aa47ac5a50b6219bc4bf898512c6260c07386491a3523ce0ea91e091d326b43d0894f135516762ce84a68cc7267c3d0894f1345194647e865111fe24b41b588f911f623a447a8663120223cca9190611205198e230837121f6270c8b9888b1ea623cc0c493a711ee0d348ef866291d30dac2ce88f88ca324b447e84610aee16c42d2869d096e1944480866f0c9207546cb47ff8a9223a2328c92d11fa0dac47c837121f6270c80f890311f611848b98681111e22f497c87ff11ee3a9c47a41798ca205e447849198aee0742328c4a706ea130ca3b89091262142432892d512824b5c7bd89188ca324b42379477126245cc4448a030022008c0b88909094e05e42bb801f0032043c48881cd01ce51340c48cf10686457c0b0817b1ef224622cec577095b07547b9417982f2129e1b5892082f3422c2bb81cf0ca215dc4aa859d125a05e422e84a70afe22244a4893d2676249a0bcc65112aa24b42d885ad02f21a6c49e846d1b321a044a441798022008ca3b81710aee16741b8801f003205e49ff84ad12ba254c4ad857f1a52363444584cd22414ffe4a489412a46249a4aad08b1221194684589111e7e1e4c3c785770b3a1d1c4968355227a51dc4a094a712aa194475893fea94f2504744888b1ea615dc2ce93ff121151de1b880110046144c2b08fb72b5e4ea29ffc18906e216c42d29065034e056405593a927fe0b549cd90970ce20aa4a1c853106814ffe498850925ae24629d4c5612585481e1b88375094a157421a51418a9a062423780e7240e4ffcabc4fef82b21b9c7c3454781aa19c226ec56306e20044011854709b93eae23291409f0f156483587f511be3e4a7b5c737068e1a047c345479ed63eda206c46d22e6223442e888b10c6151c286839f07de0de4206910e9f0b0dc40088023257a36b47b5c71302dd3a66399856907de3fba73fc1c9238939ce0378c969a5b07249d44999a57a46dc6d6499586ba52a24acc35d1f5e060ca53494f925a16c42d6869d0d021a6c25b8e7e895b119c236894f095a25624b6c88926490bc6178947692d31894394495786e20044011801f003225a487d896c8b3b16744ab85590aa626922cec54b0b391eae0e48fd486d7249c1b587ab12220d14ad5817b1f55244e3998559232e41ac3ab803101260314476cedf25090dae1b589348f570dacad689348d070d1c696436b86d624b4488818f0d061ccc2a58f851292) (ReplayFast.packedGroup 6 0x1672157c8c5190500460088a6d1c8223fc80f818d00220abc54c8743152e1e0470d8d868f03144c2ac87450e7614fc3c9884b1536222c2bf857908ba121423c8a9113761e0454947438a122352157c52f0a2e1e542c58e4111fe407c0c680110e861d14396853b0ae6249c4928c191f3e0abc2dc8e9b02a6413a60cc55902e62a5c25e81612b4e411c60c8a910fd63a7c248883f15260fbc54a42af8a2e14bc3ca858b28ce1cec47f80111f3e0abc82981cb1536129454990af19110abe297946703060aba82bc161152d19be9e0866ea04f002c86650218a263e7a80fc0110e8e29fa7cfc95d0e121c8a720c0111425386e2a181cf06ba3f726a0c4fb20ae409a4aec5d30ba23eda47fc0110e762a723c0c8ff2a1a3efc06a90c2889f0034043416585323852018c14b0062059416940118022438c22785f5839e361a227c01121c614bc8879466875f05140e54011875e00443a3844f14d60d14514444f86861e548dc43af9f3e1e046bc87950f02150c7ee81ce855f0d6c15781cf12ba072a008c747075e113c3a187450a7615cc00881e51d364d3c01181530bea390c1ae81cf221a408428b904d0b7117d63a187450e8e14ec2b9878121d24cbc6a082f905ea39046de871d0bbe17d2008c3af00221e048748e1b05d60ba46a08dbd009605bc0a6830e8023113c00890f92041004600883af203e05cc9f885130e560d6c8b74011875e008c008816f203d415e2e8872aa043073c88685d1228d407e71390e91fc30bac6a745f58bea16e2462cfe11be1113e1d7901f1af10ebe88f87470e86150c29783af20ae23148a58159269e45846b8844f229228ac8358f53108640846c282ed06d145262ac85130a5e519c0ac87470a7e0d140c481a51ea6222c544868f229215fc5458d8715021174236877f2625452e4628543075e415c1a187430e8a1d1c297851322c23f043849021068a247447150218e120d0c3a187450e8e2434471c5b904424cba462c543075e415c88f87470e5a14bc0b988e328ce349446281611439238e51a8345150d113e508834514110ebe1a1911f0a5e40842648173075e0abc0e781cb0a2e1e548a5878b0b164154a5281610cf612642528a15143e28644718a16875f0d0c2978e9b002a054c8ba81cf0396145c3ca95a50f16162ca52844f0be20eba8bace9b0686150c749918d1fb925764ae852f062a088428b87952b4a1e2c2c594a5089e0eba157c5430306071c1578fdca04345d40d68345039e47841a18747123a24848108a86a2eb45d48e891df23c3073c1a1817327e21e548a395b11f361e2a8efd14b039d47461a187470e86150c0c181c723a20abc9a7914aa3a30d0c8dcc5431fb945d61a1854302b245d47ee83430a86060c0e3918d8f2a0a943c55175868624340e78a35122240867968f9b204145c69108e1ea2c3008c008837102de4b0a3fbc7f706d1452e3ca8d4e90971564396852f1ea63d9c42581a4a2931564396852f0a1a4e1c4458f531ece4194425c84b0ea944a6a5281caa23f438c39d911f06b635e40e78941224324fc45b511f8e8e1cec88f83451519332e77585df1995447e39d90e31475443e28b81cb028a162a886c72b0a2e073a874ce290f0238da871c35d0a86060c0e387470e860a7499742af86ba060c157503da77219d2157c315055e40863ca878aa03f1e046c34ffd906e21027f0c2371b4d3f360c180ff038d3ee626394fa9f57192496d92be9f5345441894f9d86a604227a6c733031a149c1924f158816310a787c5d3298d20ee41d80ca9df314e4260852b222e3b6c1e884388987078c26284c30c72176c2dc4e7d89fe0c42737c5ef1cdd39ee4278ed9250939c6a008606825704ac99c4e6f853e4ad270cc5df0e51367e02193e89b33170411585e70c0d36361d8808a9a7b0bec93e4d298bca182268fc22924f925e61db89789a37015c1074cf78a7213042959129072913de27a84f699e308a401682f5253e52b24c5c11713151f4e08a87d299d7158421c498b880a262a65ac5e924d232ae9ed868498c3110407692870f9d308602c844117b349a440a87d101d921e643c89a2935b1b4c25d49ab890212145ec49a38a163ff24d0c3b52aa9267e1b38f4d0ef1267669e86dd1a5e0bdc6a64997a83a12ea198c63124ea3b8412b432f86620cba4c9c029023201d23e9c0590fa5262e4b983b51da621d424347d381221f4a4c4c7a1130f1c6c3b7498582a205c24c1c3b30ffd1606a07858093030e4c8a4951892ff15847db497d876e0e024bdc6bf23a122d61a488b48def00e437b4979805e520a4bbc5cd29351ffe01d87fe92eb1564a1b485b8f3240f22a7c54f10b525ce2e294c892df171c70c496d8f32516a47ec5cd11f90a161428ef892d71e6c9f5496784664eb2358c6330d6125960358c6092c71724787495f8a9a52524aec35b2691256e655801892af0a249624955851e48924a9c5611e29253e4cb801892970064810492d8aca508a495c56527a924a62b193069233158ca08491388e24432481d383270115462a89170920314349ee48ff8ac24ec247ec03b070523ee2cf85ab0c2655f438a48f983124e7247bc18f0a9649da47ace8f11e3088418948e98e92447a433c03d013a4aba3ffc5cd22b207ba3d5c049073610bc8f591568f3b171c63e46f38de646ec6e946f38066))))) (q (q (q (ReplayFast.packedGroup 6 0x4e6c539474589920ff42848b211116222443685530e8a1184a87818d1e1e4d941a2872d1df64162a87d50f145516068188580aa1f13241fe85091642222c7b388631ea62a34545864926064194a86c4cd21251d1626483fd0a122c8444a8ff90e8a3c3c8cdc34506c93c3e51d913314711d162bb81cf150a1324081869907fa4db429f87450022115c22d84f90a060dcc1d492f31f2e1ca4a878f0f1b0235ec09e840b198144a6894919a81f7060c7e680ff01f6545c45854a78ab2529aa85c8d3286d00c641c8030a9f7545c78054dd8c9a299aa69cebd2afe16e2a64cfb51c71318e9aa8c6297eb2e143268bf4998719d406f8cc314a92d560c4818d16a9531e98484b6a98714fc2a0833aa9573d9c7a99528a8e7116ca19c52d0a7e1daaa0fc18d274d49de3738308a077445c727500f834240ec09050018ab24814800939c9fc338dc6a78fe105f23b447364ffda5962224a0f84eb09d2403a7c0cffd06453ac62a69194954b02e49d74a618a5e14fc21a4a5b868a49da525c7eb1ea6280c445958892633ac42bc492f8a86060c9fb44498e6e0d1ca39444394c22ac42248ac7125e0d6c2a68577286624c484f85471fba292c55d854308da1e342bf867b1116110c3568f670bf218047c98aa50dce48f2498ca9711ee28d2497ca97126224bc2a6857715961cdc82d8347146a0d640c18fdd062651cc0c98195043e15e48ca8025154a545c4e1444994c22ac43478a97126224bc2a6857715961cdc82d8347146a0d6452d81831fba2aec18994730a6215040c98195043e48ec0128aa508923e02a54d5391061526e444888b106e3d4c018cf670061406639b873317f1253e2b2894f0f324064a97870709f64bcc4675431869222d41b253a1a74246529c4d3890b7103de06683f7033603dca185137a89611b4898d131109138662ea8e189e7f07446c34a75a26e2372530ca611435233e3cc88cf0e4929862bb8a8729522b247468a97146a548c565913d1e7e19ec3c98ac70d322aeca4d846d138650a4221889528423fe4530939b14ea512c15d8a4aa95315dc746874f152e15dc0e78a35069a52a4a198acaa9530d341a48d78a067033481954a7a73a1494902549f81720682a4dca1b146a450455d50998a2e1caa47bc34511ed40b608881ca8063063474b8559214241ac8cb902d0061219672d8dc304ea33823a8c6810e5e155432483ef213221944698750a92b15748035493a57a520e2118ebaa0af415c5095467997635241398d36a8b732846e582371cc151366748e6704e63852a11cf570ed150761158df896432c842be541386a6504aa07c0fd07e6503aa09c69123d9504626091e927dd3f867f08e26a81f002400980e0a3ab015c2f391d4a80f13e42fb53ff8e820cfa24dc37509354fae1db916e9dfb0dcc1ba845300310b6e16d8efc8e032a0c54389a315010b763a082dd0e021b929a9d35315014f9e01d93dd8b9a49f237fc5630e7a1bfc3b553db8c6255aa24dc37309360062345c69100321a2a9eac3ef031a1cdc41f44a79572129c56153658ad24d928c8c7072321358617c8d608b6f16dc01282e30dc9126e24d8454a79f00540048176a7733efc51753b1820a3ae26b7c2d11add4eb6165830ca7074b0414e92e6a69305845654f218c3a36ec9f34d3b82aa0672699c00d02aa3c8260ccd3b183234ca907c14d268936ee00d800d01b135d6005920e9aab00fc0b74d3f9aaa34fc17b82f91a6534fe69f82fb1b7535c62ef861c9acf01041014d639b3636441d98d969abb35746b38d629abb35c46ba82271ab935c6115822f1ab12dee636822b18dd2de66b98c71047235fa176c2ed16f23f5c180938096f34d24176cd731ae20ba417682eb1b0a356ca558d2496ef2ddc5bc864916f53b868cf8ee124cd4e066b98d5b05ea34929bfc74126eb1594a09536391ba1fcc0d04f098a820664784843aa6934d0ca668ed1001a48929a1c04b269e168c104533b80221e1a992c2d526914c4e2b085131f6d4c3e250866d086d3ba628b858c8b87170c77451338a964afc23c9132882311f43248410a02f0fcc80b530783923db2398c73b0f1e1db2315c7310c561d5a976c74706814b6e18b8a28a58b0d9442088491efe3ed486348e18a9a238474452c382e6261418246f384ea1bca95ac6670875063e0c78345279d4abe0c18359021142c62ac90b0a12336b48488f2ca53f125c85f52979ece21843aa83ed0dce10ec76d8308a50705848238eb39d6627aa912c2ff263d488e34f9282a443171401a837ea40f010c67b51eb88a212d28efc5db0516380421091dea3c30b9c0bb51df85163b6c402824707d147462e0823718f946e602b822900e946361378c2ea2eb167c94b516f846245228b0c093045209bc19851538df21b928a5c565087145260149362a23f174c75f94f10a09443e2898504a21b17541238624a1f3159421a50eb8a320f8a874c229253541a62a6949303411046291852520d21042871c18d272d433624c90baa18747cc0b950af9926322c1908c8ca09f06342ac937f2141407e2f38efe9f3f26749a782f09d37143c8f94e41a98635c270dce432446389a6d9c7eb09d6454a665c00921d5322606a843891ff121447f4c199b760bac6d947fd88f21ff495f48ff8ab215fc425888a91ab1b9c2869314918b52ac6654781a686) (ReplayFast.packedGroup 6 0x3dc8438eb7146654543408a2f0c021aa20d7c00715aa001c253899b147a062415d81af14fa294c823839fa006512a0d7c99b147a06242b6834d063e154c16a939b1ef23cdc0bd839f128e250c5348ab914a6192c20993a7017e1fe42fd9135035e19ec22e846301ca1164561439f869a51b40c4895b0a2e154c25280f71d6e29a4529864b2a2a2ab42858601210e2b0c234839f0d5e22ec4608f531ece217c0d290670ea5362e2e78fe69a83404490244a7800e1e84253816105ce13244d4d08b02e626a2253cda321161e84253834d039e362c1a48a7c894f368c0c487a1069a4dcc16a939b267e51b47bc9097264a1cac0bd8d4104424e64312834912922b445348293053e0a7475e850906824d7ca7d84a69b47422c51481cf0f420d3416a8f7926e60c3499f872b1a820884312829f053a4d7c6d18a39147a1a045194e97832e0d4c0e04db38aca1daa531c6ef21611e8e7c0836485a71ccc0c4856d0aa612f441c8f6710c23a5c1928f930eae0254169827329511486335925a882702fc32585531ea6218c7b381a9240a1d4c29084cd0825062e2a9852503161d5c46e88db0fe6209c0d0827904f6057c3d18801295d297e28491428bf7192c25e87eb0fe23d4c3fa8827117a210c46f86a906d21d4c31585ff046a17ec374827704f6226c049954c936b3d4c7b394a692771574245907a86bb0d7496049379a4a35ec2668d84923700f4a5f80da9217516c51f48f98832109c2a240078d1e001a45bc5e52ae11fee53b8a89154e2acc3d9c18d25051e062848a368efb06248238db311951d6634c80191f311d0e3778f868e5b050c21b4327831a1e0439983268b3b0d141dec733031a0d944208843106e3d4c7b38325281a167205ac1610dde512c8588842816305848ec40078996001a036c51703060d74ad493d30eb1001e058893706b6406c2a9893b0a1215f44458f53000e28e456989c725ae23e4a9d8a7914ca4e6c54540078a12154c2be835b20361d0c45b87fb0a12154c2be888b1ea6062405a8485111a21747b388890ace0d6c80d84bd2a7641940d391c31236247c48e8921151a056c05580ad150618ac3be936d0a5e1cb429f8755107e1d5c37386ed0dd213343228a5f08722a0425c83a1087e0ef43d9806d000d1df633d86990efa2a123fdc4850a12154c2be888f117a223442e888b1ece3d4c444856706b6406c25e8a2b1216243c486891114763c3c0c687fb0e66464c7d88f930c56289c41f80ad0dce1bb437484cd136a1ab433d8a5f145e0e841dd4a5f8a32532c39449b58bf20ad43948a250a32180451748b79362272445b89b88e8714242a9857d11163d9c7a9913d0cf61a644da8a6303121df49ce8ac114be4e6c3a18a7294c728ec96b94a714524e6c51349b58a12154c2be888f117a27044d889c9284206243a189b5273626da49dc0b1126e0d6c0ea89c5146e24ec54483451af124ee0c48acd227a4ba433d869914ee2af482394e50fd524de058892f83aa3bda058c9150161245e0809416922b0d744978fcc8163417405840e9a2fe29e2058c4cb039e02c42a980e9147628e45188a370a1215f496b888b111e28a47b388bd122a28aca0682b7144d245689e867b273650d45139421146503a60c480e915a62b343a18a7925d21e1ea9d8a8a81d313243c3817301d234940b0937d14d503a689e89370cf61424a31888f117a222c7a9888910da0624088855322fe41940d38a7b122a245c538815b02be50d4539846d284203a49fe90b6926f13240b98a7702c234923c3d2e90f0a1424a3188951ff21e1c8cd8a8c91b31e0419247878a12518c1ad8787116f1ccc86b47878a12518c44788bd150650d4542846d056e295c6be864b057612843578a430c022a023c2d37d15111d161a281892755132e3ca84ca8b031294acf44cf88ea0eea265c35b0f161a6400c946d0eb102c682e80b10b02132c8368a36899702c42c084cb20da2b3a265c18909964e9c83682b714c5132e3f888bd20da2b34324913d0d3219ec9718abc87df192435440b18b02154c25e80b1145628ec51c8a37031a1e5474c8785146502c605887f511be132c4a083ee8997132c49c893d116e2b32265d2bf26061b9c3a240b1899610fc00c80b107df448456740b187de06249d38553097a06940d380b10f0e118c20484cf15151e1e0af815b087e00640c48553097a1e1c74c8a89123a22da3c3c3ef031215b42a984bd151624ec49b83450e663d3426793650c5a095ca6a90a6899706242a984bd0f0e069c265840907fe133c5458a8508ea4b9454044cf8e66453c4698756899706242a98787034a133c275850b0996236455f92e5155123661fe84c920b24c0c3fc88dd11b221fc54292e50e011e1e56787871581133e0c48553099e069a3c3c7950f0b1a64866853f0f09133e1ad84cf127224f43ac8acc899f06242a984bd1df64c0c46988dd0f0e21fc20084ce8f0f15b441f914f0e5a2a243ca87869df71b9c7c68745a28e2a222c0c7451df61184a8684c907fa1424590888b1ea628ec51c864920b21602a86c4c907fa1424590888b1ea606249d3950d14ce4e6ca87d04714f5543626483fd0a122c844458f5303124e9c96b906520b229949cd8a78a0b33d9c43186492a1a4c0a77dd13d0d3228cc26483fd0a122c844458f5303124e9c5608a5f25ae)) (q (ReplayFast.packedGroup 6 0x160424c8a5d130205cc38c819f02c23ec46a987eb1bbe3dfc96586831465067e53e8a7114e629bc39b8681033d1c665158a81150629ac0c492828cff1e6c2649307139626e41a38a5d06b205cc4db81611aa1129e1a080070aa6129c2e185090c5e19f642f85090aa628ac1a491428c5f14242a98a8f147a0d148a145c3951228dca998ad0894f0d0405a80070bf6064c0ca8541030e060c1ac93d3213e154c2538e891116223c7a988bd034a069c8238159015618bc22489b91242290c535952f0e0e0c4c10f8221004a170c52b93a7150603ec7488a81229611fc300848f23621ab2317c15903060d649e98a8f1396252453e95372a5e1c1c189821f044200942e18a69283e2ae474881452295170e0fe8308894f17ec2a08a89138a2b441a380ff2a6e563433d8681157a051422b444b8aca3ef21a0c0b5000e0d047b690bd075e0d041f8c99b1d4e0ef684f82c8868313241a083bd095a0d340c589c5136245fc4db43bd8aa61324845834d03160ef40b08a2914ee0d2452f43bd93660aec51b8a29144a3a247c1944a86833a340eec4c9069a2b4451e917f14fa062e3839048816b062c569818b000e112c5d780b50aa612f4545818d15aa15ac1a389c7154a56341b293af1f1e210442180bb0dd220dc7bf883f1ece0774859836f0c5e25d438c85c28317062c22580b5000e154c25e89c9151a063456b856b068e1cdcac693af06ca2a9433e8681017602b44208837107e2e8c192418b88960ef405a8947094e062c7f6872f0ad6154c25e818d068e56347c793af06ca19f433f86810dd21bb40568841106e20fc0ee836f07e1062e7d38fed0316145c5158a83213e4b9c9c6906f14860394542890f15010ac69c18a2a83173fb439785170992072c1ac818306260c3c0c581730562058453542b19f7215bc6a7829d053e162474991ed1a963b448a88681229a2e320c5c1cb06b2060c18982210a2e56a484f891f150615741a082b1093a2a1452484710316295a1a0c517068216245ff4a498626088418782d927a6148410f8a4917ff290c0458a8116fb120c7394a4994ca035c5ff44a7928e112c05a84a71371251e524844b077a02d4003894716f92ffe187831305b20b5c1108521004a033c5324b7d8a2e001c0e58a8f031a438c51e8ab9068a4e3c9c68ac2949f3ec47a9884306ca0d1451e4947928e057c5478f870dde29f24a3c51703060d6484f95a927a60c3c18982d905ae087c1108a8f031a1ccc8719001157229a42ae89470a42293c24e94cf14cb10dc21c838721b9293e52985170ade2ab4045834100de325c2c4848b17fe4542524c0b5000e272a4dac34902c254c24d9c3492a61243e238850b00de45dc3008b7d0fb1112e1de80b5000e243c5698007016a0ef448784c915ae2724225817314f605841a689b3039628ec1a48d269367402c84f920101ca29445608cc52895112e4e485171ef6072c51d844b15824e3455b80bb2736330a487c553136a243c4d98a791f4e256c51c8843213e512c52749b3938e3dec51c818906922a949cd8a64921f1cbc4d98fed1f4e243c52481cb145228c496b906f0a1628ba524c72f0aa6402c84f920101ca3bdc37792d712b61fdc27488e5062e43943408a489def290453984710d02441c42087d511720da408f82390d59243e28b8f7b039628c4487939b20de4e345138903031526ce77b89b70dde256c7b088431362512c84f89b29def3dec7d389b0936b2b544da939b14fa256c421944b056a294a4dac9cb14d202e44da884306ca0d0c77b8a7d02c21bbc9b193689def568c84b4ea5a93e29520c5c64b017226d49028d412002368c3eb88bb11b60584413827b27f608d40c54da381724d8c9024a63821a50524adc16114c5251e2418471155a463c561418b81721abc1b5818b02411aa60cb83531d4913b614b8e14877b02d40ea800705a50c9e0ea8d8685a71e846c3415f82c229f205ac6a9064e145c05a815f15a62a340c6834705a63e9451d42d38e6e3fdc0e48ac11faa1a0c4ad8ab682bf15ac0888553097a1cbc4a3818d068e06bc1de95411472546c45f92cb09da057c0ad88d310c20b4c201897492b74d9447243bd868e04442a983bc928f145c2a98a8b128e3e9c51549479fee07245428fd522aa2a0a354c00715ae001c56a80b5064e001c0888553151e55042ce8a3c864f001c3d080b5064e1aa44a1cacf151a3a2482d8a3b123b060c46cc35908911aa62a986a9159a1424545885f868e450a354c72f02221aa474495231112222c41b8f531ece417c4ba92050dce1914324885f0e5e06341a388d890bf28ac4908a83123a295c0c18359213e17ec07d80d5062614c42a08725044210ec3fcc5d30c491aa6088855308262a222fdc3591fb9129e2a98413868e0ef2193c00715aa2b5c00380b50f4217d4088818306b22b447448889111620dc7a98f67151e3f7c19343418e4e3c2c39541af8aa61bbc7b19180816b02d40038ad7035e0d341a481892a624e640b0817b1ef229ea13cc1892a1d06be25380b5133628ea07bcf5b13d502d6253895b035e02d47d3899b147102d67d3899b0aa60aec51280f7016a28a207bc34d0e5e266c28b82d527363de479b8a270c96481446e88db0fe6209c45e80f71462455405f93a7146609e40c3849902061154127853f068103de4cd890d094a) (q (ReplayFast.packedGroup 6 0x6be05880b5002e154c13c81af06920e7c28b84a30f3e41c489190552b020c9439587270a5a12bc2fc86e70efa3d8453d8a8d128224fc5558ab71f2e268c2a788771582280c344849328c10e7e0588279035e0fc4a918942835f09e405880b5002e001c56b894512922a3c9e48a7d073e145c251879f20e2415492c8ab90e561c9c556852d0bf21b9c2a781ae873f54ec5684279816202d400b8007147a09e4515834714764b1451b42798a2e128c3cf90711ebe103a058c0b5002e02c40d881b3839e1e646c341b18f3256da058c0b5002e001c1cf81b31d1222244458a031ea602c40c49523069206c40bd8fdb04f102c6744888b1ece15dc0e78553147602c482f943714521b9c96288e905aa24344888343212e4cfc11087292736185c51385b904d20b420d9c007016a005c1cf85530806145c251879f20e24154ac0872b0e4e14b42fc86e7081e06241a48f6112822aac49f8ab713464a0c2a7887714f62b045018f97092e06cc344849381ca115a207c553147628c443c8a2e880728dc1f8cfa7159d0e7e1cf8ad1147a062428485531d122b5c96b888b14fa3d4c0d3953d05aa0d0c8e58a6901720afc4e5439f8a2e128c3cf907120aa1cac393852d0bf21b9c51e8189128a252455c8719155a153c92c81af95861a2424b929f08ae040c0e5415f84ea330208ec53d038d005e2ba80b5000e154c25e81af0a2e128ca34879f073e224485e855f092e047452e8183002e1b9c20784930176057c2b5840302c206841f887eb15024f545514493937226f43d989b6881f2a0c550921314e1100e2b58553097a29ac539818d0e6e46248c9411da17a125c22e85170abe22443a7879f28d2128c2ba8553081e25ac52a954b0306402c891801701ca1b9c2498403023a1f5c7a9860d1d4a268c0b08a6e8927552c5388aa1137e170c523415f8aa613245568ddf1586057c28593768807154c4de89c1136e142c1bc81611d5a21f426840178032408c39186170d861d9c29d9035002e252a1cfc0b5035e001c249839f20e251a4891879f0946145c192c40305ce1c9c39586e70bf20c944e48ab71556432c52843258ad6154c26484bd0e5e417c46988dd106e3dfc43f8701031a0d1c7c3904f107e1ddc41e83250ef2056caa580950e2e1dc4937439fa8d2128c5478ab913960e7c3f887db2246294c3d1907115591e8e23b806f2439124e05a81af0f3e51a42518517000e13240c18f7b069e402c89180e50926100c254861f0e460a7418a918b0bae0a9436a4403899226043f787a301161f5405d886102c21bbc201486194de29041bc8ca48fab26dc3ea89bc8fdf2adc5388aa10fab1cbca3244938aa62b5c55c89cb02be29f405d81a10dde1fbc3f8887b0fb627ac26a902b155a0ddc561861f09251e8e4e48aab14a229ec05d84770b8701bc0b0900e880754840d043f19d6606820d7c0b5000e06bc74684030b863a240c183f10dce1c1c453816111b229aa1f8c1831d12222c30688631ea641e41f888d90cfb14242a984c915064d4c54084d108e6058453592d314ae4e9c05f90e08b87170c33e8707222a1fea33ed079126624d43fd952f0fda233a317c4fb0e45170e2018a89068e253c53b83f108331b9c0b08737031a154c4658fb109d246ac3f5896d1efe515a201ca8f15a2063428483af08062ae483c8aad0e3211cc969903f017e29a2201c18d15a214241d783f18f3240942a185fa875f1b9c383815f1eb90d062b28949128a1e64812873d119d06be0038e8d06820ebc4a181af0a124e1c058891d14d506be53b8a89068e06ba1d7c3af15ad0d0600380b51d1a0fc42a983411d12222c7b389430306235c46c8e8911163d9c4a189750c8a1cbc7a9856b0aa6132425e85fb0a62061c43081a5034e05640558403252e2a0a1a0c007016a3a341f88a8903060d021f8cad70aa6132425e8a8f15a2063439985670a124e1c444888b107e3d4c7b3919720d63e4c3ab80ab080605643738ab921061ccc7b387570c8a17ec2989296875f29f40588ad085bb106406f419f85ba1c1c2b28e9d1d22184c39440e98be218f205ac0b501d242f47b6819f000e170c1d7862f099205cc3cd8ad507e20d646a88347151518be0b08a788b8702d452e80e9833e001c56a862f0b863a3456680e9147118be0cf8007016a2b5448f85c38b862a2c566905b1471170e1ac8183151611247448acc873f06348e18ab886d7063439b83470f4507767d88b56833f067c08880b5000e154c26481dd0f363db485e81cb14ba05cc1b5909f073e170c0b08d4e8b8729ac0c683472b1a4ebc34080bb14e6122c538439f8aa629f40af8a8f14a60e7c7d8436b899205cc22e855f0ade04443a78741032e3a9c52a80b90b86058453e900b24020394539836b0d0251c43ea45c3997e3074a0280de83bb067c05a8007128e243c2e181dd0cfa18ba0eec4850a12154c8a181dd20260d2496d8a29144a058483482b50172289a2e1c0070b8628dc0ee89b514ed251e05a8007121e247c31785c30cfb14242a9867c8b87001c2e1462f8c5e2b4248fc4c903170d340c5490f833e04440ea835927051c6653e8ab925062ab233fcb6728962e42253c359061e0c4c16b821f2a7d0d060c683470e6e0d64187933706c9067e05a80070682129c85e845d1eda157c28b879b0aa6132433f81cb2252) (ReplayFast.packedGroup 6 0xd02192c007064a01b42b5844309a228d45648ac72a46185c3d08b9b269226a230bd13d0cf6110c2a684790c9215fc8fd888e8ad7001c562432580da001c1928ac5039e2b2451a9523159611ce3c98d8686832b2451a952315950c960038325068213442214341800e0c94036811116b62fc45d28bef0ab21672192c00700da0c9422192e90f420ff49cd8675039e36845fa8b8514cd0c965ad8bf125d203de7d38bf280db001c19280f700da0d0420cd0fb0e0a1e6c7c2855f217a15d452e81831d8e40841b583c521210dae382895308310d061a090ad0f3642f42ba8183213e0d645658a87068e145c62b85051ede328c9aa91ad0e550d064e1879b0abe1d3c7538a550172427c16484a31ff6037c631406d81ee40bc036836b068256c484f835908e62b5c5468a510cbe29ea1b5c0f700da56c42ad84c1205e145c2ba856b06d60d04ad8902f0a2e427c23986170c1a1cbc1ac81830ab2156c260857514d62a2c5218fed062e2a0c3fb86e71d3647d47df8e93062a04348a84617951e294c53e88eb289518361a393cb1f1515ae07b95b10ab6130428b85750ad60dae251879f1ff60dac0c1835908e640848a89091062a1bec18082e5001a4f622b5c0f70682156419289cb1372104c4e3447383060d649e9870d08e605b479643418f2a0d02294c2b901bd0dae24b810d22fa42e2036c007205e01b40c18359061e0b2c1b58a8680db001c07b806d1595069ead881a6895b240c88341a79e824fc428b8e9f093a0e147df86fb0e3651142ab40f7864a001c25680f70c1a069c2a689c3088602ec71c888b1ea6464c54341a7834e075456285130ac61c148f9835923b5069e3a789a50ad62b1207bc4ad01ee0c94003867d034e144c0ea818306b2476c29486168cfb069c3b9870d0a2613042ba818306b23f947a2831322a2420c3d0465f868e0c5c714452585d620f2291c5130e1a54920d3c9c3158a110c0d3847b1c72560c4458523031a218c5d494f905722e02208ce3908223ddc445837702b23d9ca7084e085db065c1a9865e81ef0c9400384ad05da183407b4419883236ca07bc9c3215a03dc5f98bab031a560a208c0bb1fea38e2176c325095a104433e8695139607542928a7d213e0bb2292c1830aea4bec2928ab925e6549c0b684a68d2b19f456846898a261c3494a8f44882312b41928007138619f407b8bf317f22eac05d847b224e50a20d3c4430176153471c888b1ea6464c0d38ba908222e9a33ec325125d197ea7e8108895b0c9425645578982254c2b08ebd29b5149605d85570a2638e47bb888b02b23d4c4318f672386148c2928e8706ee1384373875515ad0e361c684e08caf02ec2089396864b55041924527868e153439b951d1f610ffe397854d068e00c6a4d951d218e00c44724325800e0c9484583ff0a4e183630684df21f6013432f460d8a2613742b5d0fb0e0a158c28984c10aea060c394904d25e6174c75f903512564252293c3ff0cae0ffc28987730e1a1ca47a286cf0f41112638291f287ff422c5628a870886060c1ac8557068e1cdca8e919307fa06342b58449061e2c842bf82cb09ca0ffc2938322864b55041928007122a183456584df21f6013432f84df21f601343828513098215d40c18f450f321ca48268ebf0ba643bc312465fa34217ea306c915000e18348458acb0caf060c28980ff06b217ec74985310c2f47cc768830e8c1b0c9448a860d000e422c32b870d0a261ca484186170fda425232bc0f717f22eac0c69019276e0b145c34621809e0f92306c32512be2454003860d0a262b4455c8ad715aa170e23c85c30afd183e3d08f448b87222c7a988631ece170a306cbf901ee2fcc5fb84790afe222ca5582b7170d0d8e42183628b874c0c373854f8c92153c3ab456988aa00622a7d09320620ddc77144d1958e2b248998a86864b05e4192441989be1c1428984c123e64fc40a69035209a1c8a192c007064a0ff4ad9841901ed126e7a08fef1f7d106607f88730936144c260857506b2060c9e980fb1f510c9600384190649124e28987051f45106620c83fd215a03dc26f945302b22b445478ad5155a15344988fb088e7060c25344198aca0ff42ba9511032e1d0407b84c10e0a43ec7798e9c881f15342be850d1559100e2b0895328ee144c2608f41070a0ebc9f885b9272243021d7c4a1288d0c9684583fd000e0c9407b851328ee15845688a8f15ae2b544a2818d075e17ec1ac80fb03262ab41f8c8d523e50ebe2a695270e1a05647df81a512622ab2192c3fd000e06bc07f85610a260d7c7499435003217ec2a1878d0d2a0c948f9839fa8da3e6a192c9530a260c921bcd15106b90d061af8f4526750c963868fbf057625a213ccee70ce106be2218ac481ef110c5f940b58aa603da058c569225d005e30b860f0d6e3af47f99388800f02d400b80070aa6132405881af0f3206c40e78279064a0d2488a834122d23a244458f5310c6183433e894f02e6473c5354341a22a13241a08a4d06f205cc53b8161062e348a1bcd115154e24cc49a879909921c1c9699191129e54bc392865f1566195c30b8379072636246c8829505a10d0654487992a0e18843fd841914ed0c9613c818903621e645688509075e188439283410c3e2ae438c8aad08e64b4c81f80bf0cbd09e60d885530f0228f4515885f146d)))) (q (q (ReplayFast.packedGroup 6 0x1fdc8888840833f3c042ab418f9d863c04a4a408181023f8a0c5c1ab1d76072c2c090a30e4905ee00b806d1ea2001c0368017146a132c5648fa71595005e00b817b00da06ca0bdc01700da001c0bd818b031e153424984df02b2067c0d190651ea6222c56a83492a3e3d220d1c4df27e243ec1b8804d204e3adc382854d0926056415481a320ca3d4c421888b289615f434a84eb1e920d2495d8a5283471534249943114f9067e26f93f121f60dc402690271d6e1c142b1851323ea124c0ac8fd903b9063e0c58a370926063a0c5ca35158a41742a69431159505ee383817b0a9a41740c585130ac6137c87d872909ba25740ac816d033e068c0ee82a928622a3a154c54d14963ec20eec2a91479068e38382d503463d3a0cfc4df02da056428987070e52137487d854d1e5643bc0cf81dd031250c42a68f55081d077628984dd09be05640ee82a98a4e28aa0cfc70705aa41440cf41dd8a9a103c4b8888b033e3d4c0ee418b82f641742a68a35159645a40c58a8682f741740bd818f146d068e38382d51d3a4dfc182865b22ae077c30894e2831f137c0ac89b315a105ee82e8b5b17e606241a493992a6605ec7ed8ba4802f01b4003818f0346005c154832506820d441cf83ff0a9a50c456b43ff86820624ac195230a260af453e8ab914a6183c18b8ac306d21a4424690a9074621247da840e873f01b451d806d000e063c0d1801706a20aa419283410a26153415e8a3d082228c451292db06d2210c4248f671f6a417c44b86e727710d46154834113620d444e4434183a211ca192c2a90a9e0d045aa42a9946e1a3c1cf8ace81ef05644d9401781ee005c34481890a9d005e07b82a9064a28f44d88a3b1e8a144c38687290d6e1b3477e86c1082224341ff8a31002e28aa1f7c2d525fe0d340f094d2864b270c2218b5f16c211ec435864f0a9e2d349cd8b5485531e4c7a28a3481ef28dc567868f0d1203da0d1c06d031e001c15481a306490d46a9189ca8347068c3d08f3e8347074426881890a9e068c4e4854d002214943288ad283470fbc1a8953b0a9a00448858a8b002215349d0834303462a121a8d13d0a9a0044885818906a21a6455f435186a2144c008859d0e310fbe00889c726da144c1f78699003223bc4df8f9b0cbd13462688a3b136219f451c854d232a1c0444586e71ece3e4c515467d8022153451c8651a27a19ec2899195090a223c45e86ad0b3b17e43288728864b01b40c781d1064a0b4a1cfcfa715a10c961548011000e01b40c78ac503a228dc192839f17f626944d3936d0d323e6c5f6950501ce11c49b0439f800e01b40c782a9146e0c9456281d10f0a2b342ac8657227a0d4434c8019073e197c5594325831e2712154c06d031e001c19281d105a619f40c4854f05521674a9d8a8c8b3b06242ce953b0a261c3439485f905520d6c54587198a9a465424288ff111e37443c6459d8552271c2a6859d1371153e2a789c289a313445af467d947613444d882a914720d6c289870d0e5217e42a69195090a223c45e86ad0cf61e3447f818d145513462a689c30886195c5ae4325800e0c943d08f4515890d162ac8744864b2b3c2688007158a1c34289855906b619f41a283250f1a14bc7e081590e890c961ad946d1e8a1c3434c877f0032436c192817b28d519f61548a888c1f1534a3e8889111650247a98f6727861d522e1c6e71ec9153eac18442831f0afc0c7440d968e0c5c5a74403803215c497d43ef8a9a170a192c3130ae6144c26086991f361d64a159150831f01b40e782d300da073c307832507de100c206818f0a4b4df4546418f8c1e01b419283ef080610340c4854d0a9e29e45458345031e292c7d882f90a49153e192860f0022153c328c6fb0e1215fe1ad877126d9153e192860f00da0fbc201840d039e144c2a7835b0cbe35e41a28a82881b1034569893f128244f47cd8a7b0a9a1c6415d84790ca22942206c67d127a24e489e8f9b227a23a433d8939127a1534289865f0d323e6455a8abf08c210342bf8aa911160e2c7a993bf09c119f63b386fb0e120d4433e4771a8da1d623b3c5130a9e1d9c38cd13d0cbe1a6415d87188ecf197c538454f8a9a153a38cc54d155e44dc5234651a262512a201c3ef1476194451c80110ae61c0437386fb145644cc98a840314611c0651591331462197e008936d0d32006428985611f92197a328ca39227a0d4434c8019073e44f434c80190cf623a432f8a310ca228ca201c4030a1a28ba1f7c1cf146e1e145678a37159a0d441f786fb0e1219f6a36856a87df23a489e81890d32006415d865f227a23a433d83510ab2144c394946d0bf215ac2e984e102b206943f88f53117a210c1f78b9728962dd232fc01112a650b49f893948c2f1bec384856a8a9f11e42bf888b1ea6218c7b3854e8c1f0c94307806d0c2e1534192867d03120aa432f8a5b1519197e192806d0c2e19f415487870a261c34394854d02220d6ca36859d03121534490869511163d4c425865f20c91a562bf890108f24f1c540467d855228ec3868a2b147244cc5188fbf2a4e28bc0ac948d1201197e0ac90db09c2174c9ca4617864a13443078acf05522b342ac81110b3a2a22154c70d0a261ca416a8351227a0c34a3686170552257429892ec8c2f4b342b5c759227913460368a36864b0afc1924341a0c2) (ReplayFast.packedGroup 6 0x7240d080b9137510062418a90868307a43008dc90e36370a0d4c64f0681062e0038a5880db05ec03681a9016b3db485e879b0abe06240d6800714da062c89481cb152e415c54884a5016a2a4a0d4c06d000e29b40038a59088e06242b681ad000e2a742ac872f095a13cc54b9057097a4604377850b20be2a4446988dd1d3e20fc3f9887f152606a420084d489e7001c2ad81ab1d76414c89481cb093212942798a9a895b12b422344f395222a4c7e78a94895b001c28b8a9d0f3e2a6c1ce82b713750e762ac8189035a001c088839d0cae072c54a938d1525111e0038a9e888b1bbca909046873b111c340915f122613cc43888e721c9062e3cd87050315069e3cf90528163118c3a8406d80da05ec3a78a55217a1e6c28b856f000e29b454f8a2d260e26ec7538a7f030610640c68737152e05cc82b9047097a154c60e87eb0a0a427c5228f6f18d601bc5488491093a2a540588a9280db01b40bdc007153101b60bd8007145a001c53f8a9d14da2a7c0368a9720ae1d0a036d541000e26ec84f8359030601b497391db01ca04342ce8a9480db1564399818d000e513c0d384a30f3e01b45498c5101622a520d3c4c1000e291428b856f1536438c549895309362a443008483209607720bdc007145a145c003899b201648040cb81832b522a745368a9f1376039454a872f02f62a5c8c0895b09ce13a443788e50eea11143408a9309462a6a0bdc007152a26ec4928ec7073a069c469905f0dce03dc0bd8a92834f001c54a89bb0ade21b42228a930946069c2568a9a8b631bbc82f459d8ab2001c2ad86791d363b1422e86e71e962a6a2abc649152507060be81930381153e40293a48a4f065c7ce45259f8a3b72278c72f240913ae44e8816802f40d400b44dd87e6014487344d18092564a01cc0390b61133e77e91ee892f1c2c30d448d821a504a239c5bd2445110e2b292b4882703549874411805e262a207c5bf12f9103604886f287ff04cc4bd42b185d60ac21f7c6a325010e861189484873f0bf49a14371805a47421b7c40b24410dae3a48ff286d30d647e64363805e25ca1a8c0492add0d161b783a0868315548e643398b3e53ca192cb8f21a90bb61189564856308b4a4842a98b82494a0bdc0bb02f506662208cb481ef156c74d819902fe03da0eec3251cc106ce84e899883630bf49f6419f9de636b20c7d0b505d905ee23290f081ef156c28784c10ade4e2c8fa818e81cf329c64b406d821a1a4424b91ec80a315c49fa40179d1e4022003c00700da005c02885170f3e414c0d880e7146a1c9c3738f611591039e28b879f20aa14bc9c2905315950146036801702f606cc02880e70dce1c1407b8f6115a503de2658ad481cf06cc8a38f2d02b226cc56a405180da005c0bd80e701ee1c140d98517033e07741a481890ab629444d994d125be0d949cc81590cf61a040728841108a13ac27884f3257a2b047bf885d06ee01443bd8ea321550146028866315562adc30084ce83bb067c0d98705010a54cc54640858e0a0d34a368084833f132c3828ad683173cb46d6804d0a2e062a07bc01702f63cb40ac806d228e039c0d980f713662b5c7968dad009a56c42ad85170ade1e6c85e836b2ae9063e474834d1ee20aa207bc01702f6039c03681b3031e03dc796418f94ba451c56b40e780da005c0bd83390e1a132c0d986e71ec2039c9528f610ab206240c78a7d151e20f49e582eb06c5063e1a28a8e81cf0d34a36870d099606cc3738f610e9e56c40c484c10a2e02140cf82b10cc607744218f6710961d4c0c7864b14fa294c5348ac301ce0adc4e542b183ba210c7b393031571077653e944b14a5067e386874f0ab61bec04288c5099606cc3738f610ab206240ac81a521621fd442188df0ea64c0c32283410e1a409c1a695b10562156c28b91e9033e07721a0cb7728962e620cfc71b0e1a136437d95b10ab615bc21b8f090b12155c1108d5d14a502161a687090df61c34ad8855b0982145c2b782191dca0d0495e835122da3c04133819f056a47f413c80850499067e309819f21dd0d462ad851706e21c6c15d81cb03550d0638695b10ab6145c1a8871b03b90ce60bd801700da06cc7968159068a06cc0c485591e5a05640d28f5310863e9c6d6804d228e56c42ad851706723a6c8fa814d25723f6433f43399f4e1ca44ae8a8f03470d34a3681a2836728e40d983390e0a28ea19cc5171e5a36b4026818b0f3628ea154cebd067216e20d9c1b303bb06ac0e581451d7506ce486879503661d3cad8855b0982145c2b782a903ba1b9c37d87090e36417c46f8ff906ca0da41a1834104323b949978351257a0dc48b68f0104ce0ad48fe82792276021615d81cb010a556c65843719e8e013c89d4351a04e45b47a3804b22750d0696d8a24864b162472842b19d6e4d140b741dd8366156c28b8f2d1b5a3a6c8fa814d25723bac7ec81dd0396467451441dd8e5e04440ee840d1a820adc5a542a98f2a28f20d9c1b303c251b41a1836525fe210c9e58960836706cc0e586790e1a36b428b87291e5a05b4851848b0ab625740ac95b103460aa4306872f03962d4c8de82b0855315645278b568367145c2ad870d1e5a56c451e870d0e52257408881b303bb156420941b38e1a05b451581a391d20d3497f932504423c041f740e781ce11c42ac83172896)) (q (ReplayFast.packedGroup 6 0x1bcc7fd84a90ab639643b38e670d6a1b146cf8e6b1cc2393c2038035116d1d9e06f8ce904aa275c579811504e61d162768d188de70ef40d882bd01150ef627180df19d218fc0d8808d19420ef44488ffb095214c472c87190232399c35a86c51cd64d9c1f289d90bb2110433b8d19054234c21decca109c6037c674863f03621d1473386cb1d7639641de86f28e8b328427180df19d206c438c8e590da20af43a2840b1c9e20143aacdcb04ea242a271c2b903610956204840b1cb20f4c72741b183622cec59189db0c7e11f472c84bb04aa2ba427183d307ba393c730875505161d246e5475596762ba45918e670a16102c34f87690e0e33a4735935d053e50746e544e395d22c8c59d847d1cb23284271828d051633a46e5811304521a2668c858b853a37e2271cca115d22c8c0468e670a16535c2b184e30b1633a414486951b95162e73380ab081640ec14844e384fa09fca2d8ce907a2138a12ac1b1056a18fa0d8c1b10c1e037c3a78ce92a9629520d8c08d03620a0412a834d23e109563448ca104aa14540d8828d19d20a2c6e582811c2a024c136808d063e162c1e983dd04a6393c730881d0b9a19049248749846a38da344c1b10516372c1468ce905023854046868923e20a8c14d87488d13095428a81b1051a33a41458dcb00660a0470a809304da023418f858b04a6207441086410f8e0dc437d8e611a320f4414e8e4f1bf208a40f7425583620a34674828b1b960a0470a82b50116328412a8aeb139a1a240898e591a3247ac3a8c29d0e9339ac8b08df884ab32846e5945b0452173c7f38df88363023415a87490ea20ec43aa8ca103620a246e58e151cce09b418f82548d6f207432086b683633854733826d063e33a414880930052096440e88211da61f1c1b786fb1c9e346488b8eeb0ab64b84150833726a206c23aac3b1011a0c7c3aa803d297a036a3aace151cce09b467482910126096440e8ed306de393c88b92471d751d463a48e151cce0ad4136808d063e1d4467482891236372c6508255805a095440e86410d2a1e723a8ce151cce09b405580930522096476e88211c9e1f1c20595908e930974046474593ae2b940378b128e873aec1de8e588e331024379470b855a3462380ce671c2a18b4112826d0496091411f8e61052237e45f185e71dfe346237dc09102260302344c6890de704644eb46b78b4a1a561198e368cff026468c461b828239621dec409080e186a0dec2971a3102361de8695011a1adc6c382b9057a037c67489d10cfe34640de82a5052e0a7470d8e6b1c2a37e4379808b194245846e58805115e0e7c72789991cda353c26693548de706f472180df19d23fec254852f1cb21e243798ca10232274c1a389de8de704ac02080431b96393c137840715e519fe33f808b1942044c4d7467f8952396408a89ae811b2c1434a83bd161a023433f46ef84da037234ac69507791ade0e48d868d2b1a545838b0f06b2390c1a38b4312b20a94ac246959b0e1a540de810d054a390c73595850d5a288c1a3868116011ab69f98b108d2b0d644ac8e431426288c1a38a108d2309b4164468fa9423982344c47d08ea275233fcb3f068e410a33ecbd717b611d45f043bd877a361c15f81ca8cbf26ec548806f1489196e4aa945a877b0ef47a885f48caf09bc6744651853e37e231fcaf71646276c06f80bd19d1046e33a811b1ccd183e33a85af1ccd0ef66c383bd0996073a1dec3bd0c26183a30dce67108e393a309c6131cce0adc33a4613856e16ba307c1cb1b0d18362aa94368b6309046fc45af8b5e2be4592864f168116be2ce8a550c9a2c9a2cec64b22b50ef62ce86450b5e2cf45918b0515be0ef459f45af97fa2f945d68b6317f61554965950a8b3b142c733456d853e53aa08dc11b17f653745f3450b967a4dec59144f38b7a556208dc11b171219245c144459b5a108433c44198b4616bc33844018c7e1d321ded2bf2596234a1a0c1391b0d06a696a81ca82df05bc8d09346834f0b446c041a199ae36d41378e0482bf36040af8d5a82f7335c6da82751c61046e325864f17c902d613683bc81634f0413c406d80da05ea042c06b11ba1f74090406d888e01b405880b5010903de3398637227102160c481ad04da001c04280f70cea061c08d81a0834b37141748e208343001c536817320ae352208dc26d035a062407b8675000e061c0d98dc514da2a7454980bf0352482417a8e3081ef001c0d38a6d153a111454b40858a2e09b40c481ad000e128c0d0811b0b0229b44928a9d153615643979205088a234c46e8a9725961fcc0d98a7f034a03dc04281590dce29147a0834115210686251851703410e760a8920a8343001c54e8a9b073a26ea058c447016201b20c3c1870c9619345e0418797a6193c5df40b184da001c5168a6d01622a5c0b99057030e3db454e91811a9e142c3cf8a91153641bc32586751a91061e0038a6d03421fd446f85b1153a1e6c6a740b1800e156c20c8a9d030e19e47628a9b080226ec0bc8499152602c454a44018e5e481446d88270c96001c05c827b213e4f8a0c3c1c9000e26ec05c826d153a156439781871526037c32b8ce90f3e2a6a0c3c007153a156c260856f04da128c4a98a9b0c9640046d1818702b209e47a084012601135600380b9017e27d2256cdc719ca09bc70841a1800e) (q (ReplayFast.packedGroup 6 0x6c473085e51cce16f41e783b10492328406d8ce90ca6227c4508eed10a20dbc72785e1009e11bc1368207047649c46fc446f879e0ec473381b11cc216f4046857707fe39ac329889f1106179434f862908de12dc21f868488df0ae415e8a3e879f036c6748e67011a15dc25984ba8363092465080db19d2399c04682470da20a740d88df907a2393c2058ae5074308b471b424981b633a46508e67011a032c259863f0361032e06d8ce91cce0ec406586f31c9d037635c824881b7399c04680db027a049c09a8e591a32328406e8c910512255c70a8e610b7a1a941dc95631bf208ec4028e4f07ca101458940dd9942372c1d0826d04e2385404e829901c239ac02484111c9d036e733808d0aee037c13f82891c2a372c3278be3007a1c0406d891b013e037472c867f079e398411586510f650f3e72c808d1b720f3c7278455080a2c7c23789d68cff273423d8ae481bb19fc06e464f81be0a246e5827f1c2a09b42bb8ca10742396434485a510023b6432780df04da0a246e585a510023b64776827f1c2a0ffc73588810b151ece2e08e591a3239ac35184410c623a5445988a30e92179465a86071bf20ec411f94be8f47066468c47958f9e1e263dd80728d671acc882467f8f0e1d2473040dd807a04d49958e1504e2171c31687871cc203741d883d31c9e1dac0f78e6b1016221432940dd8f0e398401e81352656385430786bf1cd6179406e8123010e346402f8eff1bf1037601e81352656385411f82c31bf2037477f867e8f0f1b441ee860e826f00f409b928a835706ac23d89aa8d2b08a434a478592ee203a34ac2931bf11a266e586951941194e34f926c8c9f49cc68c43a19b9632843c28e4f0d2a01242e38ca1005a1694404880b0f7a1ed4442864f0ca6174c73083b90d4a0e843038df90bca1e02329cca122020ec403a805500ae1a22327c11108f61214995864f0ca51e166e585c719420ed420283630ffe215c11488ad1bf252ec3c0c29f1cd50306060847b0191184e6e58ce9194200a42ec83b10efe184c08c8e5908a20f442e08e608eff372c650826d04de4f9470a8e6b0c720a5c9498f3b1a321a74730945b0b821794a4391d30c0d184e67484e31b9600a406087c50f8219043dd8ed906e239843098d19053a46e46fc46138d8a4a4c70a8dcb19d2521c40d82290ca239aa065cdcb04ea328401483b1011a15dc0658e5907a23984a2d837110121f1c37d8d1907fe39ac34f91e68197372c13a85c7194200a408c84090c26032c73587c50c8215b463e477d8bb60a2c700477b86de215c45685c5011a15dc3a88473012239ac1ff8d188ef302443bac1150b251dc63b8822b0b151dc63188f2503dd1dae1ff829f1a3237e43b3c22b0eab166440081ee8ea300d476a837e8e8b0a2c2718ca106ee0ec472c83e50e861b14a7385c926621c1c736445189c602342bb84511cc20dc440088091db21f1c37d8d1907fe0a5c735926f1c29114636584e3011a15dc2e792931c2a114406087c50c821a5492544518222044c25b8d1908a21d423a1c119080e4932379cdcb194200d4205836f04ea1ffc42c82290f9237e437d86f1853a3462097c12f010d196e1d9837e849317ac12490628c9f18b470a41ab835611e450045938766164a313c2a51a31184e0658ed72975183e0a184ba8b27101c2df924c89671a74650808d0aee142c72c86d10d7e39847358593087e12cc08882c5058e04cc68c80910c1e393c76e87548c1f16f420594f48b2718a473085e51942164c7278edd1b96516c13a85a5119220022c9c5e50b7a0edc378946e8a170464204850b057e27f2285c40902321a7401483b9076a398472786bb1dba39ac6e5862904ea171c41d44e3812602443a242598c7e39620d8c5770976396408c84090357281423f89fc81a3176488040b387720ed4730956d1c9d023605980d1036204d40d582c715d20234362865a811b03440d881ab058a2bdc059813d1cb22c8c0468e670c9e101459e8e4f0e821db402492350ac63bc20d5c0b3036204f472c8135024e03445918c5318aa2cec23a846316322cb4864852d0a7e15041fc81ab051a3cec79383e483570344733876d0a1502ce05981b101ef04fc6c340b3836218fc67480d1164606c472c8409080e399c72780b3058a0b1c3628ae9100a516a059c0d1164633a472c84091cce101c72785d9016606c40468b3b08c62cb40d593e501ed02ce67480d1164606c4059825302863962129c409080e399caab8e4e816733a40598ca101a22c6459181b1058e2ba41298e590da23984a2d8edd2941094e20483b91cce046e3628e60816732840688b1919d22c8c0d8808d063e2cec23a8e59096210fc0d58af7023602cc3268e6704a619cc31381110266346402a929329623852129d2350b9e1a3a0d5cca10052044412940d183620afc0d880d1027e050c2c940d183620344a52855f0c2503460d8808d01a2183c3a7855f0e821dac52a876d0bae4a4c70a81ab1b9609bc6748139027a16420d5d1751dba443473094a11429034665081b1011a0c7c13684e319d204e409e812701a209fc14681ab1cb234641ca8e151cce393c04b836310320962271c1b109c618fe0a28d8689c71d0c50b43bd84aa101c7338d9f1c9d094e136831f04ba385404982531dbe03020d8c1b109c618fc06f8ce9077a) (ReplayFast.packedGroup 6 0x396206dc09d1c6e0bd46a782bb21bd032673380c71b9609c41498e14816732840598e4e818f39ac733808d07fa031c730847311523b6406d80c9194207cc6fc82531c2a206c9378d19012633a4144882884a7091413e8255147d07ce1498e1510361bc2064c0db1cd602341fe8473115a1f1c4558ed311523bb47408e4f01920fac6fc40c9811a0ff411d8293100a38541448ce9012600a406440db9cd602341fe847311523b647768dcb01b6385440d8d19053a37e41158880824700cc78840db811a0ff423988ab0c82372c1b88ca111523bb41498df90456374c9348ce91a3209fc41440c79cce39ac04683fd01b6255c2ea824719d2048c65095951c2a024c93788210f8e032406380350222393c1ec808a8247255c674808d07fa00a41298247052609f46fc83a1147d036e7338e6b011a0ff46e581f31942036c67480330246094ea808e14848723b406441239b9602347358e6703e6328406d8ce900660ff414982971a32024406487c50c8253ac6e940db8496372c2e3862907fa090c70a80db1bf217a40918d1929d63bfa091c5c700b6048c09b83b107b2396472794bb0076214c1bf40db853a036c68c8e5910363b34a5d4243849609fc51f829329d507ce6e585c71cd6090c70a81f3053a346435b881a8487171c14981f39bf208a4ac341b19306393a097d26926f2030a08dc05b025d03761ee80dc81b7017c1218136819700a4048948726de030a060d2630e1502cea508e812802194a046c0cb01661df406580b3036233a42718dcb03e6396408d80c105de3984046826f1c2a0a5c68c81150eea393c2ec93e51cd63a8422080f713b1023606081f31cb2046c1d88dcb019602cc0d88ce909c6023406d8af304a60e8c23d83bd08f2393c4e7838b15f204b49f2889885df07cc72c811b0762372c06580b3036233a427186c50b9e36e49498e4f1c2a09bc12940c183e6396408d83b11b96032c05981b119d200cc271808d04da0a040608e150f8a1f04320888304a6393c6dc8e610b8249241158df9053e39ac163c3ef0de1094e2e684070ea1046e06580b3036233a4046955704a6393c589847f0766046c59241f39b96032c05981b119d202342bb845d0d96050c30784b7079a07cc33a82c713ba275c4e7826f1c2a0a5c94985d7203a270c8b9888f117a4be433d9472858f032c3658dcb03e619d4059808d0aee183c1e98e4f036233a4163826f017a385494985d7203a39b455884cd1a9e00fc96142c783e602cc046857701961b2c30783d31c9e0f343c38e61028612dc22e81b119d2138c3228af915e60b1c33d86ab29922302163c6751cd60b1c22d94990a5a14fc0718672858f0a5c3b88e1483e702cc046857701961b2c30783d31c9e0db43c38e610b82050c25b843f076211740d88ce90066075c271826d050238543b58e6b0bca18c43b88d191036207441186411da6226c44381f307021a1c37591730e6a1c5c453888905de12fa0d8c28d118d02ce0658ca101660a2c0d58ce9058e396408c81b107621d147278805048e08ec730916f1bf10b1e06580b30bb60a2c36593310ce618d4228863f058d114688b8ff121390b1e06586cb0166176c145808d0aee4cc48ba910904931d3c123910d29ce081c40283b105ce1c1c0258e4f1cda1bdc6a741ab8bb60a2c9f28e6b1922011c4aa8957037a385479c82250476398472c86311a3237e4351819881673284065808d1b96114472c80b319d2138c1248e6103560ec43098e4f0b9a1d0a124cca108a239640598ce90232032c2718dcb0772164c1248e4f0bb21dfa0d5c6c50b9e3f9c94981ab1bf238548b08e6b1f660b0478240b388a239646508dcb005a032c14680df0222049c68c805501660ec41638e6128b60f9403a80490bb21edc07093e51106027473583ef1c290b1e68c8e59019602343628fb31cd63a842208b1f08f22cba059c0cb051a037c2288e59194202340598b1308f22c6c36282c728b62b8a228cca11b9600b406581bd19d211841d886131c9e1734228826f0efe38542eb85cf052e39b4a2d8d19290e1ee440189671c6d118606586cb011a15dc31f84ba849300b493d8370837b04f414680de83633b747278407076a2c4a06dcaf308c22bd2065c0cb01ee399c06d8ce90362396420480cb037a091402089d7022a34640958d86837b032c07b80db1cce33a40d88e590812372c13a8af30522275c08a81bc8197399c06d8ce9036239642048ca10e320924065850b1cc20f943528b25058e0b14402450b9942092406583b10362396406d8ce91cce1c64123850b1c9e445c7a28eea8a1717143a18091096734641ffc1311b0d092673380db19d206c472c8409011a142c589847f164906c606d8ce91cce02342bb81b102861e1c73085bd0492372c1228041248e393c2058ae507fe0ec41b7877b10ae09b413988a51c0238542ef82930ed237e459385e70b3a180a1ffc08700be0f3e6fc8255845e38da124c08d0aee06c43c38e6101b633a4733827504920ec412a83d30ef6393a124c5770f0e3984307869d0d7e39ac3a485e50b7a4ab46e941b18c7e092406d8ce91942399c1e783b10362346408989d70816393c1e88e6107fe11be11c8e3687ff16f40898029290e27343dc823b0f8637e437d864d23a906c665081b11cc20ffc118858a87ff02342bb83ff1cd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbbe04683fd018e05d4064828b0efa328435a85db0c6619c41248e61053e0a1c6fc42498bd60922163c77d19420ff4217895712aa393c730823b1d0237e442785e72abd0326063856d0191048e6e582290ca103266e58175018e02341fe80c919420b1c70a82ef19d200cc13781230f8a190463e81ef0b82393c730824b07b23c12177c29f1bf2372c1468135054a34641c08e610bce0bbca3f8a068703092c94640c99b96031c0ba808d07fa03246fc83811cb20b1c70a83bd19d209bc09187c51022346a1dec057005a0ff42178e4f0b9a0ed41bf88590f7e01d408b86268703372c0ba808d07fa10842148e4f19d217341638e1504de048c8dd924a82eb031c0ba8e61070202340638e6702ea39841218ce9053e37e42f3829f1bf20a9468c82991c2a18b41398efe8487090c1c0c29f079d090e1218dcb0532385431683fd0702328414f8df90bce0a2412288051c9e4d5c736829f1bf20a6470a88290546346404b8a07101e20bc428825b1dea0c7c70d839f1a9d0e0614f8df907024f7c72c438187fa108c143c9791c9d090e14f8df904560a7c6fc85e705323854138862d1dfe189a0bace67018e023435d85eb019237e40ba8ce90702443414380c7053238541398093011a0ff401482428703023406380c91bf205d46748e6707fa372c13a82c72a063852163c299018d0a1e65080dd07b210da0bace6712ae15b44ab8dcb0532385413885eb0d760a9468c8599100216940f78ca11c9e092c1ec87f8825f492c4008eed1a35032614f80c7811a0ff473580c701921df4650812f1cc205d46fc8231050e33a4271802912f249d4727880f08421f0c72c811901850a1e2f28ca107fa10a42178e591c9e528435185bf1ce23a020bac12f1cc2031c064877d19420a2c04683fd047625544028ce91c9e528427185bf249a044c378412f818e03243be8ca10bb60a2c735808d07fa255c1238ce9040e201427180290096393c6a7812f1c2a18c40ba8df900ae0a1c40783a124e90a1e0ed836d105e21443d3825b1dea052c18f8e6d115e389a0bac0c9018e176c3be8ca112ae33a401484e30d8a02341fe829d1fce34641d880550702030c3c487c4825f0324063828b0bb6091c103800b0db61b1404682852696159481c40c9818e39ac0468dcb019204bc73082c71bf205d468c82971c2a09bc6748429085e0bbc72c8e4f10ae1a8c1d988a51b3105d66e5812f1cc20b1c6fc822b0b82075c0638e6b011a0ff402c9269101e1f0c42882ef19d2138c0198287018649f408a82e71cb21084727836d11fa1e9c264814902ba353c01f817485df17041fe8429085e3964727803b0cb50b1e735812f1cc2372c2e080c9018e02341fe82931c2a09bc6748429085e3964727803b07660dfc4278883058d0a1e730808d07fa3284a2d811301960ee4a5084211cb104be0648dcb025e031c735808d07fa1b142e782ef1bf20a1c70a826f19d210a42178e591c9e0e2c6508e77049642a4a7588291a321104573438b8b9a00ec1148057076a520492f4287811a031c6e5812f01920bbc6fc86c51cd60ff431c82971f7634641438ce909c600cc1c080c30f8a2044a7592688703044c08a8ca11cb2361c125832f87ba41d2143c08d0aca031c6298c55083e0a1c19787411e3e0ccc18642ef8b9e1b1473583fd053a3f9c68c83b105263854137809719d210a42178e591c9e110401d85cd06fe213c3e581b122f632820d8c055022e03b2064cdcb018e02341fe82ef1cc217041c58e15019237e411581b119d2048c8dd924883630ff4214842f03623962064c0c7070232847358631025e02341fe80c908520a7401e81350f6603621c0c08d07fa0dc440487c710ae048c74083808717372c1778e610b82031c735808d052e34641498df9045649a4407880303de49241c0ce4f085e33a2177cdcb025e031c04682ef1c2a0e041c594ea819333a427180c88717031c2e786c51cd602341fe829d1fce34641d8881b103a208476987c7024633a42178e4f007617341bf43819c2a39ac51f824b048232846fc916124ea33a4407842f100607bc72742ef9b9604bc1778293049653ac51f42ef9b9604bc14b8d191cd6328401682ef19d21bec3e288110d2a28fc93485b085df031c14b8d1900aa0234214842f052639647278df9022e0ed4874412f818e39ac04683fd04da0a341408ce91c2a138c31880c9a9fe048a063ce6b1cce031c13680c9025e3854139827119d2372c4ab8e011cc216ec129917b079d094e7338e6b1cc245ec6fc825300b220a468c412f84da399c09792a31c020a4c73085bb1bf20a5c68c805904aa094e34f9558825f399c6e58275296e33a2064c0c704da39ac733808d07fa3284064812f1c2a09cc67489571cc216f434f825308de02ca129c9571cc22014211823b1cb237e40f9c3b905d904be6508e670c5202341fe82931bf207cc73085bd0d3e08c4059825319d200a414b8d190226024409741f3852637e404683fd12ae33a401482971a32044c04880c30f8a20441d09268819332840638e6b1cce18a404683fd1b96171c13a827119d238540648df9045207cc730869f0166094e21182970f4639620f9ce6b0452399c06382711c2a09d4674802d0b8e09b4314808d052e346493e80db03e6393c2118e590d4206620f9ce6704ea33a413684112ac2) (ReplayFast.packedGroup 6 0x38a161c6730c6e531a156c01d1d22037a121cdc319c209bc70642199b7a381c1378cda839b554c660411f8b9e50649af92988003047c1498000825f09d4674411f823e04bc70a8e6700021e0434e862d0d3e1a847308e590bde0a744ab910d1a3233a41d883d1012e09cc727825710320dba097c0010432000414f8001053a3464735811f1c2a02340038e67039a04bc674827314b249cc15b882313f61ed405d8113022a11cc6508e590ef639820e6ce15011a001c73382b914b209cc674812f92ae4ccc392411f9c2a372c04680071cce09c452c82b7064d036e0e68c708183002400980d88003399c06d8e611bf2179c0468007000208941218ce9023e09146e582751ba6296440082911dda04bc34f80c11cd504be13a8602823f090c6748df901b6398404680071cce0004650812f023e0b0c1568e1485873984733869f053239aa08fcca1011a001c11282c31c2a09f452c80b927be396415e863f023d0b0e0468007055b09cc9b5412f848633a406d8e61011a001c7338001044a372c13a8dd314b2202c16182c105221ed40978d19055a39ac34f84730176047a121c0db011a001c7338001048604d4122803d1d82372c70a827126d5090e73085bd1bf208941268289008e3ce468c840d09da1a7c3528e6b1cb2090ca6244ed8bce49443038e15113e0a6477692691cd5103665094a10772559c72c40db811a001c7338001048e372c06d8ce904ea4daa129c47f13f104be6e988090f7a1f1c13a802d081a031472c40db9bf2000406d84ed000237e473382471b96171c1258ca1044a09c409740db848e372c1258ca1005a399c2e382251a32094c70a829904fe39ac06d927c84a709c41294283813a0a0c8c347899c1648ac66f40c58122044ca4380c507620ff425d477f8e76475a3bac289230d16961d884ba8a9f04c46c042c5828a360212cc1391b01094e2cc88010b490736660811319e9047e4ee800713f5046e1bf9261109d03de3e98d08816709b406c40ad8a62562a000c0b31bf233a400080f7015a399c08d8dcb011a001c5b782b714b2094c3258b708237023400380331ba620243de8b6f16da046c650812d028634642068e588237044402b807508fe0962056c0f7000202cc6748df91cce02340e6877504da09f40568e150c5a3284046800716de2db44f080bb1d6212145b488951cb21f7c08d811f203e398207bc001011a001c0598ce91cce03dc1628a5904ea02fc6e5854f16d103de00080b301ed1dd651f8805017202fc4f389e30c961c6480a89e8815b023400382c913c209b413e80ad0226385468c8331054a39aa1e6c057079907366fc8001016633a47338dcb04ea28fc1488dd310023bb414b81cd00b234620e6c29924be39aa07bcce9011a001c4f080b9057228fa000c0b31bf21dfc1d08ca129d603dc7338ce9074232840208e370eea08bc136827d1cc238543bd80931cb210246c39285104204ac0e68d19035a0454000477f9bf20e8465094eb1bf21dfc12a8e608f0f0a8468c477f85724a8a3bdc7870237010406e83dd0972021c08d8fa08eeb380495185df0e491dc638c876c8ed7333c66b822d18bd1d266388cc1023235f23a2ceeb0e26445a3a1c5130a323b6a39ac52f10591c6629790f68e2f001c50f47018a6244b21a0c1312a8d094e3b487072ae502ce059825304fe0d04164425381661c0470a808d000e399c38b8dcb05124ccc1298a590ed2061a38bc27127751c2e5e6800716751c060598e670e023852129c3fd1bf2399c4ab88051cc2393c2de89790486328412a82528e0337e404680ab059209b41448dcb29d6001c5b78b6d13c21534242921f20d2166401b88010f391bce0ea81c281671bcc6fc82bf053239ac733809d04fe037c8c380d907fa372c024803d0b8e393c650822901663984368838b1cb11bce3798df9057e0a244028e4f12ae398473380df230e0ff412189790daa328424f94be8df707440d346f3857202347338e151b96001c1388a588de30a7c14d878a8dd7175477746b99916326c1398c5e8d6f381471882711b691a5617b8e568d0b1a14abd8de48d0b1a141148e171b691a1663d8227191d181609c955a8b27164c3028e2f044e370a33fcdc704e2384232dc65b1c8e0ee464a465b87660ed464c460f8c1e396a329cc7b193609c4645464f8c9e36c41758d2e8c9f0ba417a8d388c0b18142c9450b8a16394a313c6271b8631ec11c8db48c4f189c11982351931189e7178237191d1816117822b1b69180e2f385c10c0a479492442af8c060aba309cd13196609d467d44bf897e37ca307cdc304e23832301cc7f045608c463d45b199f609c4682459d8982443a2c9cdf11b4e08d46f2456d9ca6370413a8cde8a17382c1388dc0897f369c1388de088df004c005808888c3188c25c44518aea54d2205d0b5038d0fbe75b8310879f102c5494065808e013c21d4063821e018c03243cd805201d21decdf71bda133469a406380c6043a1c0cc4f1886133460b42ef9db22202163c00301d909262f285e91be105d61d88396819317a46559274818f07bc724408d818e05d435a863301921df414585db194219c41248e61011a08c4328408d818e05d435a80c90516176c3198671049239843be8ca1011a0ff41638ce909c600a414f8df900ae0bbc2108e5902320ee4061936f00e9)) (q (ReplayFast.packedGroup 6 0x14343e0457d8aee001c52c8a7f0e6e06342a68567097a14242be857f276e1ee4444888b0dce2a4c0ac883f1ea63d9c2fd830907da465ca1b8531100a43ca2bdc5311fa10b2684f82c91f220b240038a59000e29fc2bb8007124e24942fd81950a620d64a9781830e0e129c47888cd00123a44201857b0fad0b261648577030617eca9b8543027e4fdc34bc7a100010c3e16c830e8ad320140da42cb8dce0b2c183455982b20c221b9c5590d2d032e08980ca83030dcc0c0445f8ad2117a1d7c519075d1feea0780c081a310bc06847f98e7a454a3fbd46d11e91fd6a1c8a648fe74bcc25347f185ce3f823f7c01b1a6503ee1ac80fa8b6f08c48ea45b58b6a16da3f6d1df222d0dae02b8cf0820b0daca1d4019821a006408247eb8e96458a3eec7b9262a056493b47d7a83e2a4a2bdcf5311163a2454b451da40615ea1a4c3490a39100620085448fab001c508451f8a62401228ec841116a280c7bf851f0a3a4b223e3ca21000e2a7238bc7171535100e97984030a451f060ac87b9a91a4e1a2bdca930af62a422bfc54b1eb10eee28c872906b70d6ca368619230615fa1a2c47f0c020d141dd47b588fe11b43da8a908af73ac42bd89bb08da1ed67f58a948ef71c34847457f8afe1bc637e90da871b05b4288838c8aab155474c46ad8c661e3234bc733031a20fa0b1ca0b00de2852015c02b02c51a260ac84df20ad19465988007178d18fe1a3958c8c1b1ab4587421d8d2e0872030c05d00c23b1a2cac0071411162e25284368aaf45640f844e3a06610da1ffcb4916e62d921d0c557153902c626080b086630d64163432780de31ca163d1db27610a1e3408a1883e7001c51141ab86ee218c7b3909282cb1924306412381fe051a071c0e308b1047e58589d308ca2c22071c45709f214b42c640df99fa044c66640c5818a32dc08c8d1c818b045c0898cec811b16f40f940019942031404682971c2a037c73080e31cd60004164829d024e37e41438ce88003038c7358001011a0a5c70a8ca1051a0a2c6748dcb22c2162a06fc001011a0a5c70a80c519420a746fc80e31cd6047c72c80df19d245846e5828b07fe4a3208fc0e31cd6023414e8df900020a5c70a80c5194206f40998ce9059245841458dca81c70a94046cca1011a001c68c82c71cb2047c73083b9024639ac22086a301c5048e0b2829f053237e470a82310355047e1638e59194234640b2808d000e048c7358441023e27e44fb8ea12835047e1638e591a32048c735844100020dcc650816500aa03140468007056e047c5e2898f178611e45d98bbb064e37e4149829b0de238545e493db20b603ec5ac4327811a001c0628b6b07423282091cca11a320594062808d000e0004193828b056e048c4f043278bd63c1431986b11f6650bc82e869a858f3284000808d1a32059406280070c7e0b244f0828b0d110316062825382220c9a0b2c77b00010316062829d018a02340038df902ca39641988e6b04a6372c1238e610d460ffc4fd42539942089406282971bf20cc47359275102a1ef40b28e5900ae38540468007005a0b1c03a825313f50cc615280c4858f023400382c1024e195c52c41659942015c00080c5052e3854112808d000e06f40998ce913f6138c0b28e61054a39ac8b783312942108426a4165811a001c4fc854d000206f46748225194219142fc824725ba372c4f9826f07a24a6c72740c5994202340038d1902ca37e41208e61058e39ac0628e590d460ee422080e3976e3a845e240c5858e05946fc82411cc208ec6e585c1194200b468c82250002031470a82810c7e038a163c1650ca10316000808d037a33a41128ca1000e031413793b482cb328468c8055044a165473081651cd649a43dc88151cb21ef43e883b908820b1c03a41659a3232843e08e5902ca06ae1dc85e700aa000450391490f6a205467481ab0f7a372c01680748f831f0468c45959942346402a82250faa39642ca8e6b088249a440a87d101e23f0c6c345959a3205943ea8e591942091c6e5802d0002173c02a8225011a1f1c674828d27ca10bc72783b50b2a01d23eac2471b9600041128ca1011a06f43dc8ce91cd605943e3c00704de4daa3bdc117022639640de8ce881c7328468c80550002038c1fe84211c9e52843bd40c5805a00040de8ce904de492440487c70f7a0312143c231011a138c8b083311b9609b405f8805050d1f0600081bd19d2138c65081130462015c00083eb229220541d894a10fa21084076843f0961037e000812712aa0a3479c80df1b9601241fe838b1c9d1ee600081bd19d2044c271805724ea20543de87d1290e03b41d8843f1b0e051425c41bd885206f22cac0010f6e1ee47768851042a16541bf83fd27ca4a4c13685991c291ed61fe83b900ae00041f58979102a393c3de842f132633a2071c0e30ce919ce32d8672855b3a3c15647b39a0a09bc67d44ed89da317a3d1c1b9039d103e017840e8f3b119423d8bc28f17001c4f0478185ea38b22f8c5f107d11dee9228e8088bf2f745ef8be508be2faa33ece091a6e133470946739ca2325c1db8e448c0740d43728e8e8ad32f5433e44ed991609bc63d437580c20f820bec17d29390dce1b983750ad111ce0038bc286730f64021862519ee48c419c440d997633742668ce6858730ec8c68c0881c7531c161852d0a7e) (q (ReplayFast.packedGroup 6 0x44fa469c26d242122fe136920c915f09b48db486b84da3d3a402c26d10092136426818a814f09b405346ff84da22ba33bc86b0315197632e818a851f0a3c0c5428b8516062a0fbc1f7031507f60fe818a841709b410542898512062a146c28d0315035e06b818a84fb09f40c542818502062a13fc27f03150986130818a84cb09940c5425f84be062a067c0cf031507d60fa818a840b09b4102420784da081a101c26d04050ae615c818a8ccb19940c5467584da19d2338c26d0ced038613680e084d709b4135466b8cd6062a334c669031507e60fc818a840308040c541ff83fe062a1a5c26d0ce10b06160818a84c7098c0c542cb917e4b2c1a5815911a60b2a336d3750315136e336818a88933aec2ad850f09be1c1487d86ff1f5a1da4026873f0842455c22484da8a9b15340c548e9844221ea473cb35000e2f2a06ac0d5031523969cd818a91c70d3419288e1869a4cb206cc0c101b2220c04e833c91bf53a401248dd912e1ca246dc135206d23662af876e91af37ac6498e3b1c7a166c71f485f900a483490b885e91ab0b446af42ef9dda0bba467d29d03e11ffe44c831283471ffc0d147c18ffe1f023dac7ff0f69063e3ff818e8aab1ffc2aa454d8ffe1532292c7ff0a4911263ff844891971ffc98c44e18ffe1382272c7ff09c923263ff94ce918f1ffca2e44a78ffe129a1adc7ff06b504163ff810487771ffc1dd42c78ffe0b1a301c7ff0c050ab63ff82ac88a31ffc228440b8ffe102a00bc7ff002d13763ff84dc918b1ffca9f45218ffe14823f9c7ff0fe5148e3ff852281f71ffc07d48b78ffe40ca45ac7ff284522ce3ff92ae82131ffc08445278ffe149a07cc7ff01f122c63ff90b4915b1ffca6543258ffe0c92455c7ff29c5229e3ff947a91471ffc496489f8ffe3fa244dc7ff1255088e3ff822291331ffc75b48978ffe446a44ac7ff21cd22463ff923891071ffc780487f8ffe3ae230ac7ff0c291a4e3ff869290fb1ffc81a487b8ffe3e5a43cc7ff1ead21de3ff8fca90e71ffc75e48718ffe22c2437c7ff1d2121ae3ff8e8e8b731ffc2dc40258ffe0092431cc970d4632622d9c5a70b65218621d813d08651cb609a872c90bf1c6497a44e38ffe138a12ec25d0315214e14c82908d2b1a546e0484b87621892424cbb3176a2f0c2348bcc83771ffc282845103763ad20e0c1c110920bd46b048499aee0bec6ac41c1838234aa423c5d7289115ae2b587a0907f0a2411d92a68caf195c6e544d38ffe134c7ab483d85a2365a41dc925000e241a15ac2b5031520de9bf818a905b14649b848278a5e478a051c7ff03c6028a411c301269e1b8c3b748198852073215bc2b703151ffe493800712111fde383937e8fbb10a4acf4291852248640c547d7869a3e521a4c3492081068e16a8305069a068c99f8e188f8323a48e0943a8f6b0d344788f748317062c50641c583aa07120c7c267031d1d5e385864d0ea5118e3a9846308e711cc5964753977a001c5914733800e2c7a387c5630e1d1ab635186a11bae37fc1148ca88d1703341fb914a8d132d240038ad88bef1a2c2fb4663828a16244d641c18382348a30dd4191661170e1688d628aff15cc05893c10a861ab4338440385fe100a1f7c64b288104be733812f1b95008e006802302a20fba2bec7212095155629d8535209a40d22a6d03523ed1496a3688e28a3b01ec99345078612054418244e589ca140c1d588b089cb3aac22d854108151386083810b20190b2e16590a089a7146483e449b890645da224d4591d1d007e01f816e8027007c009800b00361122227c46d090a27621f8c30907e20c1a224cb8f2641100e17e852509c10fc617e9256835711e4324942911163d4c7b390650ea61b9c0ac81ab09c10e8698a85c30f710de6319869a8663005422742c9808200fc18441c185ee34820b0c1e520a100c60188577038224ba018c577038207547b983310892001c4928a9f14fe058454b85130062216c54e4031800e11242bb81c102c22a5c4dd818d2b062a4c2b081d5059200c424d83431522476c1f84331800e2a7c54d81c1000e26ec758888b1ea6249c49284490aee07542a68f7314fe05847d88737152e056434483a10a26198c198416182c223820e0d08b0382001c53f85470aea060c0e08007089242b454e873309a62a5c28984c1031a0b240088faf0f262a6c54a84031526126c1bc4449800e0b2453644038aaa13943fe41c1830615dc74b8007059229b4201857714fe07042fd854126362a54003854d0d123ec47a9888b24763a245488a970e0a41e20e0c007153e29fc39b82c914da060c2ba8577153a134c54b84c10a26141401883430bf6070429891f31da23cda018c7370a9a00c2201c007153615dc84585fb14fe14c40c98403000e0b24536854d0d123ec47a9888b0a3a3a242838449152d100e003908b14fe2a7c39b9537153615342bb87a1074200043da861a859315fc20187072a5e0b242bb8007124e060c1ac85fb0fee2332201c183000e29fc54e8927124a0b242bb85fb094e14c40ca800903fa100c3ee8509152d0e8654e83a115261d5c23c8a748a3b15e428e42c98afa56cc164457d8afa15fe0cb85770bf515f616480070aee2a7c2be8a9d0f321c1c2bd85fa8afb001c2bf8a97213e15f22bfc00714b229fc39b818d0e1a4edc5498f892a4e) (ReplayFast.packedGroup 6 0x61447045698ad22602015c2eb005504960928e828cd3079437085b8868b14341a244dd8ae21372301c6690c051fbe26387ee82c3058448a47f383061fca0b1c1110cbe001c0b1499b9336029a4d5c6c9052126a658e80071771269e17e8902934b3a144a349a3933a0bc40b9815123f1133e61d8c4904e230ba198cea10662133a4cdc2d52985266684081ca85c73e7c17182f09327393c72c8ce9134232824c5c155060d260e22c845709f245f24b9c4db086d245e318809704b515ee017857a91831c1c18448b993f200c44e9487f8da21b4c39243398ba60ce2436c05917b102261d8808890bf2ac44e1847b08ca2fa2399c42520891bc637889f908fa1c2a378c47b08f227ea341c69d08f211b439986828d271a4c5e1847113f11a4e242846d13ed0816424800704091a0e986846d17751a0600389ae8cab001c50d461b9dce176433845798d263e8a291c6010d5d11260038a0e881704440ea4369805a07aa0bccafb000e2e2a0a0cb9f000e2c12094c5db069504061358197081503d6252855d0245020615f80811cfe04a407a848f0202077c00080410546060207ac0f5000e020473f82bf03be03fc000804103060d64000887f10e2050403c88491cb104a60408e7f057e1c5c07a800700622f44735867b0d02245c5e140f5857e020473f8449057e1c5c0408e7f025219ec48b80f506d205e472c436983be03ea094c369057e1c5c04081290a460ada2aac34720162c12291c64b1cd6399c269c5db0fed112600081412a6d0da6224853106d111260408e7f02520afc4c58b450e2e112433d86810c35112615b84d3010239fc09482bf131611249d1855503260afc0408e7f0a4515562cf85a1205217542f0869b163a10dc0a18cae89a7020409482bf01aa112473584d30b3e16842f090170d35134e15d89728893176c3fb8e6a8253020473f80810252112426943ed8b8a1952094c0810aca0fb40408129057e1df400041298aca077c3b687691bb204a4a7680cd01a622c2291c0410001134e26d80d509a6257a28dc197069f0d3c19e44d38e320b04775444989b603544af81290ed1104e2258955202d0fb615d885e825314fc2b2875f0e2610ecabb8eda824710dc21a85db07ea0d2a040c081008e010409481c9094a048a094c129000e04ee0188a9882530afc0948081009e011c22590fb02761c5c2098a1d0896286c102828722e6222443685650d56191421d83ed142a4b6450c4287850e288a209c20511723dfc2098b0d167e2cb43419497238e2c12209c8c11f6a22e4436917316722cac58b86810af2146c96c420582f22cb42348b1882f311fc2368b1482770afc0948081009e0104006800903be1284209898309c60f942ed86110c4621bc378820481eb2cfc3408b2c81030afc09480f5094214640bc80810e0e04ec794880482771284040870703be04ec79581bf8bb6081a040c91b0102080a0bcc4a10aca077c2ba84db01aa25f434587350a720fd445884d30cd904a60bc87a081eb03d42b2812909b6035421d854106d104a607a81df089204ec4848565025104ee2b2870702531dbc46688270e3204a409d80cd116206fa224c5db03270aec10340f5857e3b6c69687a10326033407a8195284a148c12f4193857e3b6c69687a103be15d445881930aaa11243a187050ac2136c06a89930e6a402477545558e0a1d0c2b085e103be108429189931dd640242aa8728932700540fa91f28a47077c2ba84498892246a0c9c1df1db60afc69687a10e0a50b43a18561098217842ba8523004a08240c981510ff223742d483f51129262e0038031179d23160ef8025116e23124c1c53f0a5e011c462c04f086915ee2df83b30bca500a201c5bf076e16da1f8c5130e1a0fc418383090c46100a163c1830ab613041ac82c70212006446285430af6233410f85890302254c31990ff0d35254e1598941050111264a9870d0a2613040c1877b0aaa413444d41a385aa0c1c182804b034509b63cd844881b309b406c460b84da182a46dc26d11b5217e136885e8fef09b478145b384da16ca0c5c7f70315260613691fe8e1f1c3c0c5497d9912062a2bfc26d0afd25ee8e5818a919323240c5456984da15a21f8c26d07e1004e009818a92ef09b487e497584da4eca058c26d0161180e301818a803b09b400e40c184da03024b9c26d254d1dfe3bf818a85bb09b416e497184da3eca20cc26d083125b613693d692d309b486f46b384da1aca2d7c26d0b5d25861369410836709b40d94017802e062a290c521031509e613682788d531aa40c5495fa3ae062a4aec26d27dd256e1368d668ff709b43fd495984da45d24a7c26d2429252e1368998929309b46b8494784da461a4a2c26d1e41104e209818a928709b46dd47ef84da1fba4a0c26d2a1124fe1368fba927b09b481e493984da4d2a433c26d10cd24d61369598926709b4ad146db84da1b6a498c26d2b3924be1368f3a925b09b488246b184da1ac2495c26d1e7124a613693e4924f09b4700482984da20a2490c26d2ac1247e1369566923b09b4793491b84da427248ac26d258d244e892818a922354b40c5490f84da539a486c26d13dd1876136861c921709b4a3c490984da46d2483c26d1251240e1369322920309b48df48ff84da4d3247ac26d254523be136924e91db09b495448eb84da)))) (q (q (ReplayFast.packedGroup 6 0x1e2415e80c1100a10dc15f86fb023e15040dc81b72452115c2aa411f857e0af415c80c1100a10dc8408359053a0434914811f000e0d744ed834715fe1e2c0a048b38182077c15f82b9008e55144a189470946026c45986fa932b069c15c478b88f627c232fc5290ed9130e72984c3192d14a63a0890a838b364c6ce8c7912f235aa060c0c10a520afc79f80c10a520afc0c18359038a197c0db8d868cbf14a42fd434f869e3ee2060c5290f160afc15c82bd0da61b24367865f01811d363ad874c8cbf01ac0ea955b05263b0402483e50cbe058c00382af13990306294878b057e0ae415e80c103aa41dc63845298a521e2a45cc6d30d9215b23ceccf9022a331a3c5c2bf05721e2c36489df0e5515564ca811f000e276c2aa83472789047e08f88b900621e743a949df8f3e1e2a4edcb3313be119459449d38a862502450c1d103991e2e45086cb0d8a0afc15c82bd24360a5c1498e6119d2372c72c8d191bf20454115878b13990dd6020808b010612a428a83748ef31b4c09744d59afe330467a8d7b1afa13543bc40f79c5a335c7198e3101ee37924e1cd111a02319c2cd8d0c90bf217c204840c9377472414a93fe9343274c7024999846e08ac6434529894614a24bec295052e0712204c97d1c9e325436486cf081239224bec9a1080e327caa48c6892d708c46ab4927852e0a42473cdc10da6372a33fc67f1cc5228609782b88803029c20047ed83a2057a395c1d502bd14a615f85288d03201421b464f86a647c2039c05500e50f362f38609076e228445288510f7a3a0405e83cc8ad7396c4bc8e4889eb35146f78d0f1cae370469e8e54898737bc722859b1ca1127e09e9544879f193c9ad43819a8635142038cba867f1a044dd431180b6009205dc0bb0982195205dc33f07020c441e7828b093e1bfc05d449f87020f3c26080a91db6276c18885db107e13fc189853d02720a844cc438186220f3c14584c101523b6c29c852b093e10d41c08c530d921d8433a449f98460c4414584f50d9605140ea86910b1227ea19fcc23093e0a6419f449f862214f427e84ff067e0a5c2618295038e4adc31c828b0d8a243c49f896b039d0cfe1e78311051613040548edb0a7a14ec27a833f0702514417f87610867243c39543cf86220a2c4df823b09fe4a2448143118982131c18883cf062213040548edb08660bfc1c0443386223ee426080a91db6077c29e84ff0702177c3da43cf80960bf40bb431198920c4429c852b098202a476d843b181213040548edb079e4e7c62143cf898202a476d8007079e310a188c28912ae13d405d88af0e5102ee26080a91db613fc1c085df107e0c42054c4c10152445c0ef8539098a14ac27a80bb08660f4424f871b0c22567c290897d0ad5127e24f80a8886713f427a843307d202a42f0892701521fb4219c0a90982445c24e84a108651fb626091170a7213f429584f50fda0a2421c456b83aa30b224fc24710090c0e10f88c8817702a405d84c109fa13d43f68c48817702a405d8f2b100902ee32280ba851f0ad477540bb815213d41448ef90e5102a624f830303fe02ec17e81df04fa0a2c0548e6f1cf902a614784fd09ea0f9c05d83030a7a09f4144804b03be14e4263805f004a0a74054430389ea127c05d830305fa1ca41b7c5d502c10a3e24f80bb05fa39f205dc0bb09ea13f41f18c23028a07542c48c5281771df405d85df124e02ec2ef83b1188631241449595181230ec1b780931cf502ee05d828f09fa13d44ab828907ce04d4aa240bb989e0e04260852b093e13d427e89ff07c60f9c36888e7051e2ac422e85d50bf20b9c1d881df0a7613145008a030ede308c0a289c301762cdc4fe8fab18b62c0c2c4856a94074cc43a78c170dee310a500cc07181a2804998874f0ded28065008c0e93ff1df44ff4a01898227f41c08ab093ff0a3c2608381156231244fecf1518110d3e29e853b069d127e27e84f5093e0f9c1f1890f1846051429e853b03961aa484084c5098e0b9427f829d05420c5224fc4fd09ea0104a45824507c2050c99c8c230a7a13fc83f81ca851f27f4147849f094214e427e852b09ea27fc21d8a010efa0f9a500c2470d2127fe4fe955d051e27f424f84a109fa13d41f382450d2127f629c852b05120a2c21d443383aa308a147c53909fa14ac27a8433086a0f8c1f088f5051d195632a8a9693f7091c39549f99a6e09bc69749d788f212144eb498b82aa053c183489191060284448898b033927ce6238c451dcd27beaa58cc693d727a477382791d9e1d7478f49e98ec610c433a49e785ce0bc478d899c81b31d0406c49e38d4a1a8c731440980d6102408c865b13f9274e718827319ad15ee351857a889f274c22784711659278630e954693bb0bf49a749db984e30542668c2a93ab0eac085845493a7113c4ed422f9c6208bc6f949d1a0e635ca4e7c90b0a8901a627c84fb00d1272e6ab822d18d9272683795448b6316c468949c785a2366a4e2c2391c611ece3d98cb293831d7413c49bf8bb6012c10344b5896a27fc2b649bd8cea18dca1985d71d9d26e62248afc936f145c7ea8690936b10a4aa249b3889201b457e49b1889229b23c7c6391d9d1dfe3c7877e89d713ac10b42e38a0e0b8a4d7d46d0ffd26063cd8fd2831f078c0c740238036008a48ac2e71f3d100e017840291c3) (ReplayFast.packedGroup 6 0x27922fdcd1319c6394c08a8091052637cc610854f844e38c2162c2931be509661da84072486521a065c7970a9e344c12c80cb05220a4c6f982991cc637146718091022208a461082c481970b142fd8c9b08ba1ccc12c8ce30a9e344c15b82bb100a392421b8407076a2da400380ca8e671ccc3cbc5fb19351cce3998e0f052637cc1168e308e67271472d8225049e175412c82b7040e012c0b1871b1ccd0b161628e528e4f001c58946db9dba3c3488b45fb827e36022d7c1df03c6073222fc5010ae2311ca89845e8b530c0419983350e65138e6178c43182231349f38c348683049c09a8068849304e412482b184761532124c2031be2015c1738f31041d00ae15887e1106600ac00383188407011c8d18949040616bc105891b044a397c2d185bb11a608ec64c8341049223ac68843bb85f21f92124ce47068237c402b802f06da3b046f881d91cb63834316809707760a8c72e824924d2203c41787a710d2245c0a486d9063e0b9470f43bb9c1a025c72d862d03b2499c407882f0f4e096c0a4831f05ca45c21a0c1391afd09ae367812e82c70a4448787d70283058c2ea8247040e002c0a0910d0b5209ac36d83070bda1bac7f388f50682145c39080008683153493f80bb26520d041594141848e1b6c1f885d5040e0034004880511ea077c2a6865509c60eec0a092f70a0643ac0a289368283146439385fb0f420ffca33840d028239922fdc8cd130217ec0e7954689c71284271466987ea218223dc47d08f61c2a188c03d01320c422adc1350a9902060e7808103a915260e79380898715dc265806c896b16ac2d1887d0cd912663cd9099230a130a1e6c02d1a1e347c6f741e99a8634d46a3859b1a91048e09185770996163c11c806d13720f340f4843309320ffc2c7817b25a2069438d85d10dc23aec38a44998a2e160438d89a283d31264252871707fe37140f482bb15ca2b9c576854915dd10ce14c84b4879b163c11c8123123603d4487829311a60ffc6f98c9b19c6392472d82310799048e09185170a9a0a6412384330ab6162425ac23906eb53bc38b4123824606ce097858902bd048e11c82970a9a0a64091883b0ada16b44f188650c4612d44c184570e360fe43e080a68247163c2658577127606cc03681230a9a0a640af85890ada16b44f188650e36188c4dc92d10c960dd22d6c2390e2d048e2c781b30aba08e448d81230b12217a0d9c5170e4e163c33485ad036604ba334c6690bbe04ba334c55d0b1e132c41d856f21b21e5c334887311f61532334c56f0996163c2ae90d90f2e232c2a68295298623ec33448cb8aba3a7c265856f0aee10ec2a2891b22d60ccc03688b3879e26e23cbc26b267a029c79a458f9eda42f40a2958f0a99156e7b6858f10be22cc3cb855b0cf23b1420481cc8f2f22cc42f81730f2e3db42658577083250f44ce89b29167217c2c7955a90bf145c2c7885f1c32278242fc1b31eda132c2bb89030f2e10648d7806d299a26e23cbc79f217e1b0c84c458f9eda132c2bb82390b1e01b43cb89b91346153414989b910be08e40af88b18bae1c9242fc09d11b625a4126871b13391e5e14b88d30506036c19f458f9eda145c2c7855d0cea5514219812e8cbf157c32f478ba9be21e2392c63906951bee12387248dab0fd403240f1807652ba077c0a7139d0016077800501e11b36a6180a68d931b3425c46b5a7524c4c3868f188d27366c6c88c7512f235a20dac56103691a460f282df1132238a344c5430a6e14f42988333128119f63a3890a8cb748cc640869f1332357a1e6c5bf0799186e779861a8ca3427c2a64621817626922dec4a51d7504ee09d8a128b5f011c2ea820a8af7174c783435386a6430a2b4c14f24150d4e288817285b712e47a184ba831f065c1a982db031e0cf2227c44f000e1a4a2aac83b11c20092084c8b102110f361db83cc8a9b08e434844d592be136c38c44c38abe145ca6f89810df21532254ce1304de339a246ce9d10451026214867487ff061c00385ae86eb194423489a8862b2b742388ae0857f232c98e8024857b09ac15b42558082188211cc0c102c61df436586b50d8a1b2415e82b9100a09541fe8e371cc239ac7278e59194208e42bd4255857a0ae4060880502c61b2c362877d07ca255436482bf1325058e12a8293052e0a5414c82bd0572030440282bf0812128c1ba912b07fe402c0e581630d9e1b4418a4163a016072c25184d518e212a40b143ff857a0ae415f80c104aa0a5414b829308120dd48bc83ff2582072a1ffd2e713a235e41ff92650d110c5640286d511ea1b6c16a848d284e3cf418a448d8506058c64b8c7718de31d463287d318b9102612a8293052e0a6415f869d0812074c6c08cf51b0e35946c186290da617a402c8d7d042e11046554409830625f212ac4090d7a1aec35f82a5053e0af415c80c1100a1a7470a8e671cc2393c6fc8d191cb216f41d9825524a11026459811f289a0ae21bac80511ea0dd20b1c163067d0d7668984051a190506266867d04e6392208fc6cf0da60af415c80c1100a0afc08f81410df60d4c3278197091a0cdc479833d0fae15a414e8827116624344ad896d09860f9442f41418d9e1b4c15e82b90182201415f85770946252c3cb95450f121f5c486895b12da01b41f2865b0812103458b411f932a1e7c15c86d31166)) (q (ReplayFast.packedGroup 6 0x17ac15182a51a26025c08b92671ca6203c40a8351100639244b3836d0b9a39943d794ad0ba2052417382f5034a3b4441d8d4923e221cc4a740a3806e37cc718822d00ae0a246e2820f101e200c1b481ef05ce4b4417a81a51c92352426c839c80a755140198c9b006e37cc0018e6307fa0a94689856b022e108c72940338006398c0198e67006e37cc02982890006398c14c8e0f054a344c6e28e31044e084c77092d105ea069418f83011a91014e0298e530006398c01b8df3019615341528225048a092c6898dc51cb601642e085e7042a205c44280a309061822051ce5b0b8237cc3d28e3080a701ac6c080ab006e37cc0018e630196117415280530b120484689854d11de1f6c3ef82451cb6223c4618dc50d560aa4889870a80a70a246e280031cc60a6470780cb054a344c02980a3297e1344724854f0ea9028e1ee83d31cb61d9c72440539b8a08942cc82131c62200496882f503de352472483d322d500de001829f1cc500ce35e8e668007000c051803301960ac2001cdf30146032c2a681d7026e326c0298e53006e00cc1238e5b1d160ee40f58d13033230842cb80030b6d07ae0298e53026e326c01982471cb60ee40eb81eb22de338a0f5c0a30066075c09b8c9b00a6394c1238e8b1cb6100c724804f1255075e09b8c9b0146014c72980330232045c6718d13008e24aa09bc0a30066032c07540a3806e00cc09b8ce303ae09f40518e0f0c62024c12b829d103a49e46f941d7826e338c0298e53006e00cc33d80cb1a260244220811510da37cc0f58c9b00aa52cc0eb41eb83be010411e8330826f0a2401940f185ce0c72075c2450a99014e22e8d81019617ea01bcd81006e032c0ea4037806e344c019822501e201dc6718053022a4c12029cd81044a032c078854d006e344c019827d1c1e206c41087d100ee338c0488053296603ac22081ad0589014e0198225019603c40208053010503c6019813701e2075e13e8e0e81e300cc11280371a2603c409b8c9b19c6044c02a80cb012e206c1338820826f0894065854c806f00cc01b8137044a032c2a68c9b053a37cc02b80a319c60a5c70786310126095c943881c826f0894078c0cb0a9a0a2203bc55b051100de01982250196010499c40339b8a075c0198077006e326c02d8927044a04dc72d82351c6100de1148036818f24c44a188f9066a3b42051c5e9006d01de6e28077193600b401981d701960a7414b8df3052249d404c880f10060dc43208423009225da03bc1d700b600cc03b8e5b049604dc493407783ae38c405180331b8a032c73380770c1608fc14b8df30522084404c803d0dde203c211880301e2392203bcdc50b82075c71880a303da200414e82971be60bbc707403383ae37147188033044e00de14e8df28067075c03b8c9b1c62028c02d8dc5019600cc6a48037018e07ac15381f10b9a39241ec80430496021a153c1d7054e1f846f941eb9b8a00cc6a4803703ae01dc64d8e310146016c729867b0196396ca7785c10bca52bc40588850c0e0ec41d990f51c91031e6e280331a9200dc0eb8077193638c4051867b01960a4401e80c71cb653bc2e085e5295e202c4428607076243b2063c0cb0622092c400854d03d500ce0eb80771936016c6e280cb007e00cc72d87331002092c043854d07b2031a399c0331cb601dc64d81d71c6237147768311054e08446f943119db23bb40eb80cb1c1e0a741258df30a9a2202019c1d700ee326c71880a31ca637142e085e50d464ab46e281ed03e200cc4148ce28147016c6e281a505ea20ec6a4803f02a2028c188829083d738c46e281ef214a07ac7248e5b25a20bd41ec87328fc33714235c8011dda084203bce5303ae0a5c6e281d7053a37cc114802d1c1e01c693a88150f7a18c402b807700e211ac24180c88c83392471885cd03e20bd44b48d488bf74c140ea437186e207bc72d83511c910b1698281d083af0b1464d81d70bf609fc7078d13103620744088dc522f6344c6f9854f24d117ee33d82c51936075c01e8d130196156c2fd8225047e092c72994ef1be606643188ec11c1d17ee1628c9b03ae344c6e280cb2a8a247c2ad83fd1c92089411f8e31007617346f9926924fa203c17382f5034a21446a4839d099223f2162c1d71a263714065802d0bf615344a19545044a0ff432082c5123e396c72485c10bca0edc73a8e808f2f229430442c5844a09046f99269101e200c4288351058a39246a485cd11fa01140f884c923c11906689867b0196394ca0a8117088227dc00389d88bf709fc70780971036207441086410fa20dc472d85fb03de39241a88e53036311040d845fb846638c2162c22504820d447188df31c920bd49ee41d79a26371467182910bf6075c64d80550226024406582931be608a4934881504cf1f4407581ad039636020ebc1d701960f74125808a83af0a446e28e5b03ae08ac16241d78f2e392472d8ce30522075c64d83b7290e1edc77692690589075e14882930f2e39241b68dc51cb61704671803301220a440eb8df300b249a493e880f05ce1e9c0a48e3125a20bd40d28d491da200fc13385548f2f371472d85c119c600cc1488e31046a1e5c64d82c50226371471882350b8200cc1b5927d22de352496883b122d51e5e7188dc50196010c1e9930b1be649f417a92d10e6745ac6a443318662) (q (ReplayFast.packedGroup 6 0x99a10ec13d047202ec1448047043a000c48f87750506026c33082a30ca232647178249138d198647581a70b121bcc0e8421d843a10a44f492270eba434a328c69f193a37d42cd8e4a8c8331c46bf83b71af5182e2798ce0880733742018ce08c1334441db8d0c8c0f1e343d04605822e34222fdc6c10b9e1e3a2f8ce09082234122dbc5ad027204d463882670b6a000c09e8d7d0d42360c14c81a7056d16d64aa8d5b046635ca2cccc2f180208a461a45979c5638b41d98e2e8ad7327472583b71cb9156e6418ded076e37c20bec17d11bd153e003847f21c62a72292c5250a9a2014670813d026a04e41f282c50a9e156c1da8d8e8ab714942a68ce1027a04e46ca454f8a4a15346708135027231ca292c28919c1067e260819e80f701ec1624521851610da283c3a30589099628a82c484c71bc45de89f5090a2efa111c26504c6088a26ccb59000e2b720f2c1e503c62e3c720894c89a32c940038bbe88ff285c0038a9288f32ccc0038bc888cf04d41484449a46608dc4b5441f815249fc7794409a80e3c721f6c4d90e290f8e28c94f0815313040548eda875b21ec394439f8ce60e3e1f282c486e314b429f876c86d341bc16243538b1232b21a8c483066b0fcc198d13905890c462ae8ee886070aa464b42ef9ffe116216bc2b504cd0b161628a90858f1d040cb9081052e146a0c7c52125ee0a420b6d3cd0e8205b40c742c5800e2852158c58918e10aa62c48ca0854f05ac16342679416001c52242578f22566a11ec1110a9908d62988197128108be5858471161d087636384088427072c6ad41ef9da230620f6c1391af907ae5d8847908fe1c9a0ecc849040a001c58d8b2f08ce1c2a0d2ce0900e237b20ccc5a1298106069038ef282f3000c730869f1cd503ee2a2875f04f103e6a41894a81a71c6c0a040218c96000a00bc0cb0e0e008400b842f21f6141c0cc401782f2032c38385070f36005c0d28185034a060400b80d3002e069411c871701f20604225883b0f364b3c07d82048303005c0d2879b02ef194445040f98042032c383883b0612005c0d282c304721c5c3cd875d24fe1084779804d259e03e44508177089e00640dc818081f3032c3838309009a00843ae8421107619640ec80f9019a228a0ecc017034a008421092cf01961c1c32c883b04721c5c3cd875d040a14643948611114506960658021085e43ec3838199a77a0c220c2c1cf039905e690d80168043005c01081790f36066400b4179a9b2005a08fc5190c223c72066c3f3234d032e0bc811f002e032c38b86610c0a26aa065c0170b1e05e408f80170196033407ed2cf01a705140e640cd82f2032c148875d0ec2005c161811f13622674066844b1e8601348d040cd9362032c1488761133a0bc40a8869d0aca0d4c10240cb9362032c3a0873d0eb62452065c0cd002e047c09e850b0d3a41742b289890196183a066c69d0ec2107c214875d0cce047c4d8883b002e04d409c80cd0ae203f45bf88b709fa06144f540cd88521a7441d80cd040a35f2066c42f08521d743b080cd01a60ebc28c83e310de0e9c2da4179823e005ca6c921b0cc204e48e28178823f069408f81d90aca40544d8801703d6146c79f41eba4363154629894f1e3e30640aa87f083b3005c08f89b10e821cf4a6c921b0ebe46944a182e483af50bc28a85f10d35047e08f87611362267417881510aca430c2898172835b13b408b87b2834b163c00b411f9362159408f876f1d3a1cf448a411f802e047c38d860e823f069435e811e834b005c0d2850b01961c5a0d2c017034a1624aad8017034a162440c41a5802e069421481998332556a0d2c01702ee066632881d083170ea410e41858fde053c7124179800204d490d4177839a005a010c6050521005e00b802102e30c2409bc99d13610086383802080470c4c16b83028043136c14880d502e21d6c09b8021002e1e6c38186f902ee0f3c0bc802303a239020bbd5970a4a0a7ca2a417189b604dc14880d7019e0ff470a874f0006372c4b788a91db249cc68c829d135d04de26d813702e20a443b48e9f002e524c61483fd05461d3c70a8e6b02ee000c4b788a91db2206c3c341778e9e373c6ee83ed11523b6440d82a119fd05c626d8137052203541ac8f3e826f005c46082390042005c26d829101aa0d6426d85650f361cc40e88717270211244f6817916a22e547fe8b928243320435680e68043062c00b84db0522035401081cb270226c206ec5892555032e352800280431d0428d40178042136c14880d71076232406e866d096a14d478c817101960e3c00b83ad030a167206ec4db0522008406b87070e0a05da065c0d70d6a05c2011c9b9089200c45c940218042483c14d8022814717041158f1680a748fca938db8806f333c1398de08007000c065833e806706b40e840038006398c02980a30066338c01b8df30006398c08a81131ca6326c090827d048a037472d82a3045e000c73180dd1cb6179c707804100b2166410a8833101e20bc8cf831f25fa0e7c9128d491cca38c417c831c8243000c4298e62814700cc0018e63019615340518c9b048a214a051c03319c6000c731811300a70a946894033819600cc64d80a30a9a048412380528243032c0198c9b0146153401b8df31c6208b402b80031cc60a6470781d91892312c6e2824d005a) (ReplayFast.packedGroup 6 0xac0468c5f0d7209d463d823b05320a5c06d8237055206b2046c02b01f20344004817b05f6023466f8ce90b12330217dc17b005603e4068833f0012000c161c29305320a5c06d8237035a1624674417b81a20cfc08c811302f600ac07c80d1067e0a5c06d81ad0b1234620bdc0d1067e0464004800304e600ac07c8d6f0f121624a26402b81f203442a682250012000c0bd82910d72246c11d82e7006e26840b588af05fe519c0158e0304e63352046c0030a9a0a4411d8037048e0cfc22e81d302320a946708ce529de02320bdc23901f203442a68225067e00240018293052a0a6414b8237035a0bec161811300aa33946679275101e200c1b586470d3e338412383d1199205ec016927d05ea259c65d916b19cd0dae3148225196a10fc25c86230c150b0e07c80090586184a17dc0f90012000c62f827518f60b0e48d816b054f0bfc186423783a6317c64e8c830fa6319a0e9c117023232ca0d6cc9703ae343a07cc0f901a206b4211804900123b0419f86530a16045c47585b081f306b4211842d047203440048957123649fc07c81d3046e27242c38f1d0c42077c394887b0c760dd211bc1d3035a108c2f0891b12ae077c11c800902d61d0c38386fd1e3a1a5c43d88770eb21e3414a945483a7246c76d870d02d503e60d6823900023a7c07c8eda835b5514068c23901a1065600194ef0532142c352860e81a30064068416d853201a20b5c805048e1d0c394414f80023a7c2de8eda81a3064c38b80090006214c03486a10ada01c60a2815e80d3339413a8dc680330aec2db400982d6002400c804d09bd006611c80190bb205b47678009098205ac35e80d100e206b40348ee711fe455c28886b50ec23f040a7826d0a2213040c281951e2611420d6c01903270aec402416d82d6006403880090bb20e440c9801682d700640388009047203442ec86750fee0d2c2108385072205b415d816a82db13b464e8207048e218c38b416b858a20140cc92cf0772090a00cc0090472006433a80d1067e10843a485d9069618d421584c124aa186c38b81ad02d5006682e8239067e01c400480d10bb21c5c00c80db02d624a4767816d0c6e246c11b84ec82db23fc92a871303aa072c9e6816d009a0a9a0b5c421070a074c1624019847201c400480d105861c4c17d93cd009a05ac41d801903963304222954a85f71c4c19f81d509be16bc3a484e12a090b0e48d8177107609b212bc589039908de3d981d70226531c66985890cad01c6004823901a2176414b929308420e141628071067e074c38b407185260aec402820a801308e406885d900120b1476d83990726009c02684210856106c038829705261c5c0e9833f0576082a0e9c48303a6325a105c68504cd074e0eb84831a1d06de15d826680e30b14967801709da0ee449e87f7048606642568d8b034208940338071035337841378cce80e301c46698d3702320cfc1b585cb1c261c6c38f85810001019e6d780711b4d002611c80d10bb2019c21083d10cea256447f8ecf25264fa48d991170d7a21f431b82c309da0024005802700d215140d48cc904160cfc08987b31ab606dc087849103a5082e0a28d5a835319d435e929309da090c35983b10b8208dc0d48cbb0416044409986b50f661d8402a84a905f6233a105d293048613b411b8ecf0c6e19d435981bb053a333c1f5880f2436200c3b094b5095106ee19f94c701b6162490d41a9895a090c2f284ed0cea0ec44fc826f0352384c0dcc761243506a611b85c1296a21544054069981630f41378c3080cf08e406885d9073610ac156872700ce107c034826703520a4c95985991de506a620f8615002e4a3a034c2bb0856176411c82ad0e4e106c27b80d1067e15343a492550c2a3bcc0f1863908bd019e1cd841b085608e406885d900d2019c19f8749035206b60db81ca83530cfc3a482ad0e4e06a439281ad259d06a629b853d002e06a44a0406780d214dc29e85d904720e6c21582ad0e4e03440dc814700ce005c11a90bd039d019e06885d904720e6c21582ad00d206e40a38ea90e2e1c9c1c4841b0b661c943fb92cf0f6612b422086a304860f1c1ea862301a213b429b853d04ce447c0dd81a10d0a1364119829b25e2019c6de8883173906e639382970262005c76487f70f420286150878c80d3176411c839b08560ab4393838901a2081c105806909a61c949fc81b90576028429b853d01a2176419f8749036e0f8c03141b989a608ec15d833f01b60acc0dc81ca83af045c0898cde80d3091c11d81df055a1d844c580690812226a034c65903ae01a428e41d7804a02840ca82bb067e036c0e8851504ae075a034c2a500d11c9e29d85350a86270230ac41f05863bca22fc4fd098a18541f4439b847203442ec89290cea3b3c94991170c6e4b3c89c8717217a118a156d4a3000103462ec842f01a20e6c39382ad0d961b143d542ad8a2219d44ac890111fe1af443e82ad037a25842db856f08bd1c9e1cd84c101a210bc02485d90a020e9411c867511fe1af443e895c87cf0f9c16244638d06118a378c5812b3619d2377c13b14591b0e43e86c28d8f000474f85152b360ffa33ec67d0a521e82361c5650edd18964ac86248d83224410546bd8abe1d8c00046b5a94a0002356c5cf0d861284767469b8aca14a43b7466182225512141c2af049a))))) (q (q (q (ReplayFast.packedGroup 6 0x14642bc95170c7902fe1fe8113067e024402a80290cf606c422094190f9e1f344088ed30f86030c0038991131a1ea405f85e9042d02fe6f68d35076a056c1be40938056176c32281e70012093c142929304ee209445d8295057632141338717006e266c87c403788ba128429182c48057009c0028009000600ac01b839f0472024c07b80f9017e03ca07cc005004e002401b800300560e7c11c809301ee337405f80d281ef03dc66e8ded1c8e034c088916e81ef03cc088814501ee35fc9f58d6481ef33842cd8cce81e7153414c829701da33946598ce1199e1a7c02a836a81db0a5c19f80730226166c6804093801200dc1cf802b0006009c0028093058a12ac19f8297058601cc08980bd1a1a25e46804093806e00ac00280090126337406880d3867e044c14b8d0c81a300241cf80bf828a1902049c027001200dc2ad802b000a0edc6708073036e08b47174073867e044c14b8d10806f00ac0018027048e153414c80370da21b3c6748df91cd639643e984b2806f17541238207001615340158003001200dc2c580730cbe0ffa039c79b07fd00de0158247052e0a542ea82070096002c14c890f004e077c0028009000219f43c6871b0d2e26240a0852d04d222ac13387170c2217b401b869b288612c201bc003086e03dc3ab8457045a1a0c6f7402b8006009c0028009006e015c015802f00e6091c2a6811101261e241b183b529ed024e123808d0a9901ce00480030056009c01b80050b3601ca015ccdd04e63822013c23b05261534013802b011b05140d340739c1a09cc670402b804e000c11d829300120e7c2ea890f040e08e40258fe70d8e1f5c0694027852608ec00280090bb626fc45f8207053e0a74013807305fe00ac65d8d431a9a33cc6a5808d0b92024c6a28381076a47740d840938a9a0514692402b847622fc03982ff0bb6081c006800b137e153405d800900561034049814501a206d432a409380e600ac14e8cb3053e339411d88bf05fe26fc004840d0bb608e41cf8cdf1fce11041f88ea1157501ce2ed829b04720024039839f1fce3cdc875407385260a6c19b823b0bb6081c006800b24fe0a7411c854d0176051403986751d9e1af405f8ee680e715340a282670e2e128404982c480570a4c14e808d0476176c1038027001a002c45f8239137e153408880bb000a002417f802b028a1c5c1338d8500e61f1406883fd036a12940618937035d034693f829d047219d476786bd1dce0b5405fd2e7033901ce14e823900e60ec4049c6011b1635fa015c23b117e0bfc149829d011a176c1038027053e08e44df854d02220014004839f1fce1f9c1d8802b1cd2345c72b805500671e540d8402b80e61f3c019802b1c8900ce019802b1c9501ce76987bb12c601cc686408d8122024c682403383623434015c4cd0ca900160048c5f00561ae42768c8b03be176c049803302220234641823b137e22fc63482e7053e3274318823905360a746498c67017e0bfc64f80d10f9e207448b831f18e205141cf8c971fce11044568ea1173a0012068cc69001232547698ef5080e034205fcc8b191a052c857825b103e1eb4167408d806600ac64581db0d7213b42ed8009192a0db462f80ed191a03cc64f85c90db202346348903137e05841128c8f073e326409985e718ce281c407882b10d209446f4408d993e1b640048c950b92176c1b6803502960bcc04684cd07fa02fc0b389290fd23274318889c81e703b4646803318be00ac645809303b613b40048c9506da00d44578c69191e052c17580f300b2319c0988c7081e71ebc40a8831291e085a076c033005613b400480ed05fe243c15440ed805613b435c89a718d2083401985db1916002464a8c5f1806300404683fd080e24a464b86cb028a04cc33a8ecf0d7a3b9c15d82b3040e0cb400592e71a7502360048c95193e133408880930bb600d477a884f10b21f2c3e480c318e20514098839f192e319c3628247121e01640768717040e11a422082c5193a0e3449687f7035e1e6c74f403398be00ac645809309da1ae40048c95067e153405e8225048e08ec64c8c830bce023463382a50542327431887b1101e20bc428825b063e00cc857408d805613b42a68247193208ec64185e7001232542df8c8f044a317c19f80bd1916024c0ed86b906da00d45038059101e204c41588510f4e20d41c1808d193a0a8c0798c8d215e37a40a58c9f115e31a2079c9a718d2057418e408d90a220bc0ed8009192a0db4318891710d20c7c1668c8d0067269c37f8c691dea327a015c009192a317c01a8c03180203e414b863918ce00ac4978299052632746418033067e153408a8225048e325c63d8c8f0b9a49f417b82f505d2327c63485a9191900ce14b8c670526320c02c8299193a17a462f8091022202346308c96805700241cf817b057608940048c95193216fc07c8c5f052e319c0488035067e02f406d8293190600ac407885106fe0ec46508009073e1b2c64c82250526320c01588150fa20a5c63380590b1212e421f803301e503e662f800900060a4c64180f9193208dc1128299052e1944633805909e50aa6046839e846f002462f800301f20e7c0bdc08d0a9903e613a8c7b0526320c123854d05320a5c64e8c670fa6034664b808d828a31c2015c2972112319a004c0090006034419f854d01f2) (ReplayFast.packedGroup 6 0xa5c14e82a5054212b410c806902660cfc2a680bd044a01cc13781a91c1249d42e6880f100621440d0896703e223f425482e705d2132491781b9108d01ce11280bd017202bc6d289651b7e36bc6d3836d0c62015c2f49275101e204c40a87e3105e21443d388350f7a068412d8149063e0c846d88073010221a436b80f105c902062e4837b1b923b4418082e702d227e2039c37f2ad2172469783011b9101a60138297054a12b414e8063000a00244b292cf023201a46df8da7076a1a1402b80c280d309bc0d48e09080e0e2a031c06919660a740348cb3001233740138cc9000a333c114806319c20edc1528ce500e649d2031c005004e3324667822900ae00040348cb3052e334c0048cdd0b9a3024605802b12ca173c1528ce50bd218c410a880f102a200c41787bd03e20a84040833f19ae259c17a82e919ce32ec66a8301063e47c421e913d04b6023c049922d037219d413c8697032e122c031409384520e2c232847d01910206088813300ea0ed466f4069801233740138cc90b9a0004015800512ca0394034811103ae15341128081058a0edc67085cf1b16333c66b809324fa339414c80a3925a005c3fb40938b9e302460582f705ea0ba441d8ce71976335418086e1069a024c15986330bd616e2049c5a92525020603481110a9a0ec43118069022215341128005001233740138cc90b9a3384040884f10ae3bb445283eb199e0a7c6948ce4810300040028009004e25940158cdd199201a4088854d19c2020467385d703ae039474083fd06523b3c35986370375020611285cd010207c440488571d020ff433a874f100d020617b8cd680e7205c44280a280d30cfc002802719920aec133823319ad00060028009004e2594001829100e600042b683b501020a5c0e980688103000c148808102320d8c7698875076a1014243816c8003009c002800100e20a4419f811301030a5c309400181020024013800300e600ac0028965012600041d880bf022204cc034c61300aa3324148800305260a6466780690452030e4069274817f332414880030a9a08941208299052e333c034861300ae0dac3c29274800300ac04980010102009c1488009017e0cfc3648997052a0a6414b82ef0a62036c28181c703a1024e0018009004e01cc2e2800512ca024c099861319920a4400182930532333c034822924fa0b9c0914093804e0a44061800281030024013800300e60a440028865076e0b1404080930956030e161833e812700240138865000a000c03983b7052200ac04940bf828a3302040c02710ca0014004800300e60edc1628291005602042558093852603da040c29301d900ae01380290ef200aa039ccdd04ea36fa015c02700520024135839e805300240144027801200ac01380298d961b141cf4027804e0024014808100e60e7c3b5824704cd02060148005004e333c0048cdd0a9a08941238ce107d60edc2f385bf2a9d01ce22e81e700561914014827b104a22ec0028027199e015c0048cdd005e04440998cb300e6338420183b7046201d43db8eed24d21aaa039c1330bb6191412381412526099c01b8716805300ac0138005012601cc123854d017e00a409986ad0c720502014c005004e00ac0498073017e091c2a680290a321c6c37880008053002400280270056024c03980bf0762243c1738247137e153401483fd0cea1d3c07c8081080e04c46bd40298056176c0028027012601cc1238207001202fc487838d07620b9c4df854d005219d4558874f010204c449b40819a1a33cc37b8d168053002400280270056024c03980bf048e1534487802901ea0d6c34b4029800a009c015809300e6091c2a68009017e26fc487861104ce030c173802903be1d3c84d90bd10de045404086d71af624dc37a40bf848e15342ed8f05033218940949419017e42f41338717040a03ca05fc133028a33d2039c009073e02fc2ad807302661822039c009067e01bc05780b9017a034472380731a2238bc70682a5054215ac3189275101e20bc12d831f22e2269c37f8d470776397a068c009067e1904057806f07620e7c1db85e707d6034c6868e2b101e204c40b8e09054a0a844178835110e15ac71d863104b6528418f83210b12387425c89a70dfe10fc6a18e4d0d0e0be41a3831a817f02fc2a68225067e02f40688ded1a0237c42df82a51d0237d442b85e50f2d03462a68225067e02bc02b80d100e6344470682a5054239743189275101e205441787bd04b655a48b889a71a8d034602b854d044a0cfc05e80af07d625e4407881501a6343441787bd1c120a9415095691c9638ec6a18631134e096c1908e1c817f04440998d0d1a224fac6804093800a009c0048113067e024c1cf8145017e3594089916f1afd02fe068833e81270014089833f012603940158027048e050405f82668283176c123890f24fe02ec0a08f05033218941598129094a1c1c000857d061621aa0a0c90f24fe02ec25583db07961ab425080010c6619d43b082b326520dba05fc02b24fe0014089833f0126039401380bb028e02fc4b8892f0cea0acc35e90bd0f463b9a08acdf7045a38d207cce451a8a1bdc72b40bf80560014089833f004e030c05f80f39bde08b471640bf848e26fc00480bf1bea08b471940c3a4fe00ac2ed8247040e02ec0ef80090fee1bac2f586bd0896)) (q (ReplayFast.packedGroup 6 0x255c1cf813d0a9a08ec00180290532069c1128249003200aa016c13d0c42109caa24019801200040028957073e04f42a68225053208ec00181a70052092401381df0eb2006400280010012255c1cf813d0a9a08ec15286bf0532000c4e180970c5a009c30e81a700aa0a8c112804703be0c7c19b80d904b60bf434b881d03d216243dd868f2ad100660048001000a255c1cf813d0a9a08ec00180270c3a0a6415289c3034e015415193ad001200040028957073e04f42a6823b000600a41128019109e216477687bf07d6156c6f1956905fa34d2014c02d1c5d006612482e7000600646f68f3107d5009e0008299000a00244ab839f027a153411d82a50006270c15188d70b46177c0fd82030056009c014402d9c56166c6f2402b9c12166c6f04027812e009a014c005000200244ab839f027a15340fd82030bbe08ec40783eb0ab648f41624027800618b4101882f10a2096c18f83210032251470e40198b36103c6f189dd07790016002829f0002001414c82830d7600640d381390002001414c86bb0032194c19f854d054a16c408b850b034e551400b80270b125362013c6970d32118200cc5cf0145001600c8293000900661418001000a027400480190a9a08941208027192a31ec64e8c8f190600ec2e6829718ce49f417a896918d1009e00c854d048208940028001001208e414b8027037a00a46e38e4b1a2a376c6fa802d00aa360c107802f256100a62a6822504820a5c01381bd0006027431480291b7e30c46178cfb1b6a369c1b685c500aa17a493a8d5b102613ac4b488350dae34bc18e809d12d20b9c36e802b079d00a62a6822504820a5c01381bd000600a46b29275101e200c9f0809d12d24e02014c54d044a090414b8027037a000c2e3802d013a25a4014802f09c649f42a68241186e0a542a682412a8a0b74213830d1286027486880ef016a0672017c09d12d20b9c4ce83cf0dc200bc17a8c1b182e00aa017c6e1187e3104015c943018e0ccc1724029805a34346808d0919e6173493a82f52561009e19f809d12d2009c00186390b9e3b3c1fe802b022e33ec0148d14805752e47228dc11bde39546878d450b9a1e0493e40278c8a009c0158dc11b9a39541e682f51a8900ae08b8cfb1a2a0d74014cd0d07163402013c6051c5900160008009000a00ac0148c9d1c96009c01781391b0500be2e6802d0a9a5514112824107fa10a46fa8e5500ae0ed408d4027801200ac0138000805300ac0028001001200bc0138009192a00ec2e68c03180200a400080330a9a551411282410862005c6478c83127e18d44a78c6905ea11ac0f84033800204e4638402f800a0004004802f073e00cc00c802d0a9a0894120954507fa024c01b82f51c8a37bc2e6805724be3c8ca564037805a024c17a81a5005a17341da8556806700ac004802f073e173c0028029000200cc00c854d048200dc02283b5058a55141fe8431002e0e2c156928f186a34d4393894e808b343c6a2809912d100de19f8117188e31146a289692a8a026c21880171269006600c8000806739146a18033027235ea019c045067e045c4758d0c805f00ac0de80008057001400080030ca619fc138802d1c2a00ac09e86d3005e00cc706869f0e2d00ce0d385b1027a1534112800304e2171c33f82410d6e12fc159927d05ea0ba417b883b1a6e380c709804502a20c0406e830b0a4d00be2a68225005a000c13885c701320a7425f805724be203c40186b703e20bd44b48d368057000c13880090ca6382470584050be20a741c584be800b00040048c7b1b7e371c6d7836d005e18c40ed80050006171401580330a16248411282410d6e12fc02b85e924be203c409882f10d220d436b80370b620acc04b891706861e9c18f81910e720b340a483231b6220e4172884305ce0d9418c4037801236fc002802b000231ec019850b1242090425f822500ae497c40788150f7a214409e8099006e0ec46e588d5000204f40048dbf12d234bc2c489ad07fa3bd438d8dc8806f55a44b48d2e8067000c1b18411109e33ec7768127053a153425f822524e900ae0048dbf000a000c2e28c7b00020e7c307845d076e1a7c1768da711ce04f44994005801236fc63d80050001009e0de839e800b00140de8dc0800b00bc6d783b5000a33ec093829d0a9a0894033400580aa025c08b81b1067e1f3c09c87bb00ea08942da4001801200140138965005600040318069010236fc67d803700e60e7c96785cf014612b41da809100aa044c01940738102009c01b8063000a01a467d811300e60cfa01bc02b00c600140348027010233ec089833f0002023c38b8645049e09dc41288bb0c720aec1498267055e00dc497408f800218e4031800500d2009c0408cfb02260cfc04880091b7e00ac4b2839f1b8224fc1da84070d7a0b1414c86b51b8e1d840d88dc90f9e17248ae4081811e020413340939c5a38ac719838b1bc9020615d808f0002020431c806900c600ac0028009004e259419f854d01a604640898293053217340d68d011822304c6848d15049a08442e7893f125e203c35e84171006259c0f88d1705d203ec3448d06811f020401382930d090206031826f000a02041198e048103018c0028069004e1ecc089833f04de002470485cd12ca09649678073828a554a034c06300020014004802712ca) (q (ReplayFast.packedGroup 6 0x5da02cc03900b223fcaa283a30ae200cc05d80810bb612443598ecf1dce5264086810b0d8207443b089ee80b300e4aa2854d00ae00dc1484057807215c4013803303c60a6414a829709ca015c29c853f00ce1b344ae80590ede01a42b68097092a3a8c3f64097804e00cc4ae876f00d215b4331815e80d30bfc484405980ae14fc01c8539052a1b341fc83fb00ce150414b8299052636ac19492930b76176402c806908b101c6300826680d300cc2b8895d0002050c2a68069044a00040f184e5012e241c10989851fae359467a8d83197a49f2034c79b05b5016601c92930bb216ec02b80670bf60ca46d580330ae214fc29c895d052a1b34053829705320a4c01383ab089a0e8c19282c50e2e054465c8e510c0213d202bc297052a0a4c14c81e3007215c4019845b09f213f41d5805706524a4c2e780590eba1c8a02cc0bf0a89015e01c8099093e0a5c14c805700e200e42c7930880af01cc04c40398ae200cc05183f3285e00e4245848f00ae0a641498295052e517c22d84fd0752016476084e500d2031c0618996818f028c333887d112a02fe441895280d3028c3f6866710fa01a444a4059891e153424583f30ae200cc00585291e861e3402c80690eda262412688670e5501a6051886f0d1208d437281d10ec2361a02cc00b0a52153405183fd006601a41238065009e21bc34482350dca07443b081c480af00e4039801680730fcc0198099002e00e415d8805082500e61f98099008a005a013c039058a009c19f848300ae0164057c4a30e2d026614c829708ad016601c82c5004e0cfc241848104721c2a013c02700af08e401c845d0e2e42f402b404b91da243c2ea82070e0e012c0b1405580660162013c239004e02640578299017e015443289e30e2d02fe22e80270d1602bc34d8039006602f42ef84370cd202b430e889305fe26ea057c09908ba009c01c82c5002e02bc12280bf0272170c01c80c3817a05aa05fc017058a00cc3398735017a1dba057c017100a1cb41cf409988ba009c3458099002e091c4ab8680813300cc34d80598a521c6c3b640278cce028c11c803908ba00cc02c872710fa009c09c81270b2203340ec402780b2009c22e8a610066199c11c87270a7e00e40ec80af0efa053a013c0590066199c11c8727004d016602c8761013215040138055047200e422e90f9017a02bc0ec40bd9db61c4c48d40af802e0a6485d4027804e471202cc0590133000411c803908ba04d409f80991eda076204cc5710302112a02cc541047200e422e8059002e0a6485d90bd03b1016602c85410cce08e401c845d0066026409c91a3107e262c46287fb06823f540ec40998a8211740c990f880b3150429b853d0066117474280a521f2064c00b403981320aec02c8039015e0e941d78611100a005c05ac299256d00e602c945301320ec401984c50dae1cf43fc86f90ede000403e813f130a1df4019876f002e1a240e08d25184a361401c8ef31af502be22e80590132028c019886f00aa1fd2051c1df03c6005a04cc05908ba08e4a1790bd089e1c5a04bc07f0202072a049c3a31d4220b4496408f852e0a647504081874615c42a68075048a091c36d84fb1ed1016622e90bd00b208e419f826308f6001c3a989d709a10016238847d000a001c5dd405980b200cc0138ec880b300cc013805880cf26f41b8405984721c5c231845d00b24324750854105320a8c0e18067026a06143be954680cf43242a0853f0a720e8c2b88147123a43aa02cc2390e2e040c23140338a5a15942af803300b208e438b846325d6015a02cc5630aca016488b803308ba157c19f8067058a01d62a68245048e0f92033c48108ee1d4a02cc0330abe1594298852d00ce01643b180750272486c14b82390e2e118c864805680eb55140e8921b052e0a543794067806611742af85650a5a01643b1806704721c5c2318057227243244948971025a48d41f24067867e551490d82970f390166019855f0aca14b402c95450e55016622e82390e2e118c02b91392192049c4294057858a07ac23a87528067157c2b2852d006602ac02b806700ea04bc14880710da6016203ac05700e70004034c14301d5019e02b80330156157c2b2852d0ec600043be921b0d96050c02c405780ae00cc05587890ada000447a843280c704e441e40578ec6396202ac135000100ce2b280332a8a157c296854d00aa1d8c3b28cef0d9612dc02b86fb243501562b280332a8a157c2968055025e22e42b6829100b312dc02bc29705324c2202ac033008b153401bc245000100ce0198139027a35f2019ccc1028a337a017ce9f058900b6160833e80334bfc00c87d680570aec19f402989220b12013c13f000100660d1826911d100268cc8c78800b11f42388b1e800308e438b802700320014000800912ae0e7c09e854d0476089410e8178804f0004004800512ae0e7c09e89b480330024000800512ae0e7c35f80190bb610a44964019800200240028957073e04f415182a50532153411d82250006270c00c8c951916320c64c836d0b8a076c316809700b2179c844880f105e2144434825b0dae0c7c85786ff13ba327c6348ef50c9a13ca00cc005000200244ab839f027a153411d82a324fe00b400c86e30619006600080050012255c1cf813d0a9a08ec013861d05460a9c0048001000a) (ReplayFast.packedGroup 6 0x70e037848306a6325a077cf2f0a0a021c07741c180020ad20dfc67b066906f6000819e81ff03fc97341bb8cca1c5a0dcc199217d06de2a583ee836b177408a40c3818614120d9c0bf020106c600e819e835f141c22c41a9821a42020d3c50708a904460889542810f044404341a58222169208bc111022d020e08880828347044425b410f8222043a0d0c1111b1903c6078833e80fb01f419f407980f20cfa06ac0d5067d067e15b833e833b129419f4145828a0cfa09cc139067d04f609e833e827f04fc19f4199895e0cfa0a1c143067d04d609a833e81ff03fc19f419383920cfa096c12d067d0646195822281d3140407441878ade067a0c0c06b089105fe139950082f7128c4db417785ce268a0b7c52f0e4d05b608c86c282d715943b84169803a0ffa0b3c6df0e9900c608c8918803f00c400f4163803a12d20b0c01d116101d600e807482bb0074392415b803a13520abc01d12e5053e42d826c829700744894149803a1fda0a3c1192295050600e893e826f00741a54077848a01da099c01d106d04c600e8910825f046480a4129803a19d2093c01d0cd9048e00e85b2823f00744ba411d803a106208dc01d0d61046600e84da810f0ec40434117876212e208ac3b10731042e1d8839482070fa4162410187c20b1207ec489058903e61e882c481ef0f4c16240f5870a0b12079c389058903c625082c480fb01f416240ef87920b12076c3c7058903ae1e282c481c3187c162407f80fe0b1206ec3870589036630882c481a70f7c16240d18c320b12066c3cb058903261ec82c4818f0f74162407980f20b12061c3a7058902fe1d282c4817b146416240bb8b2a28b2059c7d514fd02c654a8007143102ae0f98a9e814f248c00389048147263c0038950813b00742bf40998146137204bc01d0161024e0c184a6811f0ea4a21401f811e15dc0498001069a001c04b8239069a2e3c00c85130982073c2fa8c250f423cbc3a38883003e0c940bf8156812f144c7a38043007e14c42b087e70fd61c2433880030472061a049c34d171e023c2bb88e504ba25ec8f882df0a2647cc30b80931e8e08e434b4093869a25ec04980130d21024e472825d069a25ec16f851323e247cc3848b8f0c2e073c17088730442024c2818d870e3617dc3d04093869a2e3c2a187b4811f00741a688e50e8243ec26f804d02dd023627e935881170c0c06d40818c460b1203ac83b0931019e00e877e80c71274162404b803a21f433b876e804f445c382804b004e013c8778eea804f445c02785e1246e4fb40258edd03be007417e80270ede184430140279dba012c2f081df004d012e88b804b1db9016612e9596808b010c022805900c63bc42ee8173026d018e031801d056d018e0318059210a332c26f4063803a0ad202cc063008a010c00e8059072e43143878741056a010c1cb85a108de022c15e846680b3010c6dc83d700b23bc4388872880c7555c6cf80599b72012e288908c808b3b7488b85111b7209143a2872880731d7439a403387660edc64b40278c2221f200ec239004e01140258059003a005c24f850a803b01640138073188e000409a804b007201cc02c801d0066551431088271db602f4847405980960114033403980960114013805900ce255c00b849e803b012c02280630a9a007412380172a8a0a4200ec0630096011401c801d00ea020425b944d0b12551a040c063008a012c03a801d093a0754aa34075803a018c2a6804b008a127c48f83fd002e1274122823b03aa0b44349401d80c615340258045004e1e24285807504aa0074aa280b3017609142f0927f083a026c08f889480c7012c02280270102018c3c440818096011404640598f12255c285404b808a012c02b80168097012c02bc77d0001012e0228039004e012c02b8059037a07b202cc0270072011402580fd00af551425b92ce80971e6c0228027243606f472c404580ae012c2a68045052e0a5414982990072009c2c7805909724c440f1863910f23caa02cc03300b215d447986f313a601a627f811c80af012c02b405580aa36a41168db680ab08cc1148de680970004013804b027e35f2025c14300010116025804500960a6438b82bb00aa53bc01985d5040e002c29489870ed90156039804b8526009c023856d00960aec0a1820a8097009c023856d03661caa023c09d11b6000201cc09701020aec133804b001600e40138135027a011c0348293011e015407340698096011c040813d0576099c38b8039004e142c4ac80931f8e0b143008068812f020415d8039012e019c4ac80931f8e020438b82bb04ce025c033803901260b14300804b0132090a049c103092a024a04bc04b012e02660208000812f00e4025800b01020aec081829926be015438b8267058a180414980271ca2050c04b40558a5200cc0cc892f00aa1dba04bc14524650206025854d004e00e42c7808100fe0002040d5450a9a12ec0408037259d020614c8295052e47b402cc1d11af9015e2a6824b0001012e01c805700b2012caa2802701024b3c2c784ba8103016401c8057008a012e16280270e2e0aec1338601009625647e38069037e090a034c1bd1ca1012e0138067015604f4285804b0a49019e013878900e60a4202cc0570072009c02c8103092a490404980e10f11016602b8039004e551402c92cf0922)))) (q (q (ReplayFast.packedGroup 6 0x74382828f2b41010600e802c803302f408c883b0032058c093806d0e7e23742b28119002e007e032801d04123bac14484428033006400b85650232007441d801f10f21b54070401f8e36005c05f801f009e01041f3401f802e00740704019802e159408c883b025e1da41b8873f00ca1e2c98f4009813200640988ed102a604bc39f8009023220ec00f88b500a302fcad2401f801202f200cc009017a02643ad800901e2006400e80510196017400f80cd11f209747dc405d803a026402880cb00ba054c12e8ed080bb04642b2805d08760fd429985390132002441d8505017e21e2061c83b1131017600c805101960264004801d01e61774075805d03223ee202ec01d0dc2032c426883b08a2097400385650232208c2a489b880a3044402880c30132177c00480f10dc220ec299841507ea16e405f871b0a0a0f9c020805d048a020a088c0990aca046400e806501c30ad498f40c38aca046429c80a90875014604c875b001203c400c801d019e035c00f80cd11f2131c2aa8fb8803f035c067883b0a7a14dc0aa80c31191002604c8565023220ec004854102aa3b440cd8333065a032c032931f1106086c3ff40098012026400c8119003a20ec00f853b0e821cfc39d81671da2054c070816b01aa08e408b805110f1038600f874101323b4400685dd0e0a045200fc09901c21c1404c85dd003a0454006804f003e3b42070c0990032159408c801d0e06038429c8fb90876035406b8191069e447461140e19efa00647a180e080b317cc155805881c3045c0d840cd8aea4474612400981320064004409b822e067a004c119003a1c7c38e87050e0604c47688015001a04540b580d50222102c0044099800e159408c801d1076058c099848d05ca00344dc8099017a026c1f1814b0512245204cc83b02c604cc17281530232049c29a8fb9003a026428280cd01d602fc0a5816d0512178a04cc565023212347e0883b02c604cc1728153001a3ee446687690032007404d8099022a052c06a86d3022d026e00389b9001a0054099809b0baa0b8a04dc01d013607e42f0826702960354043806f193202e630085ac8137001c4dc801d00d601c611c82b500e21c5a00cc119003202163cd876880d73b2c72f40199076053c00c401f84ba032a00cc0630032177408a800d0f3604c47684019823200643cd816b00ea4d7200cc01d019604643cd827f02d5001e00384c3003d001e00f80e1000e007405c80010f8e01ac00c809b09461c5c32584830006021480786e70efa156204dc09b000d00660038019013708e404d401981c2006409d801e82d308e4a05871682b30a4485e92ee8277157409cd02d03a101de13f8289002d001e0038019145a007c0868077003e132c223407791ca01da086ca5d0f8d03fe1aa80b281f704fc00040e1837a04fc00f80e1033a066404d819e81c3038400f819f0372026a070c311003d026e00f8169038d021600080b9010a4da201ec25d0165006600f8019013600f438b91230f3e06840709098807b007c265809b003229743e38f7b016606340038ba103064bcc80083590fe623c4020803d059221ec13082910cba153a04dc0ff003d00662d68001056a007c07f8267003e00040c192f30a2e15bc1ac87f325ee0c4c478830f03fa0a7414f862725ce01a484085050a82150c00c84830135006600f800701a2141c06685b90032190c238828d0359029e08681c8813f141c0d4409b80de0c0a04bc58d1afa120c132409580de31c2036c52d2205007e00f8553000e2a643778e890312222c7a9806d003a02540559169016623948238a6c812b4174036c00700da2a7c11c8717003e2a6428486ef0f8e4b5c5368e89111a21744458f671ea6222409d81cf0312159c49280a70aa612f404b80b3281a4cd43dc8373232e1ff431586e7099a1bb43748159012a0ad46bd830704ce0c2416c83450e8607fc46380d90e51025e003806d153e08e438b801f15321bbc3e38e89111e22f489e93410cf602c423691410d1a067a036c2390e2e001c00f8a990a121bbc3e392d714da3a244458f670aa645a427881d8803f001c54c86ef02762a5c00f80b320b62a7c2fa8793000e2a5c54c86ef012e1f1c289871700da06ac5494097800e2a643778a97003e02cc82d8493153d01b600f80b30742143407a93131fde4ea200cc577099601b404d898f012e0064059409789962f24397809716b203fc11c8717131e063487190011776024c1ac818311e207f406b830f031d025e2658bc9131e025c04dca5d178d025e00c8077859602ca023c001012e04e4330804700ee102c28b87dd29b1025e09c80970996102a04bc1390816000409c866109461c5c2c385890aba15bc2bb8047047a007403b88db0496006c04f809b01f6355403681951372047404b943d133903ee3308203003a1f1c38b864b092e1ca407d800284071c5c27e84cf092e10bc09b8101090627ca0fdc4831cb107ce210817483e313ec281810083db17ac42541eb8392141c8b341e986221e820f3cf2f010e067a029c33900a5076e89e80b281133cbc04441d991ca02ca0ebc34d0165075672083370165074e06c81b2808b0404022810283a30994031858c8187226406141cb81c21dea0e4c3f3034d06a60d4810d262d064e15a81a081ff064c07f41c78252000a0e2c05f010d) (ReplayFast.packedGroup 6 0xa7400582390e2e067c0248483035e121423882930536010c15a806b08e6087c38b848303c215bc02f80ed018a009444c84c71e65031638b800501260fdc0678eb480bf120c132821f00be078400581030a0621c4049c48302760012035c29d001608e438b819f0092120c0d780dd0009012602182390e2e0ad40cf800b00920a3403581c5019253ba035c00b056a325c01382671b8208cc71640498016012402182b500be067a024c29d035a067a021c2390e2e0ad40cf800b0092010c035829d0126035464b80c504ce01bc0d784cb0185035624180f3035e0012049c00b033e01ac0248043053a08e438b8093035901ae02182390e2e0ad40cf800b004e01ac13380950127120c23e848501e61d4a035c00b217a010c11c8717056a067c005826700d62df4079406b804e002c0cf82b500d6099c02180490126025602a8c96812708e438b8483000a03b40d78453052e4bbc148406b84721c5c15a819f0016009c0358266811717642ee88d880d7010c073848308fa121407980050a0e040c1328752809f1c6c0b8400b85ae009c00580f901ee189a026c0b305360cf2018cf6d058e40b200acd7f0062000a006d23303022dea005c00b028a002c027840a8017002c013800d00d603d4148813d084649aa006c25d009a08e438b800d01ea131c00a804f004e0a4c14b8299033e0ad40d2811704ce021c20a91190ae2023c32d85030af50136026806b8086067c15a809504cd01360268027012626c408a806b0116035208ac1ef1a7d002e005819e80d7024c4d8806b0ba6428c38d942d0229024e049830880d70b9c0358ed1079d002e098800b01ea013c0138147034901360978027009a03d409981478846097c1484133809e04c40d2819e8263009c060412f809a03d40278027033e04bc21184150522078c15a8293052e0a6411c82670e2e045c3008571057e517c047808d029a021c2bd9232825f08e40d240f58bb207ca054c6010385013e02785ac81271c340da408b8c020b5a027c19f004e117402782b50d3a099c300806f0116024c64c85d3109617bc342409384ce18046dc8d7e81170c0c6dc81dc809f1174013842108460a4415a826700de0a5c0d0808a80631a7c6c14027851e00c401387c70bc2013c0ba911708fe072c38b86490516000a044c64f016500c60cf80f500620da4816804f03be024a018c0f509461c5c2f0804f006207d493f80a9022a3d140448267033e2df403782b081eb067c205827d03ea0a2493f80f5009e17841f180a902233cbc04140f584ce013c2f080f503aa0bfc17e942d022a1d2407c8b7881eb0a8406d40f1877e139c1e140eb9cb20386242847108e50356369871680bf017c0414007800e0792066c007045d032e003817e8187001c14340bf800e0c5205ac0070c19026e00387508133001c5854085800e2caa03bc007143901b60038b3880cf001c5094065800e2b6a02ec5d9026d016614b82a5056a014625682430d464b3a018c2650a1e045200dc01b001208e438b80390569006e00382390e2e00c421b8eeb052226e4133801b00a201640358601017e02d202cc01b04ce002411c8031009610dc77582910b56167c86c871509ae15841c880f5087214cc14981e7055d014601884370b56167c00483ed006210dc026859f07c61ca400dc031086e167c41d80d900a2006c02683e3022a52242b084390a6622648264051800e17b44dc8031086e3bac2d5859f0012014421c853307ee267438a839101861672028c5ab0b3e00242b087151339012e38b8009007100c611c8717001200c401cc0210f8d00c600380d501ae00c44dc859f041200e438d89e68073035411c82670012167c38b85ab007202f40e980f51d5d00e630084831ca100c611c82670012167c38b85ab007200c438a8723008202f2018c04101ea00c2020c601090639e201cc1fb01b100c605f802d817a040200dc43700360fdc67588d0803f44746be40098472002200bc01d00ed002600490bd0e2e007400b802d000e102c6be8485143900662058d7c802f001c4dc8009217a019c2b281191076099c00b8019008200c40ab803920f635d49e78eeb009a262401280cb02a2007c0014041800e005c4dc80090aca04640208127091a209c77582f08083001c00b801d01ae522400c82671372019c2b281190e0a1d6c38d935d073a15a400180cb200e007a00cc11900821da200bc0090232007441d84df002e04bc3b4873f0e6a209c3818879019e035c1f180c3022a014200bc0071372002485e80670e2e159408c801d1076005c00c8157028e00e477583f500da2624065887900b253ba00cc009023200649ae8eeb104e049a00cc01d04fe032a00bc01d002e0a241e740178012055c77583ce8013007400b827d00120064020c70502e5007e00f82991c45007e00387170c1a1a7c18b8e2e8013002400388b28033001c00b800913720bc400e827c802f159400e883b002e006402e8163024e1cfc00f81f90082019411c883b0096045c44b818a80cb0464042401f8aca046400b805d00da007a02ec019002e159408c801d00ba4d74775843b02b61b4c1f9879b0135017603280170bbe017400c801d03ee045402080090aca046404c879b0f32045c1f9843b019e20ec44c92b8813320ec097873f0f15019602085170e3a094a02ec513002e)) (q (ReplayFast.packedGroup 6 0x1a741bc40438d3a010a024c69d009100c601880b281cf1a7408b40e58d3a068a071c69d03d1017634e805c81bf1a740b740cd8d3a033206ec51b0165036e34e816081ab1a740ae40cf8d3a03a2065c8e10165031e15c8716818b1aa405940c18d3a04a205fc69d029102de34e81228027004c05940b5820a02ca050c69d0169027634e811e81371a740a04099863e24e204ac3570165024619280b2811f22ac059408d913e02ca045c69d25dd01f634e863c80d7220c0594061a3e202ca02dc8730165015e3a580b280a309a4059404b832e02ca01ac33d0165005619d80b280131a743d040078472002401c80070e2e00543358025052e0a4415a85d50402099c037860100b6326200ac009054a00e4005801500c6018400480070cd61c64050401580720ad401c87170012001c3358267124e17542ef8e610c0202f439140098072002c003866b004a00d41488009002a1c5c02580630b120ad4133806f053201442e8817880a3178c1978ca08097012c0044015806a0302004c239002a1c5c01c80070cd600d4148800b0e3201442f18009052a0a6430386a680131c4400440518ba2049c03540158072001c33580350016169c012855d228a00542e8805701b5005601c80070cd61c5c01a82910532005201ac035000e177c43f8039000e07e413385d50e2e012c03185890115012e01c800b000e19ac28f80252102447201ac0070072002c335827d07fa35ec66080031ada00d406540078072002c025807d00a200e4005802504720ad4133808d05420a74152808f000e361c303871910ee0a2c6ae8d7301b206844e5806f044e31ba047c23900fa0144169408d84720144012807d00720ad4046811704ce1c5c03e8025011e031c06d408f80fa00e400583fd19ea35ec6608d7f012217fc04d408d84ce1c5c07e83f3011e18044258d7e81171804730407d80a2102c01240618f42012e025800880a301cc01284a30e2e099c031806f00c2122c2b7807d0b1216148168c05287e060c028407d8996099c037807d03da1c5c0618c9c80fb1c5c03cc2670c020c9a039c0390569018603180250072064a028d04d109500e60398051085200e4012806108160732030c051085200e490d8051085200e412b405180720a44023955a807300e400e80512522078c012823d04721084212863902c201843e080b280c3007411c8161023a0a4c14a8299052e009411e8225063e24e40528171122a138c200843d013a2bc2028c29305320a5c0128239007210a408e815d02c216ec0308c5300a1018611e822519d239ac68c8dcb1bf202dc48a927c80a308e401280390c7205040b08417084a0a5414b8d8700a218bc8674051a23a15bc86891a5060a26c201cc2390e2e007401c404b8e0e052a012c025028606f2021c15d259d00ae0138520804b067c028819f000200ac0cf8025100a08e438b8267009604fc096817b00c203740af814900850096015826704721c5c0cf801d009610dc5308123000204fc096877d02f60184012807903e205f40c2806b85320a543038d8680c300743e38601036e3944121846905325054239405f8a5614e421a404b8096067a02bc17102ee00fc4d8805300c2229a029d2c302e1012e02585cf047200ac08f884b00a6157407d81d080a7012c08d85cf047204dc31a815d0232015c029936d0f41014e028921a8097067c015804b00a304d4000404b886e08e4402804b2542014c00040438e2e1764402815d00a1009603e80f3071d006e035819f056a08e402180250036017c045802704ce0da4095868480b7016c043408b8e2e03941bb82670906126c3ec806f0c022174078406b80be006c14b80430016009c0358175021617642ee867905220494796406b803600940218239056a067c005802700d61c5c13380050116039c02d808281171c5c002826701920252035c05f00360a5c0218239033e002c01381070a0e114c935815880bf08e438b819f0016017c241847d08e21214032c753066a11ca02fc19f0816002c6be40559baa37f41158e788037006c11c8717033e002c02a800b033e006c00c4055890611c424281af08e5006e012804304721c5c15a819f0016009c2b7801b011a11641d4898301c6115c0d7941509f2140c2c1853f07f2042c0ba857b01de022c337812104cd006e012801b00aa09fc1ac82b280ab0ad4005826700be009402a806b00ca340c1138d0a80d733441138cd880cb015415a800b00be0094021819f0226325c0d0808304ca0324133856f017d015615a800b00be15bc021819f004e33f46668113192e0684041826500d5006e02f856f004a08e438b82b5033e002c013805505660a0413f82d729de006c64b80650452037a032cd030226334200dc5d300a603246dc801b1095015602a805f0472067c00584cb013202d4a3a806480ab0b5c1a18054817f02fc62c8f2e817f08ac61c8f2e80d730cc79740558016017c0138dc10016067c15a804300be009c0128055192e08e438b806b29de191405f822b1bdd02fe6fd86af044e0d82035c0c9247e0184043405f804a08e438b819f0016120c0d7805f05660d64049405f801608e438b819f090606bc02181e304be0a0414a827f00be3a4c08487010009017e11c8717033e120c00581af0125012615981d70e2e11c406680bf2a66132c23c40258442) (q (ReplayFast.packedGroup 6 0x6c055401789960002006c00d0002132c055400d800200341338019062e003c4d88017021900660068267068e1cdc3b9800106ce267c42088451efe4b2c42e877709d213bc1e080210176141c01481a8801b0004007801700ea1f1a000c40b003a01dc0068d7d04ce0094000807700321a6405d81db213623dc3e3401980ee001c05580bb00320d240ec83171361009603b800d1afa4f44000401d856a001e00e80070f8d008e2838022800316b400080e4804700040224021818616b200fcf6b0b59006e0b285ac80333ff42d640179f5616b200ac08b0b59004e2d6800124b9004632485ac801f000423f400d890a16b2004c6af0b59001e00085ad01820082002c0010b5a120c22e8007205a027c0024007800216b423e845d090a120c0028753012e14b419882a5034d00060078013001e005c00785ad001a001c01280010066007c1a88010800300342d68009002a008c0008007003629843c640158d32004600785ad000e0094070801e801f16b40068007004a005400780090a8e0062007c001001e009c00d82b504ce0a7c00882af001e00542d680070622000415a8267005603cc2c3801b054a0a8c034857502220092007c015001a00040038023086e06ec00780090a8e009400cc0e10031003e0008007004610dc0dd8a610022157418884350a820ad4133802b03e2003c1af91650f1900ae0088025034202a2007c001000e008c21b81bb002a003415a82670aba10d41f985410622161c3e38a61018a197402f8575002200941c7802d03663cbc0678083001e3d1c01583ad1362512c4218f670aa202147b5806c8057001c01280cd0142395200ac00100460054003802a802b00040088007004a00540638a63056a099c020802f01d500560008011000e00942d682b5053e099c0208055002a00bc07040338f060022011c001051a008c057803300020a2414f82b504ce00442c94013815e15740038013004900ce003801129dd008e2d680250816001c012800101ae0ad4133802301c235f2011c001056a001c01283f313aa005424180871ce5005600381ea8003001c01285ad0046000400a804706d200cc4148036806700540238034802b16b401980b70046009411e800100f601fc122800700724b3c021829501b61764530803b00d6024400a815102e100ee00380330b5a009411e8001048a00e402185d914c24b3c06d802300fe02640528053030e006201cc0070046009411e8001048a16b40088059039200cc04e803904861a8c25680bf016617640f893928073001c0118025047a000412285ad002201640e48033016e01ec03f829501aa17640f888710126001c0118025047a000412285ad0022016401bc1c901c100ce0038025047a000412285ad00220652011c025047a00dc2d68025090600440038e510b5a009424180070066008c9674033804a08f40038039006608fc1bb85ad0bfa120c1128011052e0a646e08def1a1e53bc72a8597007649f406d8694807316b4012848300720a642d68011000e3914a77863900b900e600392cf0a1610bc722402d8022001c0164035800e35f2009d02d012d004603385ad0072099c01a8011000e00f47168c97002608cc6e0403d804a001c2388483007a02ac05881bf0c7d00f60128485099601da01cc1c1006b092c2d68007004a00d40fd80250b5a00d400380d32b3e005c05380ea806b00940d080c9004a08f40098039006a035c38d897f00a500d601280130b5a00e40068035000e017c7978083007e013a01cc0250342034a01ac56f0ae6002200bc0170049004e003802512ae091c11e802a802316b400380250022120c01c80130bd600f401a85750096037405380890a7601f201ac013004a004401c803d001a00d40048016806b00d400380250022120c28383f3235200e40308138806b004401a8024807b009404a8699006b024c0704017a23a361a009c007004a004424183350072005c238848507fa0194051856f0aba006c01e80130092075c15985ef009a016c01a404d800e1504056828d0869012600d8007004a120c19a866b104e02b402680488027005c01c801b000e004c3358827015a0a8401a4013804a0044241803908e2001c19a80a307fa1214032856f0aba00f4008802508e2028c00b848301b2016c0eb80cb0026043a01ec04b01ba14fc02b80d101b2023201cc03d002f00440128483010208f2008c011000e00e400b8e588073001c012823d048e014404d856d0047011c6be4017804a08f4123800d000e142c96785cf008e046c06f80e301fe1e32008c0110512005c0ec89b0802f001c72c871b0d2a38b2008c007004a004400f8017099600340038025205a038a008c00d000e00ac0088281002e19742e78025012a1c8438d8009107605dc4d8808f016a036413381a11ce5005e0038e588023001c21b8027007a0a42006c119000e005c0ab801d00560a4414c801a801709940804007804a01bc031840b1b0e01bc05e800700720094031840b00e6099c144827f002e16b421380d700160024948807901ce00341f381e105364bc428181d500460042073d17b0106307c79740798e363edc029406f800e00e40398267051216b406b800b004a01bc0d080790916102c63840798342099c0378ca101ce162403c871b1b5a014a03cc1a100f1002e01c800a8167) (ReplayFast.packedGroup 2 0x338007033e000400285f9002e02ac00187c70016099c05c80090162007c018400b80061f1c03a80008007001400380710002001400b80ab0e9e003c0088169016217e401485070016000c2ec801500260cc2004c2650052008a002c005001a002401880008013003c00287c70022002445d8f67002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35089 : (runProg 6 (evenMask 217) (s35089,get4 s35089 0) p35089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h30 h64 h76 h78 h87 h88 h91 h92 h94 h96 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35089 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z928,Z4872,Z928,Z928⟩,⟨Z1950,(R (R Z5994 u30 30) u94 94),Z1950,Z1950⟩,⟨Z2647,Z7558,Z2647,Z2647⟩⟩,⟨⟨Z186,Z3733,Z186,Z186⟩,⟨(R u88 Z1125 88),(R (R Z5003 u12 12) u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2067,Z6790,Z2067,Z2067⟩,⟨Z2795,(R Z7847 u64 64),Z2795,Z2795⟩⟩,⟨⟨Z335,Z4044,Z335,Z335⟩,⟨Z1343,(R Z5141 u78 78),Z1343,Z1343⟩,⟨(R u107 Z2235 107),(R (R Z7086 u30 30) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2979⟩,⟨⟨(R u107 Z556 107),Z4536,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1755,Z5458,Z1755,Z1755⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7366 u16 16) u30 30) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3241⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3524,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 (R u87 Z980 87) 91),(R (R (R Z4919 u12 12) u76 76) u78 78),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1981,(R Z6238 u16 16),Z1981,Z1981⟩,⟨(R u124 Z2672 124),(R (R Z7701 u30 30) u94 94),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u65 Z231 65),Z3794,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (R Z5021 u12 12) u76 76),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z2088,(R (R (R Z6855 u30 30) u64 64) u94 94),Z2088,Z2088⟩,Z2843⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4080 u12 12) u76 76),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1477,(R Z5166 u78 78),Z1477,Z1477⟩,⟨(R u45 Z2309 45),(R Z7173 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u124 Z3095 124)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4644,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u43 Z1792 43),(R Z5716 u96 96),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2507 113),(R (R Z7394 u16 16) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3314 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1022 88),(R (R Z4939 u12 12) u76 76),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2006,(R (R (R Z6536 u30 30) u92 92) u94 94),Z2006,Z2006⟩,⟨(R u113 Z2726 113),(R (R Z7774 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z268,Z3831,Z268,Z268⟩,⟨(R u88 Z1239 88),(R (R Z5040 u12 12) u76 76),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2877⟩,⟨⟨Z397,(R (R Z4116 u12 12) u76 76),Z397,Z397⟩,⟨Z1518,(R Z5188 u78 78),Z1518,Z1518⟩,⟨(R u109 Z2326 109),(R (R Z7257 u30 30) u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 Z3141 109)⟩,⟨⟨Z773,(R (R Z4744 u12 12) u76 76),Z773,Z773⟩,⟨Z1862,(R Z5766 u96 96),Z1862,Z1862⟩,⟨(R u49 Z2526 49),(R (R Z7455 u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3665,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1072 87),(R (R Z4960 u12 12) u76 76),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2051,Z6724,Z2051,Z2051⟩,⟨Z2774,(R (R (R Z7790 u30 30) u64 64) u94 94),Z2774,Z2774⟩⟩,⟨⟨(R Z298 u78 78),Z3880,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u91 Z1293 91),(R Z5069 u78 78),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2205,(R (R Z7004 u30 30) u94 94),Z2205,Z2205⟩,(R u113 Z2928 113)⟩,⟨⟨Z478,Z4210,Z478,Z478⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),Z5302,(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2360 109),(R Z7305 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3195⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4789 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1884,Z5818,Z1884,Z1884⟩,⟨(R u113 Z2558 113),(R (R Z7492 u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3495,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z933,(R (R (R Z4904 u12 12) u76 76) u78 78),Z933,Z933⟩,⟨Z1959,(R (R Z6066 u30 30) u94 94),Z1959,Z1959⟩,⟨(R Z2652 u60 60),(R (R Z7598 u30 30) u94 94),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z191 u76 76),Z3758,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u88 Z1133 88),(R (R Z5007 u12 12) u76 76),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2076,Z6803,Z2076,Z2076⟩,Z2816⟩,⟨⟨(R u87 Z343 87),(R (R (R Z4052 u12 12) u76 76) u78 78),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5149 u78 78) u96 96),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2243 43),(R (R (R Z7128 u30 30) u92 92) u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u124 Z2986 124)⟩,⟨⟨(R u45 Z622 45),(R Z4556 u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1770,Z5499,Z1770,Z1770⟩,⟨Z2481,(R Z7370 u16 16),Z2481,Z2481⟩,Z3261⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3553,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z992,(R (R Z4924 u12 12) u76 76),Z992,Z992⟩,⟨Z1985,(R Z6274 u16 16),Z1985,Z1985⟩,⟨(R u49 Z2682 49),(R (R (R Z7733 u30 30) u92 92) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z244,Z3810,Z244,Z244⟩,⟨(R u87 Z1187 87),(R (R Z5025 u12 12) u76 76),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2092,Z6874,Z2092,Z2092⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨Z383,(R (R Z4088 u12 12) u76 76),Z383,Z383⟩,⟨Z1492,(R Z5171 u78 78),Z1492,Z1492⟩,⟨(R u109 Z2313 109),(R Z7182 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u124 (R (R Z3102 u92 92) u123 123) 124)⟩,⟨⟨(R Z696 u30 30),Z4704,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u107 Z1827 107),Z5741,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2511 113),Z7405,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1031,(R (R Z4945 u12 12) u76 76),Z1031,Z1031⟩,⟨Z2021,(R (R Z6586 u30 30) u94 94),Z2021,Z2021⟩,⟨Z2748,(R (R Z7778 u30 30) u94 94),Z2748,Z2748⟩⟩,⟨⟨Z272,Z3847,Z272,Z272⟩,⟨(R (R u88 Z1253 88) u96 96),(R (R Z5045 u12 12) u76 76),(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨Z2155,(R (R Z6937 u30 30) u94 94),Z2155,Z2155⟩,(R u88 Z2881 88)⟩,⟨⟨Z406,(R (R Z4120 u12 12) u76 76),Z406,Z406⟩,⟨Z1582,(R Z5198 u96 96),Z1582,Z1582⟩,⟨(R u45 Z2331 45),(R (R Z7261 u30 30) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u109 Z3150 109)⟩,⟨⟨Z812,(R (R Z4749 u12 12) u76 76),Z812,Z812⟩,⟨Z1867,(R Z5773 u96 96),Z1867,Z1867⟩,⟨(R u49 Z2530 49),(R (R Z7459 u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3380⟩⟩,⟨⟨⟨Z139,Z3675,Z139,Z139⟩,⟨(R u87 Z1083 87),(R (R Z4965 u12 12) u76 76),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2055,(R (R Z6755 u30 30) u94 94),Z2055,Z2055⟩,⟨Z2778,(R (R Z7794 u30 30) u94 94),Z2778,Z2778⟩⟩,⟨⟨Z318,Z3885,Z318,Z318⟩,⟨Z1309,(R Z5083 u78 78),Z1309,Z1309⟩,⟨(R u43 Z2213 43),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2952⟩,⟨⟨(R Z485 u12 12),Z4232,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R Z5374 u96 96),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7316 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3206 u94 94)⟩,⟨⟨Z894,Z4797,Z894,Z894⟩,⟨Z1888,Z5838,Z1888,Z1888⟩,⟨(R u49 Z2588 49),(R Z7526 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3501,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R (R (R Z4910 u12 12) u76 76) u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1967,(R (R Z6134 u30 30) u94 94),Z1967,Z1967⟩,⟨(R u124 Z2662 124),(R (R Z7602 u30 30) u94 94),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3762,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1146 u94 94),(R (R (R Z5012 u12 12) u76 76) u96 96),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2080,(R Z6843 u92 92),Z2080,Z2080⟩,(R u87 Z2823 87)⟩,⟨⟨Z353,(R (R Z4056 u12 12) u76 76),Z353,Z353⟩,⟨(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R Z5156 u78 78) u96 96),(R (R (R u91 Z1410 91) u92 92) u123 123),(R (R (R u91 Z1410 91) u92 92) u123 123)⟩,⟨(R u107 Z2270 107),(R (R Z7140 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2990⟩,⟨⟨(R u45 Z637 45),(R Z4563 u96 96),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1775,Z5607,Z1775,Z1775⟩,⟨Z2485,(R Z7379 u16 16),Z2485,Z2485⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3560,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z999,(R (R Z4929 u12 12) u76 76),Z999,Z999⟩,⟨Z1989,(R (R Z6316 u30 30) u94 94),Z1989,Z1989⟩,⟨(R u49 Z2694 49),(R (R (R Z7737 u30 30) u92 92) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z256,Z3818,Z256,Z256⟩,⟨(R u87 Z1194 87),(R (R Z5030 u12 12) u76 76),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2096,(R Z6885 u16 16),Z2096,Z2096⟩,Z2867⟩,⟨⟨(R u88 Z387 88),(R (R Z4100 u12 12) u76 76),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1507,(R Z5176 u78 78),Z1507,Z1507⟩,⟨(R u109 Z2317 109),Z7195,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u45 Z3113 45)⟩,⟨⟨(R Z747 u16 16),(R (R Z4734 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1837,(R Z5753 u96 96),Z1837,Z1837⟩,⟨(R u113 Z2516 113),(R (R Z7435 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3326⟩⟩,⟨⟨⟨Z87,Z3633,Z87,Z87⟩,⟨Z1051,(R (R Z4950 u12 12) u76 76),Z1051,Z1051⟩,⟨Z2032,(R (R (R Z6597 u30 30) u64 64) u94 94),Z2032,Z2032⟩,⟨Z2755,(R (R Z7782 u30 30) u94 94),Z2755,Z2755⟩⟩,⟨⟨Z285,Z3868,Z285,Z285⟩,⟨(R Z1276 u27 27),(R (R Z5050 u12 12) u76 76),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2177,Z6953,Z2177,Z2177⟩,(R u88 Z2885 88)⟩,⟨⟨(R u65 Z440 65),(R Z4162 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u91 Z1611 91),(R Z5237 u96 96),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u45 Z2335 45),(R Z7271 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z4757 u78 78),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1875,(R Z5782 u96 96),Z1875,Z1875⟩,⟨(R u113 Z2550 113),Z7474,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3388⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3684,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1102,(R (R Z4983 u12 12) u76 76),Z1102,Z1102⟩,⟨Z2059,(R (R (R Z6770 u16 16) u30 30) u94 94),Z2059,Z2059⟩,⟨Z2782,(R Z7807 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R Z325 u23 23),(R (R Z3976 u12 12) u76 76),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1316,(R Z5091 u78 78),Z1316,Z1316⟩,⟨(R u43 Z2223 43),(R Z7037 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z2968 u60 60)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4250,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5380 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3210 u94 94)⟩,⟨⟨Z907,Z4852,Z907,Z907⟩,⟨Z1913,Z5855,Z1913,Z1913⟩,⟨(R u113 Z2613 113),(R (R Z7534 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3517,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 (R u87 Z967 87) 91),(R (R (R Z4914 u12 12) u76 76) u78 78),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1973,(R (R Z6199 u30 30) u94 94),Z1973,Z1973⟩,⟨(R u124 Z2668 124),(R (R Z7696 u64 64) u92 92),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3767,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R (R (R Z5016 u12 12) u76 76) u96 96),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z2084,(R (R Z6851 u30 30) u94 94),Z2084,Z2084⟩,(R u87 Z2833 87)⟩,⟨⟨Z366,(R (R Z4072 u12 12) u76 76),Z366,Z366⟩,⟨(R (R Z1434 u12 12) u27 27),(R Z5160 u78 78),(R (R Z1434 u12 12) u27 27),(R (R Z1434 u12 12) u27 27)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u109 Z663 109),Z4616,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1781,Z5631,Z1781,Z1781⟩,⟨(R u49 Z2495 49),(R Z7385 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R u124 Z3301 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1009,(R (R Z4933 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1993,Z6378,Z1993,Z1993⟩,⟨(R u113 Z2714 113),(R (R Z7768 u64 64) u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z261,Z3826,Z261,Z261⟩,⟨(R u88 (R u87 Z1231 87) 88),(R (R Z5035 u12 12) u76 76),(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,⟨Z2100,Z6902,Z2100,Z2100⟩,Z2872⟩,⟨⟨(R u88 Z393 88),(R (R Z4106 u12 12) u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1514 u94 94),(R Z5182 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2322 109),(R (R Z7239 u30 30) u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 Z3124 45)⟩,⟨⟨Z753,(R (R Z4740 u12 12) u76 76),Z753,Z753⟩,⟨Z1856,(R Z5759 u96 96),Z1856,Z1856⟩,⟨(R u113 Z2521 113),(R Z7448 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1067,(R (R (R Z4956 u12 12) u76 76) u96 96),Z1067,Z1067⟩,⟨Z2047,Z6654,Z2047,Z2047⟩,⟨Z2768,(R (R (R Z7786 u30 30) u64 64) u94 94),Z2768,Z2768⟩⟩,⟨⟨(R Z294 u78 78),Z3876,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u91 Z1284 91),(R Z5057 u78 78),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2201,(R Z6995 u92 92),Z2201,Z2201⟩,(R u49 Z2902 49)⟩,⟨⟨Z459,(R Z4176 u78 78),Z459,Z459⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z5270 u96 96),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u45 Z2339 45),(R (R Z7297 u16 16) u92 92),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4761 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1879,Z5792,Z1879,Z1879⟩,⟨(R u113 Z2554 113),Z7480,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3394⟩⟩,⟨⟨⟨Z174,Z3708,Z174,Z174⟩,⟨(R (R Z1119 u24 24) u30 30),(R (R Z4987 u12 12) u76 76),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z2063,(R (R Z6778 u16 16) u64 64),Z2063,Z2063⟩,⟨Z2786,(R Z7836 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z330,Z4008,Z330,Z330⟩,⟨Z1323,(R Z5098 u78 78),Z1323,Z1323⟩,⟨(R u107 Z2228 107),(R (R Z7067 u16 16) u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u124 Z2973 124)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4356,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1742,Z5414,Z1742,Z1742⟩,⟨(R Z2456 u64 64),(R (R (R Z7362 u16 16) u30 30) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3235 u64 64)⟩,⟨⟨Z922,(R Z4863 u96 96),Z922,Z922⟩,⟨(R u109 Z1930 109),Z5862,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2628,(R (R (R Z7538 u30 30) u64 64) u94 94),Z2628,Z2628⟩,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z930,Z4876,Z930,Z930⟩,⟨Z1953,(R (R Z5996 u30 30) u94 94),Z1953,Z1953⟩,⟨(R Z2649 u60 60),(R (R Z7579 u30 30) u94 94),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z188 u76 76),Z3735,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1127,(R (R Z5004 u12 12) u76 76),Z1127,Z1127⟩,⟨Z2068,(R (R Z6797 u30 30) u94 94),Z2068,Z2068⟩,Z2801⟩,⟨⟨(R u87 Z336 87),Z4048,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1353,(R Z5142 u78 78),Z1353,Z1353⟩,⟨(R u107 Z2239 107),Z7089,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u124 Z2983 124)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4540,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1756,Z5483,Z1756,Z1756⟩,⟨Z2477,(R (R (R Z7367 u16 16) u30 30) u94 94),Z2477,Z2477⟩,Z3246⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3525,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z982 91),(R (R (R Z4920 u12 12) u76 76) u78 78),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1982,(R (R (R Z6258 u16 16) u30 30) u94 94),Z1982,Z1982⟩,⟨(R u124 Z2674 124),(R (R Z7702 u30 30) u94 94),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3795,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R (R Z5022 u12 12) u76 76),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z2089,(R Z6862 u64 64),Z2089,Z2089⟩,Z2846⟩,⟨⟨Z380,(R (R (R Z4081 u12 12) u76 76) u96 96),Z380,Z380⟩,⟨(R Z1489 u30 30),(R Z5167 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2310 45),(R (R Z7178 u16 16) u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u124 (R Z3099 u123 123) 124)⟩,⟨⟨(R Z693 u16 16),Z4648,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1815 107),Z5737,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2508 113),(R (R Z7396 u16 16) u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,(R (R Z4941 u12 12) u76 76),Z1025,Z1025⟩,⟨Z2017,(R (R Z6574 u30 30) u94 94),Z2017,Z2017⟩,⟨Z2731,(R (R (R Z7775 u30 30) u64 64) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z269,Z3832,Z269,Z269⟩,⟨(R u88 Z1240 88),(R (R Z5041 u12 12) u76 76),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6928 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2878⟩,⟨⟨(R u88 Z398 88),(R (R Z4117 u12 12) u76 76),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1572,(R Z5189 u78 78),Z1572,Z1572⟩,⟨(R u109 Z2327 109),(R (R Z7258 u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z774,(R (R Z4745 u12 12) u76 76),Z774,Z774⟩,⟨Z1863,(R Z5769 u96 96),Z1863,Z1863⟩,⟨(R u49 Z2527 49),(R (R Z7456 u30 30) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3670,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1076,(R (R Z4961 u12 12) u76 76),Z1076,Z1076⟩,⟨Z2052,(R Z6730 u64 64),Z2052,Z2052⟩,⟨Z2775,(R (R Z7791 u30 30) u94 94),Z2775,Z2775⟩⟩,⟨⟨(R Z299 u78 78),Z3881,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u91 Z1296 91),(R Z5079 u78 78),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2206,(R (R Z7005 u30 30) u94 94),Z2206,Z2206⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z480 u12 12),Z4212,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5303,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2361 109),(R (R Z7310 u16 16) u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3198⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4791,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1885,Z5819,Z1885,Z1885⟩,⟨Z2574,(R (R Z7513 u30 30) u94 94),Z2574,Z2574⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3496,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,(R (R (R Z4905 u12 12) u76 76) u78 78),Z934,Z934⟩,⟨Z1962,(R (R Z6068 u30 30) u94 94),Z1962,Z1962⟩,⟨(R Z2653 u60 60),(R (R Z7599 u30 30) u94 94),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z192 u76 76),Z3759,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u88 Z1134 88),(R (R Z5008 u12 12) u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2077,(R (R Z6809 u30 30) u94 94),Z2077,Z2077⟩,(R u87 Z2817 87)⟩,⟨⟨(R u87 Z345 87),(R (R Z4053 u12 12) u76 76),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u91 Z1398 91),(R (R Z5150 u78 78) u96 96),(R u91 Z1398 91),(R u91 Z1398 91)⟩,⟨(R u43 Z2244 43),(R Z7131 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u45 Z625 45),(R Z4560 u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1771,(R Z5598 u96 96),Z1771,Z1771⟩,⟨Z2482,(R (R Z7376 u16 16) u64 64),Z2482,Z2482⟩,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3555,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z993,(R (R Z4926 u12 12) u76 76),Z993,Z993⟩,⟨Z1986,(R Z6286 u16 16),Z1986,Z1986⟩,⟨(R u49 Z2687 49),(R (R (R Z7734 u30 30) u92 92) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z247,Z3813,Z247,Z247⟩,⟨(R u87 Z1189 87),(R (R Z5027 u12 12) u76 76),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2093,Z6875,Z2093,Z2093⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z384,(R (R Z4092 u12 12) u76 76),Z384,Z384⟩,⟨Z1503,(R Z5172 u78 78),Z1503,Z1503⟩,⟨(R u109 Z2314 109),(R Z7186 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4716,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u107 Z1828 107),Z5742,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2512 113),Z7406,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1034 88),(R (R Z4946 u12 12) u76 76),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2022,(R (R Z6588 u30 30) u94 94),Z2022,Z2022⟩,⟨Z2749,(R (R Z7779 u30 30) u94 94),Z2749,Z2749⟩⟩,⟨⟨Z273,Z3854,Z273,Z273⟩,⟨Z1254,(R (R Z5046 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2171,Z6939,Z2171,Z2171⟩,(R u88 Z2882 88)⟩,⟨⟨(R u1 Z414 1),(R Z4124 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1588,Z5211,Z1588,Z1588⟩,⟨(R u45 Z2332 45),(R (R Z7262 u30 30) u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),(R (R Z4750 u12 12) u76 76),(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,⟨Z1869,(R Z5775 u96 96),Z1869,Z1869⟩,⟨(R u49 Z2531 49),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3382⟩⟩,⟨⟨⟨Z141,Z3677,Z141,Z141⟩,⟨Z1093,(R (R Z4980 u12 12) u76 76),Z1093,Z1093⟩,⟨Z2056,(R Z6763 u64 64),Z2056,Z2056⟩,⟨Z2779,(R (R (R Z7795 u30 30) u64 64) u94 94),Z2779,Z2779⟩⟩,⟨⟨(R Z321 u23 23),Z3886,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1310,(R Z5084 u78 78),Z1310,Z1310⟩,⟨(R u43 Z2214 43),Z7016,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2956⟩,⟨⟨Z495,Z4240,Z495,Z495⟩,⟨Z1678,(R Z5375 u96 96),Z1678,Z1678⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7319 u16 16) u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3207 u94 94)⟩,⟨⟨Z904,Z4802,Z904,Z904⟩,⟨Z1889,Z5843,Z1889,Z1889⟩,⟨(R u113 Z2602 113),(R (R Z7531 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3503,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z959 u23 23),(R (R (R (R Z4911 u12 12) u76 76) u78 78) u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1968,(R (R Z6136 u30 30) u94 94),Z1968,Z1968⟩,⟨(R u124 Z2663 124),(R (R Z7603 u30 30) u94 94),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3763,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R (R Z5013 u12 12) u76 76) u96 96),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2081,(R (R Z6848 u30 30) u94 94),Z2081,Z2081⟩,(R u87 Z2828 87)⟩,⟨⟨Z354,(R (R Z4060 u12 12) u76 76),Z354,Z354⟩,⟨(R (R (R u91 Z1411 91) u92 92) u123 123),(R Z5157 u78 78),(R (R (R u91 Z1411 91) u92 92) u123 123),(R (R (R u91 Z1411 91) u92 92) u123 123)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z7141 u30 30) u94 94),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z2991⟩,⟨⟨(R u109 Z657 109),(R Z4584 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1778,(R Z5612 u96 96),Z1778,Z1778⟩,⟨Z2486,(R (R Z7382 u16 16) u64 64),Z2486,Z2486⟩,(R u124 Z3295 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3581,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1003,(R (R Z4930 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1990,Z6326,Z1990,Z1990⟩,⟨(R u113 Z2708 113),(R (R (R Z7738 u30 30) u92 92) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z257,Z3821,Z257,Z257⟩,⟨(R u87 Z1200 87),(R (R Z5031 u12 12) u76 76),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2097,(R (R Z6892 u30 30) u94 94),Z2097,Z2097⟩,Z2869⟩,⟨⟨(R u88 Z389 88),(R (R Z4102 u12 12) u76 76),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1509,(R Z5177 u78 78),Z1509,Z1509⟩,⟨(R u109 Z2319 109),(R Z7201 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z748 u16 16),(R (R Z4735 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1849,(R Z5754 u96 96),Z1849,Z1849⟩,⟨(R u113 Z2517 113),(R Z7443 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3327⟩⟩,⟨⟨⟨Z88,Z3635,Z88,Z88⟩,⟨(R Z1063 u23 23),(R (R Z4951 u12 12) u76 76),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2043,(R (R (R Z6598 u30 30) u64 64) u94 94),Z2043,Z2043⟩,⟨Z2757,(R (R Z7783 u30 30) u94 94),Z2757,Z2757⟩⟩,⟨⟨Z286,Z3873,Z286,Z286⟩,⟨(R Z1278 u27 27),(R (R Z5052 u12 12) u76 76),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2178,(R (R Z6962 u30 30) u94 94),Z2178,Z2178⟩,(R u88 Z2886 88)⟩,⟨⟨(R u65 Z446 65),(R Z4166 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u87 Z1612 87),Z5261,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2336 45),(R Z7277 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R (R Z828 u76 76) u96 96),(R (R Z4758 u78 78) u96 96),(R (R Z828 u76 76) u96 96),(R (R Z828 u76 76) u96 96)⟩,⟨Z1876,(R Z5784 u96 96),Z1876,Z1876⟩,⟨(R u113 Z2551 113),Z7475,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3390⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3688,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1105,(R (R Z4984 u12 12) u76 76),Z1105,Z1105⟩,⟨Z2060,(R Z6774 u16 16),Z2060,Z2060⟩,⟨Z2783,(R Z7814 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R Z326 u23 23),(R Z3980 u78 78),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1317,(R Z5094 u78 78),Z1317,Z1317⟩,⟨(R u43 Z2224 43),(R (R Z7044 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z2970 u60 60)⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4252,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5381 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R (R Z7353 u16 16) u30 30) u92 92) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3211⟩,⟨⟨Z908,(R Z4859 u96 96),Z908,Z908⟩,⟨(R u109 Z1918 109),Z5856,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2614 113),(R (R Z7535 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3519,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z970 91),(R (R (R Z4915 u12 12) u76 76) u78 78),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1975,(R (R Z6200 u30 30) u94 94),Z1975,Z1975⟩,⟨(R u124 Z2669 124),(R (R Z7697 u30 30) u94 94),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z225 65),Z3769,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R (R Z5017 u12 12) u76 76) u96 96),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z2085,(R (R Z6852 u30 30) u94 94),Z2085,Z2085⟩,Z2834⟩,⟨⟨(R Z375 u16 16),(R (R Z4077 u12 12) u76 76),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1435 u27 27) u60 60),(R Z5161 u78 78),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u45 Z2299 45),Z7159,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u124 Z3089 124)⟩,⟨⟨(R u109 Z664 109),Z4624,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1782,Z5642,Z1782,Z1782⟩,⟨(R u49 Z2496 49),(R Z7388 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R u124 Z3302 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1016 88),(R (R Z4935 u12 12) u76 76),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1994,(R (R Z6414 u30 30) u94 94),Z1994,Z1994⟩,⟨(R u113 Z2718 113),(R (R Z7769 u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z262,Z3827,Z262,Z262⟩,⟨(R u88 (R u87 Z1233 87) 88),(R (R Z5036 u12 12) u76 76),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨Z2101,(R (R Z6908 u30 30) u94 94),Z2101,Z2101⟩,(R u88 Z2873 88)⟩,⟨⟨Z394,(R (R Z4107 u12 12) u76 76),Z394,Z394⟩,⟨(R Z1515 u94 94),(R Z5183 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2323 109),(R Z7247 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z755,(R (R (R Z4741 u12 12) u76 76) u96 96),Z755,Z755⟩,⟨Z1858,(R Z5761 u96 96),Z1858,Z1858⟩,⟨Z2522,(R (R Z7452 u64 64) u92 92),Z2522,Z2522⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3653,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1068 u23 23),(R (R Z4957 u12 12) u76 76),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2048,(R Z6698 u64 64),Z2048,Z2048⟩,⟨Z2769,(R (R Z7787 u30 30) u94 94),Z2769,Z2769⟩⟩,⟨⟨(R Z295 u78 78),Z3877,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1286,(R (R Z5063 u78 78) u96 96),Z1286,Z1286⟩,⟨Z2202,(R (R Z7001 u30 30) u94 94),Z2202,Z2202⟩,(R u49 Z2908 49)⟩,⟨⟨Z466,(R Z4184 u78 78),Z466,Z466⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5298,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 Z2356 109),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3185⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4763 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1880,Z5797,Z1880,Z1880⟩,⟨(R u113 Z2555 113),Z7483,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3395⟩⟩,⟨⟨⟨Z177,Z3710,Z177,Z177⟩,⟨(R (R Z1121 u24 24) u30 30),(R (R Z4989 u12 12) u76 76),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2064,(R (R Z6784 u30 30) u94 94),Z2064,Z2064⟩,⟨Z2787,Z7837,Z2787,Z2787⟩⟩,⟨⟨(R u87 Z332 87),(R Z4012 u96 96),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1327,(R Z5116 u78 78),Z1327,Z1327⟩,⟨(R u107 Z2230 107),(R (R Z7073 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u124 Z2975 124)⟩,⟨⟨Z512,Z4368,Z512,Z512⟩,⟨Z1745,Z5417,Z1745,Z1745⟩,⟨(R Z2457 u16 16),(R (R (R Z7363 u16 16) u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R Z3236 u64 64)⟩,⟨⟨Z924,(R Z4864 u96 96),Z924,Z924⟩,⟨(R u109 Z1931 109),Z5864,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2635,Z7552,Z2635,Z2635⟩,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z931,Z4879,Z931,Z931⟩,⟨Z1955,(R Z6026 u64 64),Z1955,Z1955⟩,⟨(R Z2650 u60 60),(R (R (R Z7588 u30 30) u92 92) u94 94),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z189 u76 76),Z3739,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1128,(R (R Z5005 u12 12) u76 76),Z1128,Z1128⟩,⟨Z2069,Z6801,Z2069,Z2069⟩,(R Z2810 u23 23)⟩,⟨⟨(R u87 Z340 87),(R (R (R Z4049 u12 12) u76 76) u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5143 u78 78),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R (R u107 Z2241 107) u123 123),(R (R Z7098 u30 30) u94 94),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,(R u124 Z2984 124)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4548,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1768,Z5495,Z1768,Z1768⟩,⟨Z2479,(R (R (R Z7368 u16 16) u30 30) u94 94),Z2479,Z2479⟩,(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3528,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z989,(R (R Z4921 u12 12) u76 76),Z989,Z989⟩,⟨Z1983,(R (R (R Z6260 u16 16) u30 30) u94 94),Z1983,Z1983⟩,⟨Z2677,(R (R Z7703 u30 30) u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z237 65),Z3799,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z5023 u12 12) u76 76),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z2090,(R Z6868 u64 64),Z2090,Z2090⟩,Z2852⟩,⟨⟨Z381,(R (R (R Z4082 u12 12) u76 76) u96 96),Z381,Z381⟩,⟨(R Z1490 u30 30),(R Z5168 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2311 45),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u124 (R (R Z3100 u92 92) u123 123) 124)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4676,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u107 Z1818 107),Z5738,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2509 113),Z7398,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1027 88),(R (R (R Z4942 u12 12) u76 76) u96 96),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2018,(R (R Z6578 u30 30) u94 94),Z2018,Z2018⟩,⟨Z2734,(R (R Z7776 u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z270,Z3833,Z270,Z270⟩,⟨(R u88 Z1243 88),(R (R Z5042 u12 12) u76 76),(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6929 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u88 Z2879 88)⟩,⟨⟨(R u88 Z399 88),(R (R Z4118 u12 12) u76 76),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1575,(R Z5192 u78 78),Z1575,Z1575⟩,⟨(R u109 Z2328 109),(R (R Z7259 u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z775,(R (R Z4746 u12 12) u76 76),Z775,Z775⟩,⟨Z1864,(R Z5770 u96 96),Z1864,Z1864⟩,⟨(R u49 Z2528 49),(R (R Z7457 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3671,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1077,(R (R Z4962 u12 12) u76 76),Z1077,Z1077⟩,⟨Z2053,(R Z6732 u16 16),Z2053,Z2053⟩,⟨Z2776,(R (R Z7792 u30 30) u94 94),Z2776,Z2776⟩⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,⟨Z1305,(R Z5080 u78 78),Z1305,Z1305⟩,⟨(R u43 Z2210 43),(R (R Z7006 u30 30) u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z2942 u123 123)⟩,⟨⟨(R Z483 u12 12),Z4220,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z5363 u96 96),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u109 Z2363 109),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3201⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4792,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1886,Z5828,Z1886,Z1886⟩,⟨(R u49 Z2576 49),(R (R (R Z7522 u30 30) u92 92) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3498,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R (R (R Z4906 u12 12) u76 76) u78 78),Z936,Z936⟩,⟨Z1964,Z6074,Z1964,Z1964⟩,⟨(R Z2654 u60 60),(R (R Z7600 u30 30) u94 94),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z193 u76 76),Z3760,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u88 Z1137 88),(R (R Z5010 u12 12) u76 76),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2078,(R (R Z6830 u30 30) u94 94),Z2078,Z2078⟩,(R u87 Z2820 87)⟩,⟨⟨(R u87 Z346 87),(R (R Z4054 u12 12) u76 76),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R Z5152 u78 78) u96 96),(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R u43 Z2247 43),(R (R Z7138 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u45 Z628 45),(R Z4561 u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1772,Z5600,Z1772,Z1772⟩,⟨Z2483,(R Z7377 u16 16),Z2483,Z2483⟩,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3557,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z997,(R (R (R Z4927 u12 12) u76 76) u96 96),Z997,Z997⟩,⟨Z1987,(R (R Z6290 u16 16) u64 64),Z1987,Z1987⟩,⟨(R u49 Z2688 49),(R (R (R Z7735 u30 30) u92 92) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z249,Z3816,Z249,Z249⟩,⟨(R u87 Z1190 87),(R (R Z5028 u12 12) u76 76),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2094,(R Z6877 u64 64),Z2094,Z2094⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u88 Z385 88),(R (R Z4096 u12 12) u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1504,(R Z5173 u78 78),Z1504,Z1504⟩,⟨(R u109 Z2315 109),(R (R Z7187 u16 16) u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3105⟩,⟨⟨Z724,Z4732,Z724,Z724⟩,⟨(R u107 Z1830 107),Z5743,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2513 113),Z7408,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1039 u92 92),(R (R Z4947 u12 12) u76 76),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2023,(R (R Z6590 u30 30) u94 94),Z2023,Z2023⟩,⟨Z2750,(R (R Z7780 u30 30) u94 94),Z2750,Z2750⟩⟩,⟨⟨Z277,Z3861,Z277,Z277⟩,⟨Z1273,(R (R Z5047 u12 12) u76 76),Z1273,Z1273⟩,⟨Z2175,Z6940,Z2175,Z2175⟩,Z2883⟩,⟨⟨(R u65 Z434 65),(R Z4146 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5216,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 Z2333 45),(R (R Z7263 u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3153⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R Z4752 u78 78),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1870,(R Z5779 u96 96),Z1870,Z1870⟩,⟨(R u49 Z2532 49),Z7468,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3384⟩⟩,⟨⟨⟨Z148,Z3680,Z148,Z148⟩,⟨Z1095,(R (R (R Z4981 u12 12) u76 76) u96 96),Z1095,Z1095⟩,⟨Z2057,(R Z6764 u16 16),Z2057,Z2057⟩,⟨Z2780,(R (R (R Z7796 u30 30) u64 64) u94 94),Z2780,Z2780⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z3898 u12 12) u76 76),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1311,(R Z5086 u78 78),Z1311,Z1311⟩,⟨(R u43 Z2221 43),Z7024,(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2963⟩,⟨⟨Z505,Z4246,Z505,Z505⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5377 u96 96),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3208 u94 94)⟩,⟨⟨Z905,(R Z4828 u96 96),Z905,Z905⟩,⟨Z1890,Z5845,Z1890,Z1890⟩,⟨(R u113 Z2604 113),(R (R Z7532 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3505,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z960 u27 27),(R (R (R Z4912 u12 12) u76 76) u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1970,(R Z6170 u16 16),Z1970,Z1970⟩,⟨Z2664,(R (R (R Z7604 u30 30) u64 64) u94 94),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z201 1),Z3764,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (R (R Z5014 u12 12) u76 76) u96 96),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z2082,(R (R Z6849 u30 30) u94 94),Z2082,Z2082⟩,(R u87 Z2831 87)⟩,⟨⟨Z357,(R (R Z4069 u12 12) u76 76),Z357,Z357⟩,⟨(R (R u91 Z1412 91) u123 123),(R Z5158 u78 78),(R (R u91 Z1412 91) u123 123),(R (R u91 Z1412 91) u123 123)⟩,⟨(R u107 Z2273 107),(R (R Z7142 u30 30) u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2997⟩,⟨⟨(R u109 Z659 109),Z4592,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1779,(R Z5616 u96 96),Z1779,Z1779⟩,⟨(R u49 Z2490 49),(R Z7383 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3585,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1004,(R (R Z4931 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1991,(R (R Z6366 u30 30) u94 94),Z1991,Z1991⟩,⟨(R u113 Z2712 113),(R (R (R Z7739 u30 30) u92 92) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z258,Z3823,Z258,Z258⟩,⟨(R u88 (R u87 Z1228 87) 88),(R (R Z5032 u12 12) u76 76),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨Z2098,Z6897,Z2098,Z2098⟩,(R u88 Z2870 88)⟩,⟨⟨(R u88 Z391 88),(R (R Z4104 u12 12) u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1510,(R Z5179 u78 78),Z1510,Z1510⟩,⟨(R u109 Z2320 109),(R (R Z7206 u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z749 u16 16),(R (R Z4736 u12 12) u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1850,(R Z5756 u96 96),Z1850,Z1850⟩,⟨(R u113 Z2518 113),(R (R (R Z7444 u30 30) u92 92) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1064 u23 23),(R (R Z4953 u12 12) u76 76),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2044,(R (R (R Z6600 u30 30) u64 64) u94 94),Z2044,Z2044⟩,⟨Z2759,(R (R Z7784 u30 30) u94 94),Z2759,Z2759⟩⟩,⟨⟨Z289,Z3874,Z289,Z289⟩,⟨(R u91 Z1281 91),(R (R Z5053 u12 12) u76 76),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2180,(R (R Z6983 u30 30) u94 94),Z2180,Z2180⟩,Z2887⟩,⟨⟨(R u65 Z449 65),(R Z4168 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u87 Z1613 87),Z5262,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2337 45),(R Z7292 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u96 96),(R Z4759 u78 78),(R (R (R Z829 u76 76) u78 78) u96 96),(R (R (R Z829 u76 76) u78 78) u96 96)⟩,⟨Z1877,Z5789,Z1877,Z1877⟩,⟨(R u113 Z2552 113),(R Z7478 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3392⟩⟩,⟨⟨⟨Z164,Z3691,Z164,Z164⟩,⟨Z1114,(R (R Z4985 u12 12) u76 76),Z1114,Z1114⟩,⟨Z2061,(R Z6775 u16 16),Z2061,Z2061⟩,⟨Z2784,Z7819,Z2784,Z2784⟩⟩,⟨⟨Z328,Z3984,Z328,Z328⟩,⟨Z1321,(R Z5095 u78 78),Z1321,Z1321⟩,⟨(R u107 Z2226 107),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2971⟩,⟨⟨(R Z509 u76 76),Z4308,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5392,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7357 u16 16) u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z920,(R Z4860 u96 96),Z920,Z920⟩,⟨(R u109 Z1924 109),Z5858,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2617 113),(R (R Z7536 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3521,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z971 91),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1976,(R Z6230 u64 64),Z1976,Z1976⟩,⟨Z2670,(R (R Z7698 u30 30) u94 94),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R (R Z5019 u12 12) u76 76) u96 96),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2086,(R (R Z6853 u30 30) u94 94),Z2086,Z2086⟩,Z2840⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4078 u12 12) u76 76),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R (R Z1437 u12 12) u27 27) u60 60),(R Z5163 u78 78),(R (R (R Z1437 u12 12) u27 27) u60 60),(R (R (R Z1437 u12 12) u27 27) u60 60)⟩,⟨(R u45 Z2300 45),Z7160,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u124 Z3090 124)⟩,⟨⟨(R Z665 u78 78),Z4628,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1784,(R Z5710 u96 96),Z1784,Z1784⟩,⟨(R u49 Z2505 49),(R (R Z7391 u16 16) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1018,(R (R Z4936 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1995,(R (R Z6416 u30 30) u94 94),Z1995,Z1995⟩,⟨(R u113 Z2719 113),(R (R Z7771 u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z263,Z3829,Z263,Z263⟩,⟨(R u88 (R u87 Z1234 87) 88),(R (R Z5037 u12 12) u76 76),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6910,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u88 Z2875 88)⟩,⟨⟨(R u88 Z395 88),(R (R Z4108 u12 12) u76 76),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R Z1516 u94 94),(R Z5185 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2324 109),(R (R (R Z7248 u30 30) u92 92) u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z758,(R (R Z4742 u12 12) u76 76),Z758,Z758⟩,⟨Z1859,(R Z5763 u96 96),Z1859,Z1859⟩,⟨(R u49 Z2523 49),(R (R Z7453 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3654,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1070 87),(R (R Z4958 u12 12) u76 76),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2049,(R Z6715 u16 16),Z2049,Z2049⟩,⟨Z2770,(R (R Z7788 u30 30) u94 94),Z2770,Z2770⟩⟩,⟨⟨Z296,Z3878,Z296,Z296⟩,⟨Z1287,(R Z5066 u78 78),Z1287,Z1287⟩,⟨Z2203,(R (R Z7002 u30 30) u94 94),Z2203,Z2203⟩,Z2916⟩,⟨⟨Z469,(R Z4188 u78 78),Z469,Z469⟩,⟨(R u91 Z1617 91),Z5299,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 Z2357 109),(R Z7302 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3186⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4764 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1882,Z5798,Z1882,Z1882⟩,⟨(R u113 Z2556 113),(R Z7485 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3397⟩⟩,⟨⟨⟨Z180,Z3712,Z180,Z180⟩,⟨(R u88 Z1122 88),(R (R Z4990 u12 12) u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z2065,Z6786,Z2065,Z2065⟩,⟨Z2789,(R Z7839 u64 64),Z2789,Z2789⟩⟩,⟨⟨Z333,Z4020,Z333,Z333⟩,⟨Z1341,(R (R Z5117 u78 78) u96 96),Z1341,Z1341⟩,⟨(R u107 Z2232 107),Z7076,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u107 Z551 107),Z4464,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1753,Z5437,Z1753,Z1753⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7364 u16 16) u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3237⟩,⟨⟨Z926,Z4868,Z926,Z926⟩,⟨Z1943,Z5865,Z1943,Z1943⟩,⟨Z2640,(R Z7556 u64 64),Z2640,Z2640⟩,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3493,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,Z4885,Z932,Z932⟩,⟨Z1956,Z6034,Z1956,Z1956⟩,⟨Z2651,(R (R Z7597 u30 30) u94 94),Z2651,Z2651⟩⟩,⟨⟨Z190,Z3756,Z190,Z190⟩,⟨Z1131,(R (R Z5006 u12 12) u76 76),Z1131,Z1131⟩,⟨Z2072,Z6802,Z2072,Z2072⟩,(R Z2813 u23 23)⟩,⟨⟨(R u87 Z342 87),(R (R (R Z4050 u12 12) u76 76) u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z5144 u78 78),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2242,(R (R Z7119 u30 30) u94 94),Z2242,Z2242⟩,(R u124 Z2985 124)⟩,⟨⟨Z618,Z4552,Z618,Z618⟩,⟨Z1769,Z5498,Z1769,Z1769⟩,⟨Z2480,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),Z2480,Z2480⟩,(R Z3260 u123 123)⟩⟩,⟨⟨⟨Z35,Z3531,Z35,Z35⟩,⟨Z991,(R (R Z4922 u12 12) u76 76),Z991,Z991⟩,⟨Z1984,(R Z6266 u16 16),Z1984,Z1984⟩,⟨Z2681,(R (R (R Z7704 u30 30) u64 64) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z239 65),Z3800,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1186 87),(R (R Z5024 u12 12) u76 76),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2091,Z6869,Z2091,Z2091⟩,(R Z2861 u64 64)⟩,⟨⟨(R u88 Z382 88),(R (R (R Z4084 u12 12) u76 76) u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1491 u30 30),(R Z5170 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2312 45),(R Z7180 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 (R (R Z3101 u92 92) u123 123) 124)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4702,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u107 Z1819 107),Z5739,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2510 113),(R (R Z7402 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1028 88),(R (R Z4944 u12 12) u76 76),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2020,(R (R Z6580 u30 30) u94 94),Z2020,Z2020⟩,⟨Z2747,(R (R Z7777 u30 30) u94 94),Z2747,Z2747⟩⟩,⟨⟨Z271,Z3843,Z271,Z271⟩,⟨(R u88 Z1246 88),(R (R Z5043 u12 12) u76 76),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6931 u16 16) u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2880⟩,⟨⟨Z401,(R (R Z4119 u12 12) u76 76),Z401,Z401⟩,⟨Z1576,Z5197,Z1576,Z1576⟩,⟨(R u45 Z2330 45),(R (R Z7260 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 Z3147 109)⟩,⟨⟨Z776,(R (R Z4747 u12 12) u76 76),Z776,Z776⟩,⟨Z1866,(R Z5772 u96 96),Z1866,Z1866⟩,⟨(R u49 Z2529 49),(R (R Z7458 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1082 87),(R (R Z4964 u12 12) u76 76),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2054,(R (R Z6739 u30 30) u94 94),Z2054,Z2054⟩,⟨Z2777,(R (R (R Z7793 u30 30) u64 64) u94 94),Z2777,Z2777⟩⟩,⟨⟨Z309,Z3884,Z309,Z309⟩,⟨Z1307,(R Z5081 u78 78),Z1307,Z1307⟩,⟨(R u43 Z2212 43),(R (R Z7007 u30 30) u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2946⟩,⟨⟨Z484,Z4224,Z484,Z484⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5372,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7315 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3205⟩,⟨⟨Z883,Z4795,Z883,Z883⟩,⟨Z1887,Z5830,Z1887,Z1887⟩,⟨(R u49 Z2579 49),(R Z7525 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3500,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R (R (R Z4908 u12 12) u76 76) u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1965,Z6086,Z1965,Z1965⟩,⟨(R u124 Z2659 124),(R (R Z7601 u30 30) u94 94),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z194,Z3761,Z194,Z194⟩,⟨Z1140,(R (R Z5011 u12 12) u76 76),Z1140,Z1140⟩,⟨Z2079,(R (R (R Z6839 u30 30) u92 92) u94 94),Z2079,Z2079⟩,(R u87 Z2822 87)⟩,⟨⟨Z348,(R (R Z4055 u12 12) u76 76),Z348,Z348⟩,⟨(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R Z5153 u78 78) u96 96),(R (R (R u91 Z1409 91) u92 92) u123 123),(R (R (R u91 Z1409 91) u92 92) u123 123)⟩,⟨(R u107 Z2269 107),(R (R Z7139 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2989⟩,⟨⟨(R u45 Z634 45),(R Z4562 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1774,Z5601,Z1774,Z1774⟩,⟨Z2484,(R Z7378 u16 16),Z2484,Z2484⟩,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3559,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z998,(R (R Z4928 u12 12) u76 76),Z998,Z998⟩,⟨Z1988,(R (R Z6314 u30 30) u94 94),Z1988,Z1988⟩,⟨(R u49 Z2693 49),(R (R (R Z7736 u30 30) u92 92) u94 94),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z250,Z3817,Z250,Z250⟩,⟨(R u87 Z1193 87),(R (R Z5029 u12 12) u76 76),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2095,(R Z6882 u64 64),Z2095,Z2095⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z386,(R (R Z4098 u12 12) u76 76),Z386,Z386⟩,⟨Z1506,(R Z5174 u78 78),Z1506,Z1506⟩,⟨(R u109 Z2316 109),(R (R Z7193 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4733 u12 12) u76 76) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1833,Z5749,Z1833,Z1833⟩,⟨(R u113 Z2515 113),(R (R Z7414 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,(R (R Z4948 u12 12) u76 76),Z1042,Z1042⟩,⟨Z2028,(R (R Z6594 u30 30) u94 94),Z2028,Z2028⟩,⟨Z2754,(R (R (R Z7781 u30 30) u64 64) u94 94),Z2754,Z2754⟩⟩,⟨⟨Z283,Z3866,Z283,Z283⟩,⟨(R Z1275 u27 27),(R (R Z5049 u12 12) u76 76),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2176,(R (R Z6950 u30 30) u94 94),Z2176,Z2176⟩,(R u88 Z2884 88)⟩,⟨⟨(R u65 Z437 65),(R Z4156 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1610 91),Z5236,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u45 Z2334 45),(R (R (R Z7264 u30 30) u64 64) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3158⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u96 96),(R Z4753 u78 78),(R (R (R Z826 u76 76) u78 78) u96 96),(R (R (R Z826 u76 76) u78 78) u96 96)⟩,⟨Z1873,(R Z5781 u96 96),Z1873,Z1873⟩,⟨(R u113 Z2549 113),(R Z7473 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3385⟩⟩,⟨⟨⟨Z160,Z3682,Z160,Z160⟩,⟨Z1101,(R (R Z4982 u12 12) u76 76),Z1101,Z1101⟩,⟨Z2058,(R Z6765 u16 16),Z2058,Z2058⟩,⟨Z2781,(R Z7802 u64 64),Z2781,Z2781⟩⟩,⟨⟨(R Z324 u23 23),(R (R Z3974 u12 12) u76 76),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1315,(R Z5087 u78 78),Z1315,Z1315⟩,⟨(R u43 Z2222 43),(R Z7026 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2965⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4248,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5378 u96 96),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7328 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3209 u94 94)⟩,⟨⟨Z906,Z4851,Z906,Z906⟩,⟨(R u45 Z1892 45),Z5853,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2605 113),(R (R Z7533 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3506,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z962 u23 23) u27 27),(R (R (R Z4913 u12 12) u76 76) u78 78),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1972,(R (R Z6198 u30 30) u94 94),Z1972,Z1972⟩,⟨(R u124 Z2665 124),(R (R (R Z7688 u30 30) u92 92) u94 94),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u1 Z206 1),Z3765,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R (R Z5015 u12 12) u76 76) u96 96),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2083,(R (R Z6850 u30 30) u94 94),Z2083,Z2083⟩,(R u87 Z2832 87)⟩,⟨⟨Z360,(R (R Z4071 u12 12) u76 76),Z360,Z360⟩,⟨Z1424,(R Z5159 u78 78),Z1424,Z1424⟩,⟨(R u124 (R u107 Z2274 107) 124),(R (R Z7143 u30 30) u94 94),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u109 Z660 109),Z4596,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1780,Z5627,Z1780,Z1780⟩,⟨(R u49 Z2491 49),(R Z7384 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3298⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1005,(R (R Z4932 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1992,(R (R Z6368 u30 30) u94 94),Z1992,Z1992⟩,⟨(R u113 Z2713 113),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z259,Z3825,Z259,Z259⟩,⟨(R u88 (R u87 Z1230 87) 88),(R (R Z5034 u12 12) u76 76),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z2099,Z6898,Z2099,Z2099⟩,Z2871⟩,⟨⟨Z392,(R (R Z4105 u12 12) u76 76),Z392,Z392⟩,⟨(R Z1513 u94 94),(R Z5181 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2321 109),(R (R Z7218 u30 30) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u45 Z3121 45)⟩,⟨⟨Z752,(R (R Z4738 u12 12) u76 76),Z752,Z752⟩,⟨Z1853,(R Z5757 u96 96),Z1853,Z1853⟩,⟨(R u113 Z2519 113),(R Z7447 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1065 u23 23),(R (R Z4955 u12 12) u76 76),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2046,(R Z6626 u64 64),Z2046,Z2046⟩,⟨Z2762,(R (R Z7785 u30 30) u94 94),Z2762,Z2762⟩⟩,⟨⟨Z292,Z3875,Z292,Z292⟩,⟨(R u91 Z1283 91),(R (R Z5056 u12 12) u76 76),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2195,(R (R (R Z6992 u30 30) u92 92) u94 94),Z2195,Z2195⟩,Z2893⟩,⟨⟨Z455,(R Z4172 u78 78),Z455,Z455⟩,⟨Z1614,Z5267,Z1614,Z1614⟩,⟨(R u45 Z2338 45),(R Z7293 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4760 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1878,Z5791,Z1878,Z1878⟩,⟨(R u113 Z2553 113),Z7479,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3393⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3707,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1117 u24 24) u30 30),(R (R Z4986 u12 12) u76 76),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨Z2062,(R Z6776 u16 16),Z2062,Z2062⟩,⟨Z2785,(R Z7831 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u87 Z329 87),Z3992,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1322,(R Z5097 u78 78),Z1322,Z1322⟩,⟨(R u107 Z2227 107),(R Z7062 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R Z2972 u60 60)⟩,⟨⟨(R Z510 u78 78),Z4344,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1731,Z5396,Z1731,Z1731⟩,⟨Z2435,(R (R Z7360 u16 16) u92 92),Z2435,Z2435⟩,(R Z3234 u64 64)⟩,⟨⟨Z921,(R Z4861 u96 96),Z921,Z921⟩,⟨(R u109 Z1925 109),Z5859,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2626 u123 123),(R (R Z7537 u30 30) u94 94),(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3522,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 (R u87 Z979 87) 91),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1979,(R Z6234 u16 16),Z1979,Z1979⟩,⟨(R u124 Z2671 124),(R (R Z7700 u30 30) u94 94),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R (R Z5020 u12 12) u76 76) u96 96),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z2087,(R (R Z6854 u30 30) u94 94),Z2087,Z2087⟩,Z2841⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4079 u12 12) u76 76),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1466,(R Z5165 u78 78),Z1466,Z1466⟩,⟨(R u45 Z2301 45),(R Z7162 u64 64),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u124 Z3092 124)⟩,⟨⟨Z676,Z4636,Z676,Z676⟩,⟨(R u43 Z1789 43),(R Z5712 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2506 113),(R Z7392 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u124 Z3307 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1021 88),(R (R Z4937 u12 12) u76 76),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1996,(R (R (R Z6534 u30 30) u92 92) u94 94),Z1996,Z1996⟩,⟨(R u113 Z2725 113),(R (R Z7772 u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z267,Z3830,Z267,Z267⟩,⟨(R u88 (R u87 Z1237 87) 88),(R (R Z5038 u12 12) u76 76),(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6916 u64 64),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u88 Z2876 88)⟩,⟨⟨(R u88 Z396 88),(R (R Z4114 u12 12) u76 76),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1517 u94 94),(R Z5186 u78 78),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2325 109),(R (R Z7256 u64 64) u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z772,(R (R Z4743 u12 12) u76 76),Z772,Z772⟩,⟨Z1860,(R Z5764 u96 96),Z1860,Z1860⟩,⟨(R u49 Z2525 49),(R (R Z7454 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3658,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1071 87),(R (R Z4959 u12 12) u76 76),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2050,(R (R Z6722 u30 30) u94 94),Z2050,Z2050⟩,⟨Z2771,(R (R Z7789 u30 30) u94 94),Z2771,Z2771⟩⟩,⟨⟨(R Z297 u78 78),Z3879,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u91 Z1292 91),(R Z5068 u78 78),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2204,(R (R Z7003 u30 30) u94 94),Z2204,Z2204⟩,(R u113 Z2924 113)⟩,⟨⟨Z477,Z4196,Z477,Z477⟩,⟨(R u87 Z1618 87),Z5301,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2358 109),(R Z7303 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3189⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4767 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1883,Z5807,Z1883,Z1883⟩,⟨(R u113 Z2557 113),(R Z7488 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3399⟩⟩,⟨⟨⟨Z183,Z3713,Z183,Z183⟩,⟨(R u88 Z1124 88),(R (R (R Z5002 u12 12) u76 76) u96 96),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2066,Z6788,Z2066,Z2066⟩,⟨Z2792,(R Z7841 u64 64),Z2792,Z2792⟩⟩,⟨⟨(R u87 Z334 87),Z4036,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1342,(R Z5140 u78 78),Z1342,Z1342⟩,⟨(R u107 Z2234 107),(R Z7081 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2978⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4524,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1754,Z5456,Z1754,Z1754⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7365 u16 16) u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3239⟩,⟨⟨Z927,Z4869,Z927,Z927⟩,⟨Z1947,(R Z5966 u16 16),Z1947,Z1947⟩,⟨Z2641,Z7557,Z2641,Z2641⟩,Z3467⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35089 ok35089)
