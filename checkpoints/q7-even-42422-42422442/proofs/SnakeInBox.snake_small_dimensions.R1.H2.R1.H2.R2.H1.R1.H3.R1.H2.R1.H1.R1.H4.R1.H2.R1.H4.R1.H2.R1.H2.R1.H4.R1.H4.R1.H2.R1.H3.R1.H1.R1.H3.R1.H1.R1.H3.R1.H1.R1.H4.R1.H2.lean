import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s34163 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 57349) (lf 57349)) (node (lf 31339370061861) (lf 1008916274136809500) (lf 31339370061861) (lf 31339370061861)) (node (lf 59928820162629) (lf 140752454991910) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282160193960349040712) (lf 129754720993336) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 110511187370119) (lf 3285391) (lf 110511187370119) (lf 110511187370119)) (node (lf 92487031319405306755432466) (lf 9371954882630858309662) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 132506252353743) (lf 130851011411976) (lf 132506252353743) (lf 132506252353743)) (lf 132507192058063)) (node (node (lf 12013707411) (lf 1080969471201902627) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 139650057355316) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973286937) (lf 9002812830075578630164) (lf 5973286937) (lf 5973286937)) (lf 9298262528114529304756)) (node (node (lf 12550660251) (lf 7822284261949826400280) (lf 12550660251) (lf 12550660251)) (node (lf 97926681115943859833552900) (lf 8265069198701746569292) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17248821469) (lf 1153035864956862502) (lf 17248821469) (lf 17248821469)) (lf 141304358772929))) (node (node (node (lf 1597587) (lf 3227973) (lf 1597587) (lf 1597587)) (node (lf 101716168319113) (lf 1144027563506122780) (lf 101716168319113) (lf 101716168319113)) (node (lf 121510062301325) (lf 12751364158) (lf 121510062301325) (lf 121510062301325)) (node (lf 1080992019110232232) (lf 17181425726) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10403029131) (lf 3441021) (lf 10403029131) (lf 10403029131)) (node (lf 31339638464533) (lf 7600923341861002149928) (lf 31339638464533) (lf 31339638464533)) (node (lf 679955) (lf 91268860657676) (lf 679955) (lf 679955)) (lf 62129856716849)) (node (node (lf 117108257235091) (lf 1144030866671910996) (lf 117108257235091) (lf 117108257235091)) (node (lf 9224227823600260169882) (lf 9371954898024021098554) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007643) (lf 747687701318516772) (lf 1007643) (lf 1007643)) (lf 16980599019)) (node (node (lf 8191210140077751713934) (lf 9371900836136794882072) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 98531217785703672605851654) (lf 139652204838996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892547) (lf 11945787440) (lf 1892547) (lf 1892547)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 3342673) (lf 13221568645) (lf 13221568645)) (node (lf 3288686605) (lf 7084306415907579953182) (lf 3288686605) (lf 3288686605)) (node (lf 61028197523471) (lf 15973736558) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722662989) (lf 17181802604) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 43432789794827) (lf 116553869975580) (lf 43432789794827) (lf 43432789794827)) (node (lf 1098979476296319140) (lf 8265069178910537269288) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002018649834406036) (lf 134149814779916) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1153054011731837160)) (node (node (lf 10268893331) (lf 1008889885857382424) (lf 10268893331) (lf 10268893331)) (node (lf 17114341567) (lf 112163071557696) (lf 17114341567) (lf 17114341567)) (node (lf 1810525) (lf 9002812838871671652388) (lf 1810525) (lf 1810525)) (lf 139105067245805)) (node (node (lf 1351843) (lf 837761893560287260) (lf 1351843) (lf 1351843)) (node (lf 57730333810761) (lf 140752454746120) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315693605) (lf 1044939574134423600) (lf 7315693605) (lf 7315693605)) (lf 3408153))) (node (node (node (lf 13355786375) (lf 3440993) (lf 13355786375) (lf 13355786375)) (node (lf 12819161231) (lf 9371783745845017919518) (lf 12819161231) (lf 12819161231)) (node (lf 62127843434569) (lf 1153011673687425032) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080994218402152652) (lf 9003056057440805912656) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10671480967) (lf 837761900606865448) (lf 10671480967) (lf 10671480967)) (node (lf 3825639449) (lf 8265006135112823734324) (lf 3825639449) (lf 3825639449)) (node (lf 1728711) (lf 8707601874500905631764) (lf 1728711) (lf 1728711)) (lf 68727329169461)) (node (node (lf 10268876937) (lf 6862999526919656341528) (lf 10268876937) (lf 10268876937)) (node (lf 141300197744825) (lf 131954281152576) (lf 141300197744825) (lf 141300197744825)) (node (lf 16980353229) (lf 93469628776486) (lf 16980353229) (lf 16980353229)) (lf 115457101795695841518534718)) (node (node (lf 11342766215) (lf 927843783054671900) (lf 11342766215) (lf 11342766215)) (node (lf 8560226109437932765320) (lf 14966489108) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 140753058463792) (lf 7449944167) (lf 7449944167)) (lf 3309861)))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 1138821) (lf 1138821)) (node (lf 57728185999397) (lf 1144024264971190300) (lf 57728185999397) (lf 57728185999397)) (node (lf 100344827939109294114947140) (lf 122607894986800) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282160193960214593576) (lf 1153025970560024632) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 13490004101) (lf 3506545) (lf 13490004101) (lf 13490004101)) (node (lf 837768498751226002) (lf 7527082322370501181480) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 132505178579145) (lf 1153055654153191432) (lf 132505178579145) (lf 132505178579145)) (lf 16175194319)) (node (node (lf 1220629) (lf 13087801408) (lf 1220629) (lf 1220629)) (node (lf 105015911276715) (lf 8265006138411358617658) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272265) (lf 1153022669609173012) (lf 15101272265) (lf 15101272265)) (lf 17114783987)) (node (node (lf 1279038238836817932) (lf 9298023787849274884120) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377215173) (lf 123158993305676) (lf 125908377215173) (lf 125908377215173)) (node (lf 9445746397716005191888) (lf 9002812842170206535722) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 141303419248833))) (node (node (node (lf 1409359877) (lf 3342663) (lf 1409359877) (lf 1409359877)) (node (lf 828755251310133384) (lf 1135023662652096540) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 130305886822541) (lf 14161576004) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960491) (lf 130855037943876) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476787339) (lf 3383707) (lf 11476787339) (lf 11476787339)) (node (lf 11363716797751741530132) (lf 105564391079976) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1728659) (lf 140746883989516) (lf 1728659) (lf 1728659)) (lf 62129454063665)) (node (node (lf 117110136316053) (lf 16912769148) (lf 117110136316053) (lf 117110136316053)) (node (lf 69823350956091) (lf 139650460008506) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810635) (lf 8707610890496253411364) (lf 1810635) (lf 1810635)) (lf 17114816699)) (node (node (lf 1581215) (lf 139648178307096) (lf 1581215) (lf 1581215)) (node (lf 15503843527) (lf 138553498501216) (lf 15503843527) (lf 15503843527)) (node (lf 1925283) (lf 1044936275599491120) (lf 1925283) (lf 1925283)) (lf 3293449))) (node (node (node (lf 11074183301) (lf 3473749) (lf 11074183301) (lf 11074183301)) (node (lf 7315218445) (lf 92369580261406) (lf 7315218445) (lf 7315218445)) (node (lf 100949364644900102929432590) (lf 2097363) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389501029) (lf 8707800055974254477374) (lf 8389501029) (lf 8389501029))) (node (node (lf 1216014782356905994) (lf 286748) (lf 1216014782356905994) (lf 1216014782356905994)) (node (lf 1098979476296204436) (lf 116559507521576) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 974937) (lf 93468018163726) (lf 974937) (lf 974937)) (lf 1153054011597586640)) (node (node (lf 10671546503) (lf 6641539518842936737816) (lf 10671546503) (lf 10671546503)) (node (lf 140200551866527) (lf 8855365002464456196160) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321693) (lf 9002839860469435924516) (lf 6510321693) (lf 6510321693)) (lf 139104664527069)) (node (node (lf 1351717) (lf 1008898681950502940) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 1004392886252634124) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 1044942872669356080) (lf 15906709733) (lf 15906709733)) (lf 3391773))) (node (node (node (lf 7305658333200028598407) (lf 3539297) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130854635782310) (lf 7822284265248361283614) (lf 130854635782310) (lf 130854635782310)) (node (lf 62128917192781) (lf 1153012773199069192) (lf 62128917192781) (lf 62128917192781)) (node (lf 1957999) (lf 1153052360450097232) (lf 1957999) (lf 1957999))) (node (node (lf 1171597) (lf 1008913530995081268) (lf 1171597) (lf 1171597)) (node (lf 35737953542169) (lf 109963242962996) (lf 35737953542169) (lf 35737953542169)) (node (lf 2023647) (lf 93468420816916) (lf 2023647) (lf 2023647)) (lf 13724936101521842143284)) (node (node (lf 12416393353) (lf 8264952076524132401176) (lf 12416393353) (lf 12416393353)) (node (lf 1597507) (lf 139650862661696) (lf 1597507) (lf 1597507)) (node (lf 1040479) (lf 140748628820006) (lf 1040479) (lf 1040479)) (lf 141304358953199)) (node (node (lf 1035920284480454790) (lf 1135009369000722460) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 1004403882979688484) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 140753863868464) (lf 6912794663) (lf 6912794663)) (lf 3227943)))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 1138823) (lf 1138823)) (node (lf 57727649128457) (lf 1080976068271767580) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323595) (lf 122609505796144) (lf 130306155323595) (lf 130306155323595)) (node (lf 132506789388489) (lf 8707908139066776682552) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13490135177) (lf 3342709) (lf 13490135177) (lf 13490135177)) (node (lf 1089973376418857106) (lf 7084387486198430908456) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16174948557) (lf 81373255860236) (lf 16174948557) (lf 16174948557)) (lf 17114718415)) (node (node (lf 29139004497941) (lf 13423370312) (lf 29139004497941) (lf 29139004497941)) (node (lf 138001528610987) (lf 9371810782835944980538) (lf 138001528610987) (lf 138001528610987)) (node (lf 761931) (lf 130851816718356) (lf 761931) (lf 761931)) (lf 8523849851)) (node (node (lf 1279072873654419468) (lf 8265060162915189489688) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 125908377182341) (lf 139651667968076) (lf 125908377182341) (lf 125908377182341)) (node (lf 106994141370981130044981282) (lf 107763548586026) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1157564758318907584))) (node (node (node (lf 2483134469) (lf 3391821) (lf 2483134469) (lf 2483134469)) (node (lf 1044936279962452104) (lf 1135030259721961500) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 8707800064226900869260) (lf 14966980688) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726059) (lf 130855843250256) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 3539327) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 7822320299542938452008) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632900) (lf 101164465455116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141303419363565)) (node (node (lf 954862087250813074) (lf 1144052856904466556) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228341791) (lf 7822320312737077985344) (lf 4228341791) (lf 4228341791)) (node (lf 2056415) (lf 11006246948) (lf 2056415) (lf 2056415)) (lf 2072701)) (node (node (lf 1843353) (lf 900806791724777500) (lf 1843353) (lf 1843353)) (node (lf 57729259987013) (lf 139654889193596) (lf 57729259987013) (lf 57729259987013)) (node (lf 8929278100447367282850) (lf 12751192112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244301))) (node (node (node (lf 1006706695) (lf 3424599) (lf 1006706695) (lf 1006706695)) (node (lf 7315169293) (lf 8264952079822667284510) (lf 7315169293) (lf 7315169293)) (node (lf 8781650092566125297806) (lf 140753059438696) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057873101) (lf 8781713133058793504830) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13892706443) (lf 138551552344092) (lf 13892706443) (lf 13892706443)) (node (lf 4228325399) (lf 131952670539816) (lf 4228325399) (lf 4228325399)) (node (lf 974919) (lf 114358739402766) (lf 974919) (lf 974919)) (lf 16846332147)) (node (node (lf 10330428896601853558792) (lf 8855148807692109463576) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738356228145) (lf 8265096213702441074752) (lf 35738356228145) (lf 35738356228145)) (node (lf 8389369933) (lf 114360215797796) (lf 8389369933) (lf 8389369933)) (lf 1153060609606910172)) (node (node (lf 125906229436549) (lf 1144006672784883740) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107132035269) (lf 14161117196) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 1044949469739221040) (lf 16443613413) (lf 16443613413)) (lf 3522845))) (node (node (node (lf 9740205143286557491204) (lf 3342691) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4362477609) (lf 109961766567966) (lf 4362477609) (lf 4362477609)) (node (lf 12396716473473078771784) (lf 140746615554056) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 13503584177088541573222) (lf 1153055660998295662) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1712271) (lf 13087703092) (lf 1712271) (lf 1712271)) (node (lf 101716973658265) (lf 113261777895476) (lf 101716973658265) (lf 101716973658265)) (node (lf 2023575) (lf 9932505108) (lf 2023575) (lf 2023575)) (lf 139104664461525)) (node (node (lf 1269787) (lf 7379535382582227583000) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 8265069196502723313736) (lf 1630403) (lf 1630403)) (node (lf 2089183) (lf 8707691956389057855526) (lf 2089183) (lf 2089183)) (lf 9445881521099197104318)) (node (node (lf 22542605918217) (lf 954868679756480540) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980235) (lf 1004417077119418404) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 104465550524466) (lf 15638257831) (lf 15638257831)) (lf 3309867)))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 1204363) (lf 1204363)) (node (lf 128104447402149) (lf 1008919572671741980) (lf 128104447402149) (lf 128104447402149)) (node (lf 130305886871693) (lf 14966734898) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080992019110461640) (lf 114361960628286) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1138699) (lf 3219847) (lf 1138699) (lf 1138699)) (node (lf 64325255864371) (lf 8855274917277769089064) (lf 64325255864371) (lf 64325255864371)) (node (lf 16175079633) (lf 90169349013516) (lf 16175079633) (lf 16175079633)) (lf 62129856946257)) (node (node (lf 46732801187861) (lf 1144027568137027662) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004372998078634) (lf 113262180548666) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1007699) (lf 8707800032884510294036) (lf 1007699) (lf 1007699)) (lf 8523833451)) (node (node (lf 10551960982613777367054) (lf 8265096191712208519192) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670170696942895236) (lf 123159530176596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 130853293113386) (lf 1876163) (lf 1876163)) (lf 3252619))) (node (node (node (lf 4630814725) (lf 3359055) (lf 4630814725) (lf 4630814725)) (node (lf 15772115115) (lf 16912449564) (lf 15772115115) (lf 15772115115)) (node (lf 1695823) (lf 15839420524) (lf 1695823) (lf 1695823)) (node (lf 16846250155) (lf 130857453863016) (lf 16846250155) (lf 16846250155))) (node (node (lf 13758472331) (lf 107212987154460) (lf 13758472331) (lf 13758472331)) (node (lf 134702591025317) (lf 9371846801737359360040) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705007206549) (lf 114358605185036) (lf 134705007206549) (lf 134705007206549)) (lf 141303419347177)) (node (node (lf 2080579607) (lf 864774695634042904) (lf 2080579607) (lf 2080579607)) (node (lf 12953575611) (lf 9298059838636526469184) (lf 12953575611) (lf 12953575611)) (node (lf 2056395) (lf 1071946878650023972) (lf 2056395) (lf 2056395)) (lf 14020088513050675347548)) (node (node (lf 303139) (lf 1008893184392282140) (lf 303139) (lf 303139)) (node (lf 57729796874309) (lf 14161084424) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258181) (lf 15838576688) (lf 7047258181) (lf 7047258181)) (lf 3326223))) (node (node (node (lf 4765048839) (lf 3539291) (lf 4765048839) (lf 4765048839)) (node (lf 16040419495) (lf 7084387480700872769566) (lf 16040419495) (lf 16040419495)) (node (lf 44535523156041) (lf 738665108900970504) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104396091597) (lf 9003074065242245660740) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1302671) (lf 10603487262) (lf 1302671) (lf 1302671)) (node (lf 11437512784544570589206) (lf 8264979113515059462196) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1827033) (lf 6567779561946705330196) (lf 1827033) (lf 1827033)) (lf 16846315699)) (node (node (lf 10330573028832560971784) (lf 6862945483724127797272) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 175926223028272) (lf 8855446067257749012544) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305037) (lf 134151425392676) (lf 15101305037) (lf 15101305037)) (lf 14093884496544902529118)) (node (node (lf 8412526037914533249156) (lf 12080021532) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128107668971721) (lf 14161133582) (lf 128107668971721) (lf 128107668971721)) (node (lf 16443547813) (lf 140751447654448) (lf 16443547813) (lf 16443547813)) (lf 3490079))) (node (node (node (lf 9740205152083657170948) (lf 3309929) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1369155863667154984) (lf 116558836432926) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 14027448525) (lf 107761266884616) (lf 14027448525) (lf 14027448525)) (lf 140203907735787)) (node (node (lf 1712265) (lf 12482797626) (lf 1712265) (lf 1712265)) (node (lf 101716906541208) (lf 9298167918430513791028) (lf 101716906541208) (lf 101716906541208)) (node (lf 5973385289) (lf 140747420860436) (lf 5973385289) (lf 5973385289)) (lf 1135041812513980628)) (node (node (lf 2080595979) (lf 102264782405656) (lf 2080595979) (lf 2080595979)) (node (lf 55530505183301) (lf 123158724870216) (lf 55530505183301) (lf 55530505183301)) (node (lf 12986944728738600517712) (lf 127554489745446) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304359002337)) (node (node (lf 57727649128487) (lf 1144019866924613660) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 122606686961702) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 9003074055346641010738) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244337))))) (node (node (node (node (node (lf 90119) (lf 3408183) (lf 90119) (lf 90119)) (node (lf 26940786647049) (lf 1080973869248479260) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 122606955397162) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282160193960349040680) (lf 134152767569976) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 110512261111943) (lf 3342703) (lf 110512261111943) (lf 110512261111943)) (node (lf 102816485367955) (lf 131951999451166) (lf 102816485367955) (lf 102816485367955)) (node (lf 15101206735) (lf 17180983304) (lf 15101206735) (lf 15101206735)) (lf 16175194343)) (node (node (lf 10403111059) (lf 1080969471201927232) (lf 10403111059) (lf 10403111059)) (node (lf 11585104751532957909018) (lf 9372080995515052818484) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101272277) (lf 101165002326036) (lf 15101272277) (lf 15101272277)) (lf 1135041811574325428)) (node (node (lf 12550627475) (lf 8265006119719660945432) (lf 12550627475) (lf 12550627475)) (node (lf 117111747322053) (lf 8855365009061525962828) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101272273) (lf 11408900138) (lf 15101272273) (lf 15101272273)) (lf 141304224686305))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160357) (lf 1008922871206674460) (lf 128105521160357) (lf 128105521160357)) (node (lf 130306155323533) (lf 14161526846) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080992018976014504) (lf 114362363281476) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 11476770955) (lf 3506557) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864357) (lf 7822284270745919422504) (lf 64325255864357) (lf 64325255864357)) (node (lf 1745107) (lf 93467883945996) (lf 1745107) (lf 1745107)) (lf 62129722695761)) (node (node (lf 117110136283283) (lf 15033720928) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564735) (lf 131953878499386) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 6789149506826970382372) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16980598971)) (node (node (lf 1302681) (lf 123155503644696) (lf 1302681) (lf 1302681)) (node (lf 13893181639) (lf 9372081013107238862932) (lf 13893181639) (lf 13893181639)) (node (lf 1892515) (lf 1098976173398310960) (lf 1892515) (lf 1892515)) (lf 3178761))) (node (node (node (lf 10000375941) (lf 3375445) (lf 10000375941) (lf 10000375941)) (node (lf 7315267627) (lf 7379454321087469649950) (lf 7315267627) (lf 7315267627)) (node (lf 100949364644900102929465414) (lf 16376291444) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727060930637) (lf 17181818990) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43432789794823) (lf 116553870237724) (lf 43432789794823) (lf 43432789794823)) (node (lf 1098979476296319124) (lf 8855364989270316662824) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9002984002601856041108) (lf 17181016076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1085498367919587536)) (node (node (lf 10671562903) (lf 10200776728) (lf 10671562903) (lf 10671562903)) (node (lf 140200686117023) (lf 9298077853035035983936) (lf 140200686117023) (lf 140200686117023)) (node (lf 6510321749) (lf 101166076067876) (lf 6510321749) (lf 6510321749)) (lf 141304224719085)) (node (node (lf 1368227) (lf 900812289282998300) (lf 1368227) (lf 1368227)) (node (lf 57729796874249) (lf 1004380791624548364) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564549) (lf 1062953972912341040) (lf 7852564549) (lf 7852564549)) (lf 3424537))) (node (node (node (lf 11208351879) (lf 3473761) (lf 11208351879) (lf 11208351879)) (node (lf 16040583335) (lf 7379562407478526738462) (lf 16040583335) (lf 16040583335)) (node (lf 62128917192783) (lf 747672308155727880) (lf 62128917192783) (lf 62128917192783)) (node (lf 1135039063399416012) (lf 1153049061915164752) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 13892706439) (lf 878304193193394216) (lf 13892706439) (lf 13892706439)) (node (lf 4362543145) (lf 105565196386356) (lf 4362543145) (lf 4362543145)) (node (lf 2023635) (lf 9002749779680795328532) (lf 2023635) (lf 2023635)) (lf 13724936101522781798452)) (node (node (lf 12416393365) (lf 7084360455804573614104) (lf 12416393365) (lf 12416393365)) (node (lf 17248559295) (lf 9298239982621621616704) (lf 17248559295) (lf 17248559295)) (node (lf 1135030266232471756) (lf 828753594659766310) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 141304358985975)) (node (node (lf 15503532199) (lf 954865381221548060) (lf 15503532199) (lf 15503532199)) (node (lf 8560262138234951729288) (lf 1004393987374891044) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 1071986461069115440) (lf 7047274535) (lf 7047274535)) (lf 3326245)))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1204357) (lf 1204357)) (node (lf 57727112224777) (lf 927853678659469340) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827885064449117683724) (lf 1728560) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789404873) (lf 1153029269094957112) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 92919001325701) (lf 3178869) (lf 92919001325701) (lf 92919001325701)) (node (lf 1089973376486105250) (lf 7822230227550390878248) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 14027432137) (lf 6051198665889813790732) (lf 14027432137) (lf 14027432137)) (lf 17114718443)) (node (node (lf 15944596496403) (lf 1144021520621748288) (lf 15944596496403) (lf 15944596496403)) (node (lf 105015911276699) (lf 8855301948771138011194) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272217) (lf 104463537258516) (lf 15101272217) (lf 15101272217)) (lf 17114783975)) (node (node (lf 10478164980977407000588) (lf 9371810764144247308312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 117111478853765) (lf 9298167931624653324364) (lf 117111478853765) (lf 117111478853765)) (node (lf 843877) (lf 101166478721066) (lf 843877) (lf 843877)) (lf 1157564759124345056))) (node (node (node (lf 2483101701) (lf 3408201) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962468516) (lf 1144030862041055260) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130306960629901) (lf 14966882372) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040960235) (lf 17181474884) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476885643) (lf 3408255) (lf 11476885643) (lf 11476885643)) (node (lf 101716973740197) (lf 9371810772940340330536) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 6789203536828359393292) (lf 1744981) (lf 1744981)) (lf 13577312605488510795824)) (node (node (lf 117110136283269) (lf 16913031292) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362592287) (lf 9372080998813587701818) (lf 4362592287) (lf 4362592287)) (node (lf 2056413) (lf 1153012775078117412) (lf 2056413) (lf 2056413)) (lf 16846315707)) (node (node (lf 1843359) (lf 756691601501437980) (lf 1843359) (lf 1843359)) (node (lf 13893165191) (lf 139653010145376) (lf 13893165191) (lf 13893165191)) (node (lf 1990851) (lf 1062950674377408560) (lf 1990851) (lf 1990851)) (lf 3326217))) (node (node (node (lf 13221666949) (lf 3490133) (lf 13221666949) (lf 13221666949)) (node (lf 3288637453) (lf 6862999530218191224862) (lf 3288637453) (lf 3288637453)) (node (lf 131405666967695) (lf 2097375) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389501005) (lf 8707908142365311565886) (lf 8389501005) (lf 8389501005))) (node (node (lf 1216014782356905990) (lf 1335324) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 4228325427) (lf 123156577386536) (lf 4228325427) (lf 4228325427)) (node (lf 729111) (lf 9529851918) (lf 729111) (lf 729111)) (lf 1990771)) (node (node (lf 711652314142883974) (lf 7084261376612771282968) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 17114325151) (lf 113262583201856) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 1153022670682914852) (lf 6241820749) (lf 6241820749)) (lf 9445872513900345131228)) (node (node (lf 88255274414891845003001860) (lf 1080956277062172700) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 110514274869385) (lf 1004396184787566604) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 1062957271447273520) (lf 16443580645) (lf 16443580645)) (lf 3440925))) (node (node (node (lf 1122313) (lf 3162467) (lf 1122313) (lf 1122313)) (node (lf 130853293572238) (lf 8265006123018195828766) (lf 130853293572238) (lf 130853293572238)) (node (lf 62128917192777) (lf 828737101985349640) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856929871) (lf 8781713156148537688168) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14026924173) (lf 12080021539) (lf 14026924173) (lf 14026924173)) (node (lf 35737953443865) (lf 112162266251316) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826967) (lf 9002776801278559600660) (lf 1826967) (lf 1826967)) (lf 139104664576213)) (node (node (lf 14563877001) (lf 98966247473176) (lf 14563877001) (lf 14563877001)) (node (lf 565315) (lf 7600977402648716738632) (lf 565315) (lf 565315)) (node (lf 778271) (lf 97867675353126) (lf 778271) (lf 778271)) (lf 141304358887615)) (node (node (lf 1384489) (lf 1144016568389681180) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 14161313828) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 101167015591986) (lf 16040927463) (lf 16040927463)) (lf 3309863)))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1204359) (lf 1204359)) (node (lf 57728185999369) (lf 13690830876) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912724082829) (lf 127558314950704) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789388457) (lf 9003074058645175894072) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13490266249) (lf 3252619) (lf 13490266249) (lf 13490266249)) (node (lf 1482805) (lf 7527109343968265453608) (lf 1482805) (lf 1482805)) (node (lf 132506252353737) (lf 7231790286609372577804) (lf 132506252353737) (lf 132506252353737)) (lf 9372026984762366017742)) (node (node (lf 46731190542357) (lf 927853686511222860) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816351084699) (lf 109963645616186) (lf 102816351084699) (lf 102816351084699)) (node (lf 1007709) (lf 134150351650836) (lf 1007709) (lf 1007709)) (lf 8389615731)) (node (node (lf 1302559) (lf 112160387203096) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 116562057658446) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 114360618450986) (lf 1892581) (lf 1892581)) (lf 1157563658807279808))) (node (node (node (lf 4630618117) (lf 3457357) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 1144037459110920220) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132620) (lf 15570985064) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846282987) (lf 134154378182736) (lf 16846282987) (lf 16846282987))) (node (node (lf 5167489029) (lf 1597475) (lf 5167489029) (lf 5167489029)) (node (lf 134702322573477) (lf 8265042157312772997160) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762089264516544363790356) (lf 9002839847275296391180) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 132507192107217)) (node (node (lf 954862087049461892) (lf 756688302966538264) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523341883) (lf 8265042170506912530496) (lf 8523341883) (lf 8523341883)) (node (lf 1826971) (lf 882795691481890852) (lf 1826971) (lf 1826971)) (lf 1711436586065756268)) (node (node (lf 15101075609) (lf 918821190502694940) (lf 15101075609) (lf 15101075609)) (node (lf 40136939708425) (lf 1004392885984198664) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 13153894448) (lf 1876069) (lf 1876069)) (lf 3162383))) (node (node (node (lf 2617319431) (lf 3359067) (lf 2617319431) (lf 2617319431)) (node (lf 1351139264657915916) (lf 98966650126366) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 8781650092566125265038) (lf 1099008066416705644) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104127639757) (lf 1153035866970128452) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10671480967) (lf 139651063988252) (lf 10671480967) (lf 10671480967)) (node (lf 7986470969) (lf 9372026945722454507560) (lf 7986470969) (lf 7986470969)) (node (lf 974871) (lf 127552879132686) (lf 974871) (lf 974871)) (lf 16443662515)) (node (node (lf 10330573011789929414664) (lf 86871619387416) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1441187619047669808) (lf 116561118134336) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241755165) (lf 127554355527716) (lf 6241755165) (lf 6241755165)) (lf 1139548161054703836)) (node (node (lf 810740302977712260) (lf 864790088797028380) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 114912455598217) (lf 14966423564) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676933) (lf 1062963868517138480) (lf 15906676933) (lf 15906676933)) (lf 3359007))) (node (node (node (lf 9740205152082650513412) (lf 3178857) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7583703081) (lf 7822338308443889827870) (lf 7583703081) (lf 7583703081)) (node (lf 114912858317001) (lf 101164197019656) (lf 114912858317001) (lf 114912858317001)) (lf 13503521126143666995278)) (node (node (lf 1155209) (lf 864793393975787578) (lf 1155209) (lf 1155209)) (node (lf 106115288604825) (lf 116560312827956) (lf 106115288604825) (lf 106115288604825)) (node (lf 9076798002143725928598) (lf 1044916484390125588) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 139104664461493)) (node (node (lf 2080612379) (lf 7527109335172172431384) (lf 2080612379) (lf 2080612379)) (node (lf 1663171) (lf 8855365006862502707272) (lf 1663171) (lf 1663171)) (node (lf 1826975) (lf 1153022670817132582) (lf 1826975) (lf 1826975)) (lf 9445881518900173848766)) (node (node (lf 57727112241189) (lf 1008911876090232860) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772278987) (lf 1044957720103157796) (lf 15772278987) (lf 15772278987)) (node (lf 16040911015) (lf 129754318340146) (lf 16040911015) (lf 16040911015)) (lf 3375405)))) (node (node (node (node (lf 1335435) (lf 3547567) (lf 1335435) (lf 1335435)) (node (lf 101716168335497) (lf 1080977167783411740) (lf 101716168335497) (lf 101716168335497)) (node (lf 130306155323589) (lf 14161477688) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080992019110461608) (lf 129755123646526) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1006739467) (lf 3375485) (lf 1006739467) (lf 1006739467)) (node (lf 29140480991253) (lf 102265856147496) (lf 29140480991253) (lf 29140480991253)) (node (lf 8855446076609906966728) (lf 7231862344203410636812) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 62129856946225)) (node (node (lf 83417800140907063963435012) (lf 14228414548) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126004372998078618) (lf 116560715481146) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 679963) (lf 8707908119275567382548) (lf 679963) (lf 679963)) (lf 8523833403)) (node (node (lf 10671579279) (lf 8855392002071987912728) (lf 10671579279) (lf 10671579279)) (node (lf 8412670172895966150788) (lf 131955623329876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 134151828045866) (lf 1876131) (lf 1876131)) (lf 3293443))) (node (node (node (lf 9463472261) (lf 3457359) (lf 9463472261) (lf 9463472261)) (node (lf 15771984011) (lf 17046683676) (lf 15771984011) (lf 15771984011)) (node (lf 44535523139599) (lf 15838576735) (lf 44535523139599) (lf 44535523139599)) (node (lf 15772246187) (lf 17181769832) (lf 15772246187) (lf 15772246187))) (node (node (lf 13758472325) (lf 92369915805724) (lf 13758472325) (lf 13758472325)) (node (lf 134702591025301) (lf 7600977385056530694184) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 127552744914956) (lf 134704470204565) (lf 134704470204565)) (lf 132507057856721)) (node (node (lf 1677910023) (lf 900803493189877784) (lf 1677910023) (lf 1677910023)) (node (lf 106115691405471) (lf 7600977398250670227520) (lf 106115691405471) (lf 106115691405471)) (node (lf 1663131) (lf 140748494602276) (lf 1663131) (lf 1663131)) (lf 1711436585663037532)) (node (node (lf 319523) (lf 1080950779503951900) (lf 319523) (lf 319523)) (node (lf 44535120437257) (lf 14966390792) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047258149) (lf 15972810800) (lf 7047258149) (lf 7047258149)) (lf 3178773))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 12819193999) (lf 8264979101420431556638) (lf 12819193999) (lf 12819193999)) (node (lf 53331750412365) (lf 90169080578056) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590605) (lf 1153052359644790852) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13892837519) (lf 10940039198) (lf 13892837519) (lf 13892837519)) (node (lf 11437512784544167936022) (lf 102266661453876) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1777863) (lf 6789140490831622602772) (lf 1777863) (lf 1777863)) (lf 9224480056519836713138)) (node (node (lf 10268893333) (lf 7379454317788934766616) (lf 10268893333) (lf 10268893333)) (node (lf 1441187619047669808) (lf 123158187999296) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16980386013) (lf 17181212708) (lf 16980386013) (lf 16980386013)) (lf 14093884496544902398014)) (node (node (lf 1026919682161262724) (lf 1135006070465789980) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128107668906121) (lf 14966439950) (lf 128107668906121) (lf 128107668906121)) (node (lf 15369543845) (lf 1062977062656868400) (lf 15369543845) (lf 15369543845)) (lf 3522847))) (node (node (node (lf 10268778631) (lf 3342697) (lf 10268778631) (lf 10268778631)) (node (lf 1466419) (lf 9371900839435329765406) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 114358336749576) (lf 123709085573321) (lf 123709085573321)) (lf 132507192090831)) (node (node (lf 114358739894408) (lf 13087752250) (lf 114358739894408) (lf 114358739894408)) (node (lf 105565532782744) (lf 9371954894725486215220) (lf 105565532782744) (lf 105565532782744)) (node (lf 5973385241) (lf 6789203541226405904404) (lf 5973385241) (lf 5973385241)) (lf 1135041812513980596)) (node (node (lf 3959676955) (lf 7379562404179991855128) (lf 3959676955) (lf 3959676955)) (node (lf 42336097181701) (lf 131954818023496) (lf 42336097181701) (lf 42336097181701)) (node (lf 1585320401457348696) (lf 129753513033766) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304359002305)) (node (node (lf 31338833174537) (lf 918844280247222300) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928820162635) (lf 1004403883113906214) (lf 59928820162635) (lf 59928820162635)) (node (lf 1908841) (lf 104465953177656) (lf 1908841) (lf 1908841)) (lf 3309873))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 13422362652) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162573) (lf 14161362986) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807456308923179341512744) (lf 17181376568) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10268778629) (lf 3457393) (lf 10268778629) (lf 10268778629)) (node (lf 133603213615283) (lf 138549069316126) (lf 133603213615283) (lf 133603213615283)) (node (lf 16174948559) (lf 1153029265873731592) (lf 16174948559) (lf 16174948559)) (lf 140203907735759)) (node (node (lf 12013756563) (lf 1080971125838446656) (lf 12013756563) (lf 12013756563)) (node (lf 11585104751532957843482) (lf 7379562422871689527354) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14564368585) (lf 8707691946493453205524) (lf 14564368585) (lf 14564368585)) (lf 2023543)) (node (node (lf 12550627467) (lf 8855301930079440338968) (lf 12550627467) (lf 12550627467)) (node (lf 125907840344261) (lf 116561923440716) (lf 125907840344261) (lf 125907840344261)) (node (lf 17248821465) (lf 6789203553321033809962) (lf 17248821465) (lf 17248821465)) (lf 141304224686273))) (node (node (node (lf 1089541) (lf 3293509) (lf 1089541) (lf 1089541)) (node (lf 128104447385737) (lf 1080980466318344220) (lf 128104447385737) (lf 128104447385737)) (node (lf 130306960629957) (lf 14966833214) (lf 130306960629957) (lf 130306960629957)) (node (lf 1925227) (lf 127556503011396) (lf 1925227) (lf 1925227))) (node (node (lf 13624254603) (lf 3539325) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864341) (lf 8265006128515753967656) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728707) (lf 828739301008605196) (lf 1728707) (lf 1728707)) (lf 62129722695729)) (node (node (lf 99516071190661) (lf 15033983072) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362592315) (lf 9298239979323086733370) (lf 4362592315) (lf 4362592315)) (node (lf 1827037) (lf 91270471270436) (lf 1827037) (lf 1827037)) (lf 17114816755)) (node (node (lf 12953313433) (lf 131951596797976) (lf 12953313433) (lf 12953313433)) (node (lf 15503794375) (lf 131956428636256) (lf 15503794375) (lf 15503794375)) (node (lf 1990891) (lf 12348489776) (lf 1990891) (lf 1990891)) (lf 3211529))) (node (node (node (lf 11074117765) (lf 3391829) (lf 11074117765) (lf 11074117765)) (node (lf 2885984269) (lf 8264898036627138740254) (lf 2885984269) (lf 2885984269)) (node (lf 100948774286038799349235726) (lf 16376389748) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389533805) (lf 17181868148) (lf 8389533805) (lf 8389533805))) (node (node (lf 1215988393071165446) (lf 123156241842204) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 9002839869819446395028) (lf 113260972589096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002017000365523092) (lf 90169483231246) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153054011731837136)) (node (node (lf 10268893319) (lf 1134990677302804504) (lf 10268893319) (lf 10268893319)) (node (lf 12819325087) (lf 9371864829330008408128) (lf 12819325087) (lf 12819325087)) (node (lf 6510321741) (lf 8560118002699601379364) (lf 6510321741) (lf 6510321741)) (lf 141304224719069)) (node (node (lf 1400995) (lf 918826688060915740) (lf 1400995) (lf 1400995)) (node (lf 57730333745161) (lf 950340894631034892) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852564517) (lf 1071961172301299760) (lf 7852564517) (lf 7852564517)) (lf 3522841))) (node (node (node (lf 11208417415) (lf 3490145) (lf 11208417415) (lf 11208417415)) (node (lf 16040386703) (lf 7527136360068471586846) (lf 16040386703) (lf 16040386703)) (node (lf 53331750395977) (lf 6789149491433807593480) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135037413930598604) (lf 8781713142954398154832) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13892837519) (lf 864783498371137576) (lf 13892837519) (lf 13892837519)) (node (lf 4362543129) (lf 7600959377255090946100) (lf 4362543129) (lf 4362543129)) (node (lf 1728663) (lf 6567806583544469602324) (lf 1728663) (lf 1728663)) (lf 13724904574675183108148)) (node (node (lf 14563877013) (lf 7379508360984463310872) (lf 14563877013) (lf 14563877013)) (node (lf 17248559289) (lf 9372026958916594040896) (lf 17248559289) (lf 17248559289)) (node (lf 794719) (lf 11140464678) (lf 794719) (lf 794719)) (lf 141304358985967)) (node (node (lf 127004935774343) (lf 1008908577555300380) (lf 127004935774343) (lf 127004935774343)) (node (lf 8560262142083443769480) (lf 1004396186398179364) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927751) (lf 1099008059235991600) (lf 7449927751) (lf 7449927751)) (lf 3162407)))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 1335429) (lf 1335429)) (node (lf 31339370061833) (lf 954875276826345500) (lf 31339370061833) (lf 31339370061833)) (node (lf 100344827939109294114947084) (lf 1826864) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789404841) (lf 8560226100085774745656) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 110512261111941) (lf 3277173) (lf 110512261111941) (lf 110512261111941)) (node (lf 1089970077883973778) (lf 8264952085320225423400) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 132506252353741) (lf 6567707499954620760076) (lf 132506252353741) (lf 132506252353741)) (lf 17114718439)) (node (node (lf 46730922074131) (lf 918844288233209928) (lf 46730922074131) (lf 46730922074131)) (node (lf 138001528610995) (lf 105565599039546) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564270233) (lf 114359142055956) (lf 14564270233) (lf 14564270233)) (lf 139654554599654)) (node (node (lf 1279072873654468628) (lf 8265042148516679974936) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 125908377247941) (lf 9371954907919625748556) (lf 125908377247941) (lf 125908377247941)) (node (lf 876645) (lf 9002839863767970807850) (lf 876645) (lf 876645)) (lf 1157564759124345024))) (node (node (node (lf 4630585349) (lf 3424585) (lf 4630585349) (lf 4630585349)) (node (lf 1044928033423917192) (lf 1080987063388209180) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854109071898132676) (lf 13959323728) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846266603) (lf 127557308317776) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624500363) (lf 3441023) (lf 13624500363) (lf 13624500363)) (node (lf 101716973740181) (lf 7527172394363048755240) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610181) (lf 97865930522636) (lf 64327403610181) (lf 64327403610181)) (lf 13577312604388730732592)) (node (node (lf 810731505810817156) (lf 17046986878) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8523358271) (lf 7527172407557188288576) (lf 8523358271) (lf 8523358271)) (node (lf 1810587) (lf 93469494558756) (lf 1810587) (lf 1810587)) (lf 16846250171)) (node (node (lf 15101075615) (lf 810734797835190300) (lf 15101075615) (lf 15101075615)) (node (lf 8486430125394151096454) (lf 138554572243056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990819) (lf 1098979471933243440) (lf 1990819) (lf 1990819)) (lf 3178765))) (node (node (node (lf 13221798021) (lf 3539285) (lf 13221798021) (lf 13221798021)) (node (lf 7315267621) (lf 7527082316872943042590) (lf 7315267621) (lf 7315267621)) (node (lf 8781650092566125297862) (lf 936856480203276356) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016824881924623630630988) (lf 8781695118660283990078) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10671480971) (lf 548892) (lf 10671480971) (lf 10671480971)) (node (lf 3825623079) (lf 9298167911833444024360) (lf 3825623079) (lf 3825623079)) (node (lf 974931) (lf 101164599672846) (lf 974931) (lf 974931)) (lf 7852679219)) (node (node (lf 1253401) (lf 7526983234382605828120) (lf 1253401) (lf 1253401)) (node (lf 1144019871287689374) (lf 9298086860234290741312) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 8389369941) (lf 104464611000356) (lf 8389369941) (lf 8389369941)) (lf 1153060609606975724)) (node (node (lf 99517145063557) (lf 11274616860) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107132035271) (lf 116007872364556) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241477) (lf 1098986069003108400) (lf 15638241477) (lf 15638241477)) (lf 3473693))) (node (node (node (lf 40134926082057) (lf 3228003) (lf 40134926082057) (lf 40134926082057)) (node (lf 130854635782286) (lf 105563719991326) (lf 130854635782286) (lf 130854635782286)) (node (lf 12396716465226540220488) (lf 9127198728) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856897103) (lf 9003074085033454960744) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1171593) (lf 12080930868) (lf 1171593) (lf 1171593)) (node (lf 106115288703145) (lf 9371864822732938641460) (lf 106115288703145) (lf 106115288703145)) (node (lf 2023623) (lf 801722100888240148) (lf 2023623) (lf 2023623)) (lf 139104664576181)) (node (node (lf 14564139161) (lf 9297969744653746339864) (lf 14564139161) (lf 14564139161)) (node (lf 581699) (lf 8265060189303468556360) (lf 581699) (lf 581699)) (node (lf 1843423) (lf 101166210285606) (lf 1843423) (lf 1843423)) (lf 9445881521099734106334)) (node (node (lf 26940786663461) (lf 900825483422728220) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893214411) (lf 14966620196) (lf 13893214411) (lf 13893214411)) (node (lf 16577798375) (lf 8707691962986127622194) (lf 16577798375) (lf 16577798375)) (lf 3326247)))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 1335431) (lf 1335431)) (node (lf 101716168335525) (lf 1135019264605519900) (lf 101716168335525) (lf 101716168335525)) (node (lf 130305886871749) (lf 17181696048) (lf 130305886871749) (lf 130305886871749)) (node (lf 128108474212521) (lf 1153055657374416952) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 110512261243017) (lf 3449251) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339638579237) (lf 7822257249148155150376) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101206729) (lf 9002677717688710758412) (lf 15101206729) (lf 15101206729)) (lf 1974385)) (node (node (lf 46730922074117) (lf 13691805772) (lf 46730922074117) (lf 46730922074117)) (node (lf 138001260109995) (lf 8265060181606887161914) (lf 138001260109995) (lf 138001260109995)) (node (lf 761883) (lf 17181081620) (lf 761883) (lf 761883)) (lf 8389615675)) (node (node (lf 10551960965571011592206) (lf 8265069170114444247064) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 7822338331541218279556) (lf 8855446074954330406990) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 127554758180906) (lf 1925349) (lf 1925349)) (lf 3162371))) (node (node (node (lf 2483200005) (lf 3490125) (lf 2483200005) (lf 2483200005)) (node (lf 10994736881380117200906) (lf 16107044892) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8707854107422429315212) (lf 15571083368) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 17181573200) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167620109) (lf 10939990040) (lf 5167620109) (lf 5167620109)) (node (lf 134702322573461) (lf 8855337967672552390696) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632852) (lf 104463000387596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303419363561)) (node (node (lf 954862087250813060) (lf 810731499300290584) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 69823216705567) (lf 8855337980866691924032) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728715) (lf 1044925280483147812) (lf 1728715) (lf 1728715)) (lf 1711436586065756252)) (node (node (lf 1843393) (lf 927828389891653660) (lf 1843393) (lf 1843393)) (node (lf 57729796874311) (lf 122604673695752) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315726437) (lf 13959299120) (lf 7315726437) (lf 7315726437)) (lf 3244303))) (node (node (node (lf 2617368583) (lf 3391835) (lf 2617368583) (lf 2617368583)) (node (lf 12819194023) (lf 9297969747952281223198) (lf 12819194023) (lf 12819194023)) (node (lf 8781650092016033906830) (lf 1153002877594271752) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091621) (lf 8707908145663846449220) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1171591) (lf 878307491057238046) (lf 1171591) (lf 1171591)) (node (lf 4228276263) (lf 138549740404776) (lf 4228276263) (lf 4228276263)) (node (lf 103367511432038938879508502) (lf 129751902421006) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16846348531)) (node (node (lf 10330573028832560988180) (lf 9297870665461944008728) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1441187619047669808) (lf 9298113881832055013440) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389369885) (lf 129753378816036) (lf 8389369885) (lf 8389369885)) (lf 1153060609204256988)) (node (node (lf 1026919682362613922) (lf 900818886352863260) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 128107668906181) (lf 1004392886386851854) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676901) (lf 1071971067906097200) (lf 15906676901) (lf 15906676901)) (lf 3408159))) (node (node (node (lf 79791760605869319544422404) (lf 3211625) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7583834161) (lf 112160789856286) (lf 7583834161) (lf 7583834161)) (node (lf 123709085573325) (lf 8560117987306438590472) (lf 123709085573325) (lf 123709085573325)) (lf 13503584177088541573198)) (node (node (lf 14026907785) (lf 12482723875) (lf 14026907785) (lf 14026907785)) (node (lf 105565532881064) (lf 9371900851529957670964) (lf 105565532881064) (lf 105565532881064)) (node (lf 1777753) (lf 1062930883168043028) (lf 1777753) (lf 1777753)) (lf 139104664330421)) (node (node (lf 3959660571) (lf 7822257240352062128152) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 116561655005256) (lf 1613893) (lf 1613893)) (node (lf 1843297) (lf 104464745218086) (lf 1843297) (lf 1843297)) (lf 9408965512754617893054)) (node (node (lf 31339370061863) (lf 12885426204) (lf 31339370061863) (lf 31339370061863)) (node (lf 13893197963) (lf 1099000915631702052) (lf 13893197963) (lf 13893197963)) (node (lf 16577781927) (lf 134152364916786) (lf 16577781927) (lf 16577781927)) (lf 3506477)))) (node (node (node (node (lf 1597579) (lf 3178821) (lf 1597579) (lf 1597579)) (node (lf 128105521160359) (lf 13825064988) (lf 128105521160359) (lf 128105521160359)) (node (lf 114912724033677) (lf 14966784056) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855486620552901755048) (lf 130854635290686) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2885804043) (lf 3391869) (lf 2885804043) (lf 2885804043)) (node (lf 64324987412517) (lf 7379562412976084877352) (lf 64324987412517) (lf 64324987412517)) (node (lf 696403) (lf 8707601870102859120652) (lf 696403) (lf 696403)) (lf 62129856913489)) (node (node (lf 83418980840616371454885892) (lf 14228676692) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1126004372998013082) (lf 123157785346106) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007691) (lf 9003074038853966594068) (lf 1007691) (lf 1007691)) (lf 17114833147)) (node (node (lf 12819095707) (lf 116558433779736) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 9372026969911710318676) (lf 1630279) (lf 1630279)) (node (lf 1925351) (lf 17181261866) (lf 1925351) (lf 1925351)) (lf 3326211))) (node (node (node (lf 10000343173) (lf 3211601) (lf 10000343173) (lf 10000343173)) (node (lf 1053944578863022218) (lf 1144052852273938460) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 61028331806735) (lf 15839518828) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224444023324234301610) (lf 130857722298476) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112159649513604) (lf 107215269134364) (lf 112159649513604) (lf 112159649513604)) (node (lf 134702322458773) (lf 8265060171711282511912) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406084) (lf 129751768203276) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 141303419347153)) (node (node (lf 204823) (lf 918817891967795224) (lf 204823) (lf 204823)) (node (lf 140200686117051) (lf 8265060184905422045248) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056347) (lf 6789203550022498926628) (lf 2056347) (lf 2056347)) (lf 141304224768245)) (node (node (lf 352291) (lf 10603446300) (lf 352291) (lf 352291)) (node (lf 48933166948361) (lf 1004410478170505224) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852630117) (lf 16375513136) (lf 7852630117) (lf 7852630117)) (lf 3195157))) (node (node (node (lf 10134560903) (lf 3375457) (lf 10134560903) (lf 10134560903)) (node (lf 16040583339) (lf 102265185058846) (lf 16040583339) (lf 16040583339)) (node (lf 62127843434573) (lf 8560027915313891016712) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368016167116) (lf 8707908152260916215888) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1695887) (lf 10603749406) (lf 1695887) (lf 1695887)) (node (lf 1515577) (lf 9371783757939645825076) (lf 1515577) (lf 1515577)) (node (lf 2023641) (lf 90169885884436) (lf 2023641) (lf 2023641)) (lf 2007157)) (node (node (lf 10268893321) (lf 8264898033328603856920) (lf 10268893321) (lf 10268893321)) (node (lf 175926222979120) (lf 9298167925027583557696) (lf 175926222979120) (lf 175926222979120)) (node (lf 14832804045) (lf 8707745998485074772004) (lf 14832804045) (lf 14832804045)) (lf 14093884496544365527102)) (node (node (lf 1368103) (lf 1144013269854748700) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 1004392886789505044) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9003074085041038983332) (lf 1071984262045827120) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195173))) (node (node (node (lf 11342520455) (lf 3195245) (lf 11342520455) (lf 11342520455)) (node (lf 3959857203) (lf 123155906297886) (lf 3959857203) (lf 3959857203)) (node (lf 132505178595529) (lf 127552476479496) (lf 132505178595529) (lf 132505178595529)) (lf 16175194347)) (node (node (lf 3422724115) (lf 954870336271843392) (lf 3422724115) (lf 3422724115)) (node (lf 1531963) (lf 131953475846196) (lf 1531963) (lf 1531963)) (node (lf 6510288969) (lf 97866467393556) (lf 6510288969) (lf 6510288969)) (lf 1135041812513849524)) (node (node (lf 10671579283) (lf 7527136356769936703512) (lf 10671579283) (lf 10671579283)) (node (lf 97926681079912863791333380) (lf 138551887888456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348688) (lf 17181229094) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304358904033)) (node (node (lf 57728185999399) (lf 927851479636181020) (lf 57728185999399) (lf 57728185999399)) (node (lf 42336231399437) (lf 14161330214) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454227529) (lf 107764488110136) (lf 62129454227529) (lf 62129454227529)) (lf 3195187))))) (node (node (node (node (node (lf 1106053) (lf 3506487) (lf 1106053) (lf 1106053)) (node (lf 31338833158153) (lf 1135017065582231580) (lf 31338833158153) (lf 31338833158153)) (node (lf 59928551661581) (lf 14966669354) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282160193960348811304) (lf 8707718987882426777656) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 11342520453) (lf 3482023) (lf 11342520453) (lf 11342520453)) (node (lf 133602810945683) (lf 139648580960286) (lf 133602810945683) (lf 133602810945683)) (node (lf 123709085556937) (lf 8707800026287440527368) (lf 123709085556937) (lf 123709085556937)) (lf 17114734831)) (node (node (lf 7748434236364146507923) (lf 12886237248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104749883086422042) (lf 7822284280641524072506) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564368537) (lf 9002839851673342902292) (lf 14564368537) (lf 14564368537)) (lf 1040503)) (node (node (lf 837756402512576650) (lf 105563317338136) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 112713432342661) (lf 8855446073854818779212) (lf 112713432342661) (lf 112713432342661)) (node (lf 17248821457) (lf 97867943788586) (lf 17248821457) (lf 17248821457)) (lf 141304224555201))) (node (node (node (lf 872488965) (lf 3342661) (lf 872488965) (lf 872488965)) (node (lf 128105521160329) (lf 14227767324) (lf 128105521160329) (lf 128105521160329)) (node (lf 121509793800333) (lf 13154017348) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 129755526299716) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403045515) (lf 3359103) (lf 10403045515) (lf 10403045515)) (node (lf 64324987297813) (lf 8855301938875533361192) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990867) (lf 9395634188) (lf 1990867) (lf 1990867)) (lf 62129722499121)) (node (node (lf 117108257235077) (lf 16107724912) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356244511) (lf 138550948364346) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810643) (lf 8560036937906308562980) (lf 1810643) (lf 1810643)) (lf 17114816747)) (node (node (lf 15100797081) (lf 138548666662936) (lf 15100797081) (lf 15100797081)) (node (lf 13490512007) (lf 9298240000213807661152) (lf 13490512007) (lf 13490512007)) (node (lf 1925315) (lf 936849882931986480) (lf 1925315) (lf 1925315)) (lf 3227913))) (node (node (node (lf 13221601413) (lf 3424597) (lf 13221601413) (lf 13221601413)) (node (lf 7315218469) (lf 8855193846986918133790) (lf 7315218469) (lf 7315218469)) (node (lf 100949364644900102929465358) (lf 2097235) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194637) (lf 8560226103384309628990) (lf 7584194637) (lf 7584194637))) (node (node (lf 1216014781350232070) (lf 123158389325852) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1098977826827436180) (lf 8265096200508301541416) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729171) (lf 8707601871202370748430) (lf 729171) (lf 729171)) (lf 1153054011731804368)) (node (node (lf 10671546515) (lf 1143997876691763224) (lf 10671546515) (lf 10671546515)) (node (lf 17114325179) (lf 8265069192104676802624) (lf 17114325179) (lf 17114325179)) (node (lf 8389402717) (lf 8707691955289546227748) (lf 8389402717) (lf 8389402717)) (lf 141304224653533)) (node (node (lf 1466531) (lf 927833887449874460) (lf 1466531) (lf 1466531)) (node (lf 99135754527527676485877828) (lf 1004384090159480844) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6778560549) (lf 140750239547440) (lf 6778560549) (lf 6778560549)) (lf 3375389))) (node (node (node (lf 13356032135) (lf 3514795) (lf 13356032135) (lf 13356032135)) (node (lf 104465014505614) (lf 7600923336363444011038) (lf 104465014505614) (lf 104465014505614)) (node (lf 62127843418185) (lf 8560036922513145774088) (lf 62127843418185) (lf 62127843418185)) (node (lf 1135039063399366860) (lf 9003074071839315427408) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 9597722761) (lf 13087604776) (lf 9597722761) (lf 9597722761)) (node (lf 3825541145) (lf 8265042163909842763828) (lf 3825541145) (lf 3825541145)) (node (lf 1827015) (lf 6789167512429386874900) (lf 1827015) (lf 1827015)) (lf 112434676543674628493180980)) (node (node (lf 101715094446217) (lf 7527082313574408159256) (lf 101715094446217) (lf 101715094446217)) (node (lf 140750441922744) (lf 138551351017536) (lf 140750441922744) (lf 140750441922744)) (node (lf 778319) (lf 1044926379994775590) (lf 778319) (lf 778319)) (lf 141304358985919)) (node (node (lf 15503515783) (lf 12482723868) (lf 15503515783) (lf 15503515783)) (node (lf 8560262142083443753096) (lf 122606552743972) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927719) (lf 140753461166128) (lf 7449927719) (lf 7449927719)) (lf 3211559)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 57728186064937) (lf 1008918473160097820) (lf 57728186064937) (lf 57728186064937)) (node (lf 100344827939109294114897932) (lf 122608700391472) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108608430249) (lf 8707800052675719594040) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11342651529) (lf 3309941) (lf 11342651529) (lf 11342651529)) (node (lf 8929061900174174208146) (lf 98967321215016) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101206733) (lf 6789068428839538032652) (lf 15101206733) (lf 15101206733)) (lf 16040911055)) (node (node (lf 15944596496389) (lf 927851487487967304) (lf 15944596496389) (lf 15944596496389)) (node (lf 105015911211163) (lf 9298023806540972556346) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008925627771322520) (lf 129752305074196) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 2056315)) (node (node (lf 1279072873654468620) (lf 109961363914776) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 117111747289221) (lf 138552156323916) (lf 117111747289221) (lf 117111747289221)) (node (lf 876647) (lf 104465013653546) (lf 876647) (lf 876647)) (lf 1157564759124213952))) (node (node (node (lf 1409392645) (lf 3375437) (lf 1409392645) (lf 1409392645)) (node (lf 1044936279962468488) (lf 15033171996) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 8117504253868195217548) (lf 14161674320) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726091) (lf 129756331606096) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 3506559) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025331) (lf 7600959370658021179432) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327135043605) (lf 9002812825677532119052) (lf 64327135043605) (lf 64327135043605)) (lf 132507192107241)) (node (node (lf 954846693886673028) (lf 17047249022) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 69823350956063) (lf 7600959383852160712768) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827019) (lf 828752495148138532) (lf 1827019) (lf 1827019)) (lf 9372081034555501134010)) (node (node (lf 1581209) (lf 864777994168942620) (lf 1581209) (lf 1581209)) (node (lf 1646665) (lf 139654083887216) (lf 1646665) (lf 1646665)) (node (lf 1597603) (lf 140749836845104) (lf 1597603) (lf 1597603)) (lf 3195149))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7315267597) (lf 7822230222052832739358) (lf 7315267597) (lf 7315267597)) (node (lf 8191291231262545068174) (lf 1099000917779185732) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091627) (lf 1153049060707205182) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1171595) (lf 1597468) (lf 1171595) (lf 1171595)) (node (lf 4228325415) (lf 9371954888128416448552) (lf 4228325415) (lf 4228325415)) (node (lf 778263) (lf 104463134605326) (lf 778263) (lf 778263)) (lf 16577896691)) (node (node (lf 31337759285257) (lf 7822131139562495524888) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581121) (lf 9371873836529263165504) (lf 1581121) (lf 1581121)) (node (lf 6241820701) (lf 107763145932836) (lf 6241820701) (lf 6241820701)) (lf 1153060609606975708)) (node (node (lf 125906229469349) (lf 1134999473395925020) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147913) (lf 122604942131212) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241445) (lf 140750642249776) (lf 15638241445) (lf 15638241445)) (lf 3490077))) (node (node (node (lf 9740061028098481635332) (lf 3309923) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130854635749518) (lf 9371810767442782191646) (lf 130854635749518) (lf 130854635749518)) (node (lf 12396716473473078771788) (lf 1044909887320358920) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 69826572574799) (lf 1153052362060709992) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14026924169) (lf 12080144436) (lf 14026924169) (lf 14026924169)) (node (lf 106115288703129) (lf 8265069185507607035956) (lf 106115288703129) (lf 106115288703129)) (node (lf 1630359) (lf 828743699055116308) (lf 1630359) (lf 1630359)) (lf 134706483601589)) (node (node (lf 7969822186296669536392) (lf 9371756720948718764056) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1614019) (lf 8855355999663247949896) (lf 1614019) (lf 1614019)) (node (lf 1827023) (lf 8560118003799113007142) (lf 1827023) (lf 1827023)) (lf 9445881521099733975230)) (node (node (lf 31338833174565) (lf 918839882200645660) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772262603) (lf 1004410480049553444) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 9002839868166017318962) (lf 15638257863) (lf 15638257863)) (lf 3162411)))) (node (node (node (node (lf 1597575) (lf 3506497) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 1144026463994478620) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713566560397) (lf 14161428530) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789159081) (lf 107764890763326) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7379454317793297612932) (lf 3187075) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 31339638579221) (lf 8264979106917989695528) (lf 31339638579221) (lf 31339638579221)) (node (lf 16174948553) (lf 738667307924226060) (lf 16174948553) (lf 16174948553)) (lf 62129856946281)) (node (node (lf 46732801155093) (lf 13826023502) (lf 46732801155093) (lf 46732801155093)) (node (lf 855786745484361882) (lf 112162668904506) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 680011) (lf 7674728321559367811092) (lf 680011) (lf 680011)) (lf 8523833459)) (node (node (lf 10551960982613777399830) (lf 113259898847256) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412634141899923931268) (lf 139651802185806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 129753781469226) (lf 1990885) (lf 1990885)) (lf 3227907))) (node (node (node (lf 4630683653) (lf 3539277) (lf 4630683653) (lf 4630683653)) (node (lf 12550758539) (lf 1135039055815114780) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898083468) (lf 15838576723) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943787) (lf 129757942218856) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887797112474035109892) (lf 13087473688) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 101716973625493) (lf 109962437656616) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771093) (lf 107761535320076) (lf 134704738771093) (lf 134704738771093)) (lf 141303419363537)) (node (node (lf 1237015) (lf 837753097467166744) (lf 1237015) (lf 1237015)) (node (lf 8523341855) (lf 109964048269376) (lf 8523341855) (lf 8523341855)) (node (lf 1728667) (lf 1062939679261065252) (lf 1728667) (lf 1728667)) (lf 1711436586065690716)) (node (node (lf 123158188507288) (lf 954849988058529820) (lf 123158188507288) (lf 123158188507288)) (node (lf 57729259986953) (lf 1004403881100640264) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852597349) (lf 15570108464) (lf 7852597349) (lf 7852597349)) (lf 3293455))) (node (node (node (lf 4764852231) (lf 3490139) (lf 4764852231) (lf 4764852231)) (node (lf 11476983951) (lf 9371756724247253647390) (lf 11476983951) (lf 11476983951)) (node (lf 1712209) (lf 6125057697579801018376) (lf 1712209) (lf 1712209)) (node (lf 132507057823949) (lf 9003056050843736145988) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13892706439) (lf 927848736225869854) (lf 13892706439) (lf 13892706439)) (node (lf 11437512784544570687510) (lf 139649252048936) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1777875) (lf 17181032462) (lf 1777875) (lf 1777875)) (lf 16577880243)) (node (node (lf 10330573028832560988168) (lf 6641584554839210524696) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 175926223028280) (lf 9371900858127027437632) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101305045) (lf 130852890460196) (lf 15101305045) (lf 15101305045)) (lf 2089087)) (node (node (lf 1026913085091496068) (lf 1008905279020367900) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128106595131529) (lf 122605076348942) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 1098992666072973360) (lf 16443547845) (lf 16443547845)) (lf 3440927))) (node (node (node (lf 9740205152083657170950) (lf 3228009) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 62126769446953) (lf 113260301500446) (lf 62126769446953) (lf 62126769446953)) (node (lf 132505178595533) (lf 1153022668803866632) (lf 132505178595533) (lf 132505178595533)) (lf 13503584177088541540430)) (node (node (lf 1712269) (lf 12483584058) (lf 1712269) (lf 1712269)) (node (lf 105565532881048) (lf 123157382692916) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510288981) (lf 1098959680723877908) (lf 6510288981) (lf 6510288981)) (lf 134705544077493)) (node (node (lf 2080595987) (lf 8264979098121896673304) (lf 2080595987) (lf 2080595987)) (node (lf 46734412161093) (lf 8855446071655795523656) (lf 46734412161093) (lf 46734412161093)) (node (lf 12986944728738600517712) (lf 114360350015526) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304359002353)) (node (node (lf 26940786663433) (lf 1135012667535654940) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634004080183119200394) (lf 140752454975524) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15503777959) (lf 17181327410) (lf 15503777959) (lf 15503777959)) (lf 3178801)))) (node (node (node (node (lf 1335443) (lf 3195205) (lf 1335443) (lf 1335443)) (node (lf 128104447402121) (lf 1135020364117164060) (lf 128104447402121) (lf 128104447402121)) (node (lf 130306960662733) (lf 1044957721445335096) (lf 130306960662733) (lf 130306960662733)) (node (lf 1049465172316979368) (lf 134153170223166) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9597722763) (lf 3416479) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412501) (lf 7527136365566029725736) (lf 64324987412501) (lf 64324987412501)) (node (lf 942163) (lf 747674507178983436) (lf 942163) (lf 942163)) (lf 62129856913457)) (node (node (lf 99516071190675) (lf 1144030864524427348) (lf 99516071190675) (lf 99516071190675)) (node (lf 1126002723126591642) (lf 9298167921729048674362) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 614427) (lf 1153052356423565332) (lf 614427) (lf 614427)) (lf 16980599027)) (node (node (lf 10671546511) (lf 9298113859841822457880) (lf 10671546511) (lf 10671546511)) (node (lf 5302198343) (lf 138552693194836) (lf 5302198343) (lf 5302198343)) (node (lf 1990887) (lf 828760191729549360) (lf 1990887) (lf 1990887)) (lf 3350935))) (node (node (node (lf 11074084997) (lf 3293521) (lf 11074084997) (lf 11074084997)) (node (lf 3288686629) (lf 6641584558137745408030) (lf 3288686629) (lf 3288686629)) (node (lf 61028197556239) (lf 15973638254) (lf 61028197556239) (lf 61028197556239)) (node (lf 1941613) (lf 134156257230956) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 113254932439068) (lf 1171471) (lf 1171471)) (node (lf 828761849185206420) (lf 112161460944936) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8117540287063797563540) (lf 130851279847436) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 141303419314385)) (node (node (lf 253975) (lf 927825091356753944) (lf 253975) (lf 253975)) (node (lf 12953575583) (lf 8855355995265201438784) (lf 12953575583) (lf 12953575583)) (node (lf 9224371956932425629850) (lf 97867541135396) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304224768237)) (node (node (lf 417827) (lf 1134993975837704220) (lf 417827) (lf 417827)) (node (lf 57729259970569) (lf 1044957718224109576) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 2097200) (lf 7315693637) (lf 7315693637)) (lf 3375385))) (node (node (node (lf 11208302727) (lf 3408225) (lf 11208302727) (lf 11208302727)) (node (lf 16040419471) (lf 9297996769550045495326) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412361) (lf 8707601867903835865096) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135039063399416036) (lf 8781695128555888640080) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13892706443) (lf 13087522846) (lf 13892706443) (lf 13892706443)) (node (lf 4362543157) (lf 7822284277342989189172) (lf 4362543157) (lf 4362543157)) (node (lf 1777815) (lf 7231862348601457147924) (lf 1777815) (lf 1777815)) (lf 68727329415253)) (node (node (lf 12416393367) (lf 92369177608216) (lf 12416393367) (lf 12416393367)) (node (lf 12953575609) (lf 9371954901322555981888) (lf 12953575609) (lf 12953575609)) (node (lf 16980353237) (lf 8707800041680603316260) (lf 16980353237) (lf 16980353237)) (lf 14093884494345342271550)) (node (node (lf 10847144904496058220550) (lf 864793387331960860) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7969930299079227113608) (lf 14161182740) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892455) (lf 1099005860212703280) (lf 1892455) (lf 1892455)) (lf 3227941))) (node (node (node (lf 13490004103) (lf 3162479) (lf 13490004103) (lf 13490004103)) (node (lf 3557187603) (lf 9298167906335885885470) (lf 3557187603) (lf 3557187603)) (node (lf 14027448521) (lf 129751499767816) (lf 14027448521) (lf 14027448521)) (lf 140203907735783)) (node (node (lf 10403094675) (lf 1008913531800387648) (lf 10403094675) (lf 10403094675)) (node (lf 34638576115755) (lf 138550545711156) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288921) (lf 8707664924895688933396) (lf 6510288921) (lf 6510288921)) (lf 1103514964915290292)) (node (node (lf 10671579275) (lf 7600923333064909127704) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115941660810297348) (lf 139651399532616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457315920) (lf 1153029267886997542) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141304358904001)) (node (node (lf 57727112241161) (lf 954873077803057180) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710733) (lf 1044957720237375526) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129453998121) (lf 127555697705016) (lf 62129453998121) (lf 62129453998121)) (lf 3424565))))))
set_option maxRecDepth 524288 in
private def p34163 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f8e73a80229fc312142294fdf8ab212342c44fdd822206327a0c5cf03a93c8e0c68f231e813f463888fd11cf13f6e06e8ea09eb715247ad4f8d9022205c45488670fa621947c681969fb3047c0114f0f89463c3a7ebcf5b027221a40cb87db90361f6a402c89510093f562a484ff1eb605547e9c8610f8722543e14fd19d263d7a44ec89f113a1cda7e7c55b1f9b1c8c3a74fcb9022205c45488670fa621940cb85150af53cc679881969eaf0cb47ab8f629e5b3cb44534fc990220d527d0c32d0ad215247d04fc7827a0cc47e34f799ef21f4a7e3c4ff0aca05ec74b81969f8b1c9c39285b09f87010c0968fc1803202f27dfc4a70e4a1b6a7dec8a90fa63a227ddc5710e520d243ba4fb981b6113a7dbc4a30aba13027dac4a309813ece1c184bc9f6311e41f6842e9f5f04fc4224fad8a8e1594408885d11360d642be86a70e6d3eae2e4865e9f5302c40c74fa7894612f27d2c86710c93c5e31586af1e2d3e8e08082889f4313fc7b8857a9f3f04f40aa4f9d82ea06327cdc18d1f333cd43e04f9782e604e479381969d2f3a5c0aa4f95827221127c9c55b0e9d3e463e988a91f1f20441ac4ef78bd6172477b4f8d899615ea7c5cdf71ab6345414a81631c093e2613e8df69f0f1a2c34685b09f0b1a1c3b64f8382263cf624e8f3c8fb309f43ec883d10ce20327c0c7150e693dfe13e8df09efb19e433f85b09ef7159473f885d11521f4c73c4f778ad23dda7bcc8a910b93d062b48f409eef15ec42e88a91e831f4c4538f409e8715547a14f7584fa20f27a3c4fb093a3d1a7b9ce7f1ee30d5c4328867102d3d862a18f609edf21747b6c8a9114d3dae45488a71ebd3da63918f678ac219643a84f658e223d8e2b48707065a1d6a7b0c1171e993d7e2b48707066e1d6a7aec2390b613d0e1978f429eb713fc2bd4f598eb63d5e45388a910220d5a7aac17b0e2a15ac09f827d06620c0c405889f0faa065a7a4c707065a3d227a9c89f113921162b5832702f6065a415c845113e20aa7a8c7351e9f3a9473f4847912a211a7a6c49d09ee12d47a5ceaf1cfd3d262b487111e561d6c44e889f11553d1e25a81551e8b211444f87c09e8715a43888f2b113a227c3ea88ab1e83065c269875a9e7f0d1c3b74f3d896a211c44a87cb03193cee39a857b1d4b3a9444e4f3990ce1f6279bcea703193cd644f87c89e670cac7448f3186ae3cbe3e98f2d91522042795c7110e693ca60b98e891e4f0634792c7d31e4722a43e34f218aba0e0c25f4f1f80e61f963f288970f4517de2fb85f509e53c2678486d3004216c2448c1c30bee224278ec04301793c6e2f88ef89e33172c30d4f178b92198278ac631014608f2789c0ab0a7d3bf60e386d71dfa07a2767c1c71d9d3c462eb86fa8b07136c26e85829d9f040415a8ece9e1f155c2604f0d86d6101c1c04f0b8a7e39d420b80bc9e13071c15786d30519209642d88249e0f02f4782c419085614fa781c1011e03010c0964eff874e008a77ec013052139ce0e38e729df714142794ef98b92186a77bc6af0c39224603381e88f3f1e7c4484ef58ff221de44988769de718ac32f4ef1830a060c0114eef86720c5a3d7c8990f5d3bb62b0874e8f2b1e540024eeb83060c6a774c5d50cbd3b9e34f86029dbf3b7c13c439b86de10a41cd488d86d6170c25783809103141426047c5884a105429f47a182ae1e843e247558a7210ca3a6c74d0a561d52411c36f07351b9e1b583810dce208c440888c9d93070476446678382199a772c8970fc93b8e0e0804d0bb607623f4c5eb0c351e663cc87e890e316443cf88709dc318b4317853e9dbf1f9444b87f69dbb070436985d903b6002c1464edb86de01342ed83969db31dac3c84ed786de01342ed83988fdf225c3f747fd8c62198221bc8990ff910c621b852908613b561f884329da714341f24ed18f62208644988209d9f1b4c1474ecd838201342ed81d68fbf224c3ef4ecb8c7602b411e4ec98bb21b4c147800b03b521b63cc886d0b21199e144828b0016165c0ed46638cc616543334ec791521f4a762c5eb0c313b0e2e686189d83174c3a54ebf8da60acc37f4ebd80a6178c0ef4ebb845e08a42e786189d7302b429f4eb78da6172c37c4eb58b621a0433045838ada16142c1876d0a721132311ca71149217fc54146218c46164c3104c5d83f207b462e4e9f8ade3a7a708c6d7038e0a44184830b015d36ae6d586a90d4e38426d5cda90d4636aa759c6330d251b56279853f0daa16c4393870c8c6b1cb439585b087cf3a440d0817f00450f861f384db07c118ce31a86330a7d3ac6286816e9d5f217c304c89f1089181e304858b0c0d3ab60bf80ae9d57153c259818b1d53211c44a87ca9d4f1f24752c89f10bd3a8e178812902dd133e26984cf0eb53a862b783a307da11cc227447b8ada11ec74fc3a308a53a7639487709d371c8c3a94e9998c631ac0fe8c6e9d2f1f4c45487be9d2b1d6c749c7d910ce22ba41ec17506050c6640f889910790c5e18c853d062d3a460a3817d03413a3e2e586189d1b194c745c65b0b613a262b581731d013a1e16f832504fa0b5a154c27d05513a161b5846b08d20df2741c8f111da16c2740c32b1cf139fe2b284f70a8615ea73dce7b1cfb0b941708ae29cf7261c16f896a9cf304fc0cb4e7789fe15da73ac0a1014a14fa739c1010519) (ReplayFast.packedGroup 6 0x3eda784c2e721513af601e8041097d3ad603084f29d5704242614ea38aae1622708c4090886056441744bd894612f262ec62b1d6922a62a78f3c913f151c7a848998aca3f5244bc5651f9522562b58f969127153c7c148878aca3e32373c5c30dcd0f9e2b983e691071274755487f8a863d3243ec5551fb921ee0e38f0890df006470842a985be0aa2435c56f1fc1219e2df8f0c90b707dc62e476183fe3af22bfc5071d450a062b2857e846b06fc14041df8376077a0dec1bd04690df61b5837c86ff0dac1bf438186d60e02222c567088912d624e84b489631274258457d8aca15f23adc5690eb506562b58194833315ac0cc475d8ad21d723acc5690eb111262b48760888f159c22444438ace110a0e5c567088d06e60dc81ca90a3219c42847cf90ce1f3a3cbc8930f2d1e9e44987a6903f226440f47bd91321ef23eec8990fb920ce44c887c9063221c41944d5912a13523ffc8950ffd1e7644f879c9053227c418480f915220a2404c8a910110e8640783a090b3203c4414857901e21ea420c80f1081209e4078826907f216c41f47b790b61eda3d4c85b0f51164644b85908f2b225c3ca4855912e21fa3d9c8970f651646435859090a721bc2c8452390b2148a428c8570a4520a642985228f3b215429144d590a213521d0c829074100163ce80048f2f1e5c002501f8e3605ec80f45778aca15da856c13f032f15ac0cb50ab89fe15e62b28578a06b00641474fb38a0a15747d9475f8ad21d7a740c56b1d0140c62af90309f471c7481a4efd838e3e8a2fac5f51df9223601b888c9d7f176475f4ec985663b2276ec2b31db93a762b88e9c83b707040ed41d9838207621c9c36f07250e661b783988db7129c36d41078952041a0eac1c103a9075e0e081d683a707040e941e9838607a22c4c56d0b11131625184c4897f128c25f44c38946130a1fbc37307ed0e561b78394872f0dbc1cb444f8ade113a1d6c371075908f60e2823c88a315bc228444d8ade1132229c56f08a511562b784548eeb15c43ba476d8ae21db23b8c5710ee10a3e0e3828e8523071c148428d838e0a32144c1c705110a2e0e3828a8edf15c43b747738ae21dca7dfc7091f7d3c560e28f149d9707147654e918ae63a420d0c573034142a609e8e7789fe15940ab8fd31ced429e1f684328f431e8443450a589160f7a851c59f0c3540c625186f12061428637886eb1ef9427e3278ffea13b17b430f509b854a0a9c6a1509990161f5284bc113206715941739032a12b15547ce509382e63f4241ac867106920e641c88a29fbf15b47ef509182e60632847c5cf0c39423638885550e693cee2b28f3a9e7f15c43948f3ea11720ac1e34f5b8aca3d6a066c0cd01a6008a844c6871f7515ee2b2857aa10f3e6c0a850858ad604e40cb50838a9e044c7ce4f4183823d02840c1091f693cb67968354a0ff1c8438f85b0a0fb14b429e8752905b225441644b3893a044c7ce8ea9096541e632a9078a0f707743348268903721a47ce87d190361f4281ec55b207941e632785b0a0ef05cc73c4f858eee1c747c250758e3a0d2c81a48a7915215a4453875a9f0b15c47c250738aca3d6c42e88a9114e41ae38d8569066641aa838c5490e3641be0ba83351eef3ddc265906d89923a52835c7070eb541a638d83331ee9419e07b842ca0cb15c4342876d09da03747f04fb98ae60e8c23f8fb89fd3141c7f450638176008a830c49d096512f625e8fb30712198282fc56d0932162282ec54f20b7044c7a350599e6a204a82bc62b1ffd41562a790268fa722a43e98e78a0a70cac825427785c609dc1ad505183820b02827c049025d413608c818c90970b0442582c29e7b046479e479b800a216c3cd50418e464102825c54902e63f5e2b58fd69fd31bd47f450498b9216c2823c13902a91306251855f098141161978356a0873ef442e5041868e40d273cc56b066e39e281fc49d021212d23e4c85f113e1f240c7484b8092075a41cc86710950566454883882a305642658150a07b1e0c7fb50358ae240d281dc5210a26063281cc29f031940de0aa87c310293ece2518fb29e43128c79050358eee1a1c3b84885910e2212819c13d1fa940c61c484bc9103128c2af86f5110140be1718356a05b200442e4fef89f63fba7f4c4a30abe3fa274ccd6704263a62815c5610ea121964328867102e0d72814c6590ac21d4a813c11303193cc62b58f30a04b128c7f44f2f864e04e41ab8f2f1089408e2aa81111fba40867cc8154a03f0cd474ac5691d293d662b48f58a03b406c16186ef0dee16c280dc12b0246008a80cc1751fb9405e2af8752a02b0fb429f50138d0e1e4a808c6f10dd616c27f6c5650a8e1c447f6500f8f9e219c451500d8a9e044c805c1391e8d3a5674a81969fe715c43bd8ff2a01314ac296831aa00f3cb41ac40858212063203dc08500f6008a401c2d70606200c405c89f1015401624e8377096120064548800a0071a2c7ff5001873e213e454884f09a93ffe384870b0b613ff63a787510c5617443304ffb84f60b5a7fcc5211ebd130628384c09fef15b424985090b11206640d88189077221c41d4ff58cb212442194ff38e3a1dba7f8c6f50abe1d3a7f7c11302a93f462b583371fa13fb63ad8f6f0af53fae19283569fd304a4260457789fa11ac2bb4fe7894e14fa7f2c5f10c39)) (q (ReplayFast.packedGroup 6 0x41da910c4970c2e0f92808c55f20223f3290fc1e30bf1487634387730ee21374385852b097e3ed42eb8fc4a4373a4490d81a107ce14ec1d5844ea43713bc0a4844f07eb0fd4011521988a61144277853b03413c862828f20a42f14141f252158b3a1862909c043008e12fa850c71d213e4282908c5c90459483e0f08266a41b3ffc3b9520b819e03540115209810e01f40115117a22e3fba903cfc5240b1dbc801d0030ee147fe27f857aa1a3434417982ed23fe25aa8b7c13f02e60cdc8b78196a4071c6c8d252018a7210b219dc33b03020c6a8ffc1b521a20bb457b90d105da04f457982dd233e276206bc3ab01ae113a8fec00b0519473604991cca3f71e147b351f984be068253dd06b14f547de3838fec90ff1b8443f50d78a86435a8fac70705ad45468a8837ca18705f486151f3827246b2745c62b1d15474e19989a8a1a30bcc8e9836521a234528f8c60500e647be3d48878a3db04f48d650218222152481051eb82fa14fa810d021203147a6391831aa3cf14e43b851e58cde1d7a8f1c183051945767f9871d0e121d3c8ae8750a1a343445138117128543460888119133942ee0a490d09093119c1f590bb1091478608984fb23bf05cc74b51dda0d626828edc2dd02a940062b39000a0b7153c09e905aa3b305cc84251d78c861c5439b4f47822e3d1a8eac5a50cc1474e17982ed0261474642888a2a39f192c39b51cd8c2e125c1f04a578662295a8e3d1c7239e47346c151cf847e092c65151cd848a329a8e3cd31238e34b28e5c23f049a365a8e4c2471b71471e1208c98a38b167c37f51c3809247062ec81daa017150c8054e9782723a5c84251bf8a2615ea1ecc13f027a254a1e6c3d9079a13ca8dec5ef0bda13ca8ddd1b909ee13ec27c898ca373267427f8b98a36f20a420651978b96465a8dace451bee0a746ad51a5a34a15e28d9c5d503b53cae19b8af4907320e47954f478a9a3d1a8d8c1750aaa063a848c549212146be195813f112e0d5a811c2e1204546b60888898a3571dbc3b88709213e3df48d4c6f30e99469e0ba818ea30704448c150fba07a156c246865921f63d9a8d2c8a710b9468e7bc9172826b158432c842c826304d40058130a34304f48cfc11311313d1e09e86e11e8d46362a7918d1cfd467624880faa2bf1c7419e915f1f993ff638e835f1ffa3fcc3a787510ca617447ff519b9ea61f528ccc0a90045465e2e4874ca32b039422a51938c623ba279bc1130a9e3cda8c8d095231f3a9c7ad518d90be3cd48484f379e6e3d6a8c5c6870ee13d1e1708f46a31314a42c45187850a16c28c2c6d30dfd460e1708154a30343cc42e447788ee11428bfc3730a7d45f6176822ea2f71a1c3b951798efe0cf48bbc6871d3945d619c8366a2e7150c2bc51718d0a11328b7cf791cfd45b6749875e9ffb1c741af8ffd0ee145ae1bb8e22a2d313c40d051679cfe3fe6198817b10ba3b1c85647d38272045c17081551e8e1efc28a87d2900f201c4028f39115b22b47fc516582f60cd438d8f76a2c71754307c04503b50e8630786150b6100161d08004a2c30784114515f8ea217447f990570ee145762e886fea2b718ac2d851598e520c6a8abc6370b61455611c831ca22705ec8895153840636ba8a8c8270fc5373e6e784af19f1453e2e98396a29b05cc0cb514b827e407a8a4c59f0df5451e84891459d4e15ea8a1cfa50af545063948774a27f13b41f2513d8746113289dc51d081944e645191379f4a15f284fc655213d44d61f5880e872b011c1ca51338a7610ca854c39f2151434e2a184f708ca0ddc869513181ae008a86bd0d7096944be344886aa25b0784034512b9ef215e2894c57309da13843ba9127833a14fa892c4db09de05ba891c707219d44861f68454a23f176c4114eb7857e3adc164483b9076218a88ec259046e08a40e68022a2370cc40bd90aca23318ac33051179fa63f5288ac4ed08a9444e19a9084a223011c1cb510f8d121132886c47d21d93d167a284b4a217153408b86e1096944260588434a20f20c43e65105802604b2881c34b22031ca43b750ff915a04f426a50fda0fe14fa81fc6dd207d43ee29c8433085a011c1cc50f98a3a1d6287bc5210eb543d611b831ca1e73b1c7b68ff99ff239e2751c5031d4543c60c081a0a1df006409650e38b3e1be2415c82b09613d7e19b90e31ebd420636e9080a1db0e8c22750eb87e210ba874c0410729439e2e8865ea1cb027c05e50e3915e3ce40cc50e181ba114286fc13902e6065286ec68908a1436e2a4857b02e6436642e8ec703293dbe7b7857aa1af182442f857aa1ab14f43ba484986ee418420488311091434e830860910be15e2845c54b06ee422c83050d1828e008a867c7110eb5433629d8454a19713fc14050c991421cd2863c6f5098943162eb83969a2f0ddc68b470387da113237ec7030b2e1bf2757c5791d5e12d2861c147020d43062628edb05913e362a981131fde0ddc7c650bf8f36214a85ec5cd072d42ee34b8442a17315547c04f459e8a054a85bc0a301791eee3ca87baa16b18dc11e50b3809a176c0ed50b18e3a1dba857c71d0ed94286850876ca1530fac2214fe19e6a21f27eec5fb04613f562a490aa9f97102428e87369f2f0fb42274f8d9e8a41827c1c4110a7d3d462e683929e9b073c0e688229e7b31743634f0d8212) (ReplayFast.packedGroup 6 0x17341eb8396952b383c6d386a51c192a4e318887b8baa19821ecc04501790bfe07980f9085d00563bd871d0ee21a1c7f987090ef600543a683d905fe166438e87510abe1bfc2b0855b06ce0b741778a92802b0f6417f85a70b3200542b0887a952722dc48e8915124e233c931892490f7487433040158e3a1dec2b883d905fe0dcc7f984e30a7e166400a877110f649341898df690f71c743bd857107b20bfc1b98ff309c614fc3a785a7004200742cc870b0352061c1b3887b062d27062af85611045238e074826687b307140e383170382007c00680151fe6138c3bd871d0ae227041ec92490ea10f66006801b0ac202f217fc77b152a238c17f86f324810bfe3bd871d11c62a4c3b8868706ce3ff42ad86911fe61c243858a9521a2400c82e8def0936318c74582ff06ce434416e81af03522a6454b80f3014602f402183d91ace34d46e48ddf19e631bc6e884af03e20eec55843d9a37635e442d83d89bdf13b426e8deea0bb174c2eb874c98c71dec1b3871d0ee23fcc384870b152a434480184ed09ba318c6f7c3e301f20f72631c77b152a49043bd871d11c62a4c3b883671ffa156c7f98a9521a23a2c16e82ff05de06a48dd83d918c634ec0f98d6498c708140fc8d2498af318c10281f90422315a631cdef041607cc6315057a0ae36fa6f7cdef18b10f664e68abf15922adc4af83d91f19415e6ad824b1985400e8cb8f7d24893a2e3848cfb0e9a18ac9294cfb8bb20ae437f4a999b2a354c11f8db6952f354c65d824b1b6d2a5638e877b0abe3fc482b4a938ac2196c3a849c19a7e361c1228cac92b30b24080829091c73fcc3bd871d20050bfe3bd871d0ee21a2c7f98fff0ef61c747f984dd1d821c2c3b8836721a209640f4800700223ff42b080bd238e074c15c81918baa1d3200acff30e161dec38e8771032218ac17f9253002a09640f4925f000e004432d80bd238d005600a8cfb0ef61c7413d836705de0b740e28ff111c60c6c804818122be1d3c1ec88b7123a233c36e905c91c733ec3bd871d0ee209ec0c8862b06ce0bbc7f982ff24a63fc411e924d0012006437988e1825e0b1a00ac77b0e3a1dc47f9870b03220bfc92c862b24a60054925827b09da137418b86871af2238447b8b2311f63ffc2ff85d313822c4a470cff30ef61c743b881910c560bfc929801519f63fc413d870b0e12238c4708fff1d161bcc3a782c10ab60b74177895893830f8c1ee80f5238d25665498a99152a270454b895924c711a409e911685ff1dec92b8cfa802b1dec38e8771032218ac9258cfb1fe61c2c17e9263002a493417f925703d1498e17e877b0e3a1dc40c8862b249633ec7f8829304f63fcc38586f30baa0b1c160819505de49740f482ff047a49860048019025d49760038013025d06463bd871d0ea215847f9877119f6492c3a6827b20121bcc926870924ae497c17f8d7b24c219e40c8925d238e495405e801b1ef949865918647162d0bfe17f8d60a4bf1c2c0f4868b0029497615c8366a4970b54925525b83e607e469852598d5e3be292bc2ed06cd495600e800f017949360e28637249a08f200ac015002e3ffa929c5d50322075a928cdb11a9a093470d524f807e35d62ea81d6992700d401c803119250bfe17f8d74a49b00747ff4eaf89ee3aba925c77b1c41468e27b91a2a493471c0d48e75030e3c1a923c5d903a949168cb861aa47f354465c824b1b6933ee13d8cfb0ef648fc13e88f711f6415c2af9240a48701140e9524186ce06bc8aed0d105f1415e7f984dd0ef61c743b8915d0ea23b0482b4cfb9fe613743bd871d0ee20c5c80481c50c6e45748af8cfb06de12fc0b18366a47f1dec1b381af247b065417c523b814642d291bcadb0662294a916c11315e533ee26e871d0abe3b0467d4d3d847e090c1208d3d1bda458c6554ec18abe1bc47608fa6a0433cd40c44cfba042007467d48a982ea22a290ec77b0e3a462a810c55f0e3a3ffc37892370e9537be0ff8d209a8304f427f90209a0300640994cfb89ba06449168fff002e487266cccfb1a0235041528cd89a030a8c1508d0099f737bc67d82a71a7948de26e92271f4e174c916c01f00423ffa911c5d503a90646006800f1ffd06260c48515032117b62f6870c844f0f7411383dea43b04b4011836f097d46de3b887730e163f12850c5450af140462a284690af106560ca82ed0352294a7e3c04909893ea6024804d097d39de8c0857a99531d44850874e91df3ea407d48eb9bb203dc65445178646412a179d1b710bd06561b2835f05da0bcc4b59237032a4214763885d13b20bb4179896b036a3d6c91644438c1a1a0c363419585ba0bb486881b5245a0bcc4b5813d246e3f1c08484ff11da23c447588ef0aca07ac19b833116022b6c3948e9d244648743b786690d222bfc57e870515e2151c231857b1cee217443080291d8e05640ca80c10186276408587950f4601cc1cf84d50a2e110a7e3c4ff11da23c47e381551d2e2b6c3e18323066e21845808e9d0d161a1c346869115fa4044578846315fe48e62a38578a46f0bb40b989d8a46b424c4a452338da648c62e886faa45f140c2ab92279f4e489c7da522d85da2bda7fec3651f463ff2915c55d098948a67da8fa70202489e025812ca44b14ac296831ca447157c7f9871d09ba1dc47da868b0de23ffa8b6c33722da))) (q (q (ReplayFast.packedGroup 6 0x2b04557846508d62ef455d8ac3085a1ae461a4bbf8b8249c46258bcf069e4adc5f28c032551235e2e09271189609141a780f301ee30c446b8c4125422ed6131822e9233071c0e2831e91af1704938834f177e235c12a92b1045d235e5da866908ae2efc3618bcf048a14cc298831f038e0a1446b801d013e09ac0f190792566312a46bcbcf0a6214cc18f828304f6071c2e0824511ae03cc07482310fc6313a46bc0e90cd215bc2b8857317b609ac21e81dd1232235c5eec70724812efe5da8c4b179e09141a7856f0a6614c429292930d72184c30687530dda2f7418f92a5038e16c40748bbe97bb0d3c2e08c4b252614c42928bb50d721d4c376860d0c2649c45e7856f038a08e412d85b1177f2f6c21e8916976b312c1a792728b8315b42e0834f24f92ac62b981b68ec306ec3b047e389ce13ac89645df885219922e0cc510fc617045e7834f0bbe0abc17d8169069e14c42928ab10be22ed43a79298976b14c42b8856d0a4a1e3c5da875295632efc94e45df8a6614c42ef47e3979e14cc29882ab0bbf0c6c12a831e8b833144122834f0526139c2b8856d0a4a136462587910f1e2fb434a8007004a484c01d804700862ffc35c87430d7a0f940f485df156217040dc87e310ae30c461a8605177b0f0c1dc8bbc95632fd45f98bdd17de2fc425783b9156131465e78245069e139c27485710ada3144006800f008a010c62587910f1e2ffc32786b10d721d0c32a85f9230e0b1a628cc4b17db0d3c2b8856d0f221e3c6288c0d17fe091432c8bed047e42dc6034c5185560adc15c92c89803300460a81ed03ee07e45fb8bc1257631425e7c34f0ae215cc1a68bcea59314c42928753058e19540eb528f847e2fb2629c00d0179313e022802298070acc5ffcc3d181a09345f64be58ae215b4358879097af307c02281d70baa17649544bd5808a35d22e0c5b30b8e17142e08c4f18a6011c1cd4bc98b9e2f0e02281d6848b2ffc5ed8bc317fe0d3c93885330a62091407692c305622f225e1cbc325812f3e1a78bfa97872f0c1a785330a620aac5e5c31b17f52f0e5ff8bdb17860aac1a785330a622f262b88573069a096c18f4bc397fe09165e1824517aa2f9c120825b17c90916125824517ae096c6014bc397862f3c5e4823f04b62f2a5ffc34f0ae215b4625878f18964a3c1a780bf17fe14cc29885710ada15cc29281b702d21e445fd831b055e1d4c35e80fa97f72fec6124bff8a6614c427385710ada13ac2b98525036e05a417881631fd20d343c880fb0d7e1af424884970ea60ae415786f3020e0c7c1c981c504aa08dc027806917fe239c011479f8f3e1f8a947d28f18954b1e2e5861ea58b05ec84252b18ada15cc95852bb8b9e4aea947d2c1017e49c494785d5069e15b42b992c5007e4ac40eb52c58ae215b407d86bd0f214b0e2b684eb0ae6136492952c197a64ad65f6824b18194a3e5e9834f256a49cc94792bf8d7e4af62e780fb2577089495c528fa4e615c42b684eb0ae6136495482b3057a0d340db92b7251d4ae601f81d6a52f1b0c10fc21f252d4ade298853304ba0c7a95acbed04a230f2938d27118494ace1a79292a563023c0db52af80e64ab63d487e0a557167433052a98a6214943a992938ae215b43c74bbb97da080c5dd4bbfa5262efc1018bf2a527081494952a78be22ed2604c2670be61a4a5f4c5f303d12ede0f58bf703da0814600929718a12ed635c8ef897672edc5d98be7040e2ed25d9c20d04022eca5dbcc0917d2080c5db52a58a6214bc33e863ca547058c0db52a18d6a49ca94fc5a103ce008a94ecbe7176a082c609529b8be207a294cd2990ada15c43c78c14a5332fdc0b48203178149de534837714c52fee2b8857324ee2fe693a8b1114dd2f8e5f18c0917ce07bc5fc4be3a5322f8c1008bfaa53307d40f68be8a52f17c494ac05f03d14a4e1088bb2a5230aac18d528f8d8603e40b74bffa51e4a445f1820517fd4a460fc81ed17e54a3e5f38c1303e62fe2608cc110d7a3052946c05100dd4a2e7498448a513017c07d514b8e0e452a943c3af07f2126a942c25701da08a2941c7430df14a06115926704dd49c69388c0ca4ff15b493ec57324f70bc40db527983c608aa598c4fd166149de19685710ae60c941958a60a4eb0cdc1998a58a0df155438a906ea4cb014c9324b1186622c42939c5710ada1e42938c351183949be34f926d8bc21812935c05524c949a602a81dea4cf17ac2b785710c561abc34952658bce077a931c0550bc6077a92fc1730a92062a929c16f036d45ce27b9172a49b2a94550845b153d492e3d387f8a493077c922c6052377215c3f64c1fa376307c604820517d1490609f8337100e0b6a91cc3631d2148761508d58a37746ec609820917cd46ee100820f17e5469616084bb057d3b46019837d1da202da8afc06700c6113a87ec5d515261e1433250039db60e5c02082309ffb209c3d54ff38e2a0cc42aa8173215a1f5479a880b1ea6063c18282490e7111161cf845f08893a2e27e8b7a97071b4c1464b738b3e3a3a5b7cb7316de117c5c14b6b88d22daa5b6c45d08c22db25b5c46308d62daa5b9c45b08ca2dca340c68107521132707c38d085938362b090fc9bdf03fc05380229b9313f491c4da789fa0a026bcc5491ee215ea679c4fd08d64692631cca71a6209446dc43d78082) (ReplayFast.packedGroup 6 0xb2280fc5d90ea53dae09c901e94c30cb41928a609d2f161c70c4155827a055474b87bf0a423daa8d1c6dd058d461e39b913b8a2644ea8c1c6430e6546066df85871b69222672085871c5d20d641a8888a2e318343098fc4a2d708f48b0c59503b544b632386aaa21743f422d89fc9e9b3d3411850fd88b2119450c41078506050408350139df607a270bc0d5074f0e9c8964e159b6636f42578cf09a17342c70b84af1c3d382e70a8d09095e382a415c3471e7e404c8a04641893a152c3ce407990560f1a03bc077000201e21bcc4670c820de420450fb85920afc3698290a1db0374845c47f21d90d5613a8354a06303743488452a03319bc22e86aa9fb3168c0e181c50b521a4c1344dab8a9239da54acdab15293df62a891d69eef04f48c14f5f8f0643ea7a1c13f1ebd227e370889e9df7070c94f4eaf865a49d25b7cb6b16dd2db62318b6c9d0b172c3f44e5f8a863aba72ec63121f93846152921c99c708fc8e44c5182e63d0a449c5d71125313e2f5925887b3028c1ec4c4589f6442a433c03310cd235e28188d698830af48e14c358a0a40c2615c7231fe1307e1428fbe982b04648c64c138e220cbc7bb43f588a611441d583f4982315dc2358863110a1ab2607c77f06cd300e38587091f8a3df43b84c0189463bea1e5c4ef09be185c35b83e480c301841e583ac97f70fac7084bf7830215cc39185610a7d2fd61a0801497e7380471f82a31aa92fc6248842e97df140c2ab8fa697db0dcc1b8848301ba113a5f3c36f06e61564247842c97cb0dbc1b885a10b32142424a83dd07be024c30d4be389162eda5f0c36f0b56166428384bf1f4e04a437d4bdd89f224725edce5d1ba21a6c72f4bd799b2341c14a8ce29583125c5db485b98ae2b0442d8d270406319a5e7c33517971d6c5e0c4d3032d2efe007801d017a2ef6248813492270c3c29f490f8e461d42486c90d08b61194487490d9226117c486413586de0dcc09a4bbb8a8a116c1f582f322e52ede1b78371012214341ef4bb3890a2b4a5a7c45922d52b4e1b9837122e12b0662b8c6f1a6a07c46b347c98a861f248b94abb9faa3a9c80c4ab1a346065a555c12f0585291e08c854f1e51242e051823c90930e7c2a9850106ee044c830908b1086056442448d78aae12fa449c4bb07311cee27d88928e671ccc289873a917b46042be47e18a2614847eb45df8fb622c43ae45318d6a1e2a274c2c90ba20afc36986f8848b242c12285330a62149426c92c117fe299c78a8a4106ce0c6c14284e90b320dbc2ef82b50e8612fc37c45df89d20dbc0078bff2582299c78a85310a660914520831b0506242c29284d905923e9c0d7812e89d3299c96080a317fe13a4485824514824a14940825903c23c54298853306360a141418631038a235c45e44e9848a4b045ff8a67148230944858367014613a414985df1556291c3f086630e8629aa3f0cbe717fe4b042b7856d07f2108c2148c31181e171c01c81b90fc22094742837d08c22b02555c24509d22ffc9608a671482242c1b385df0c62028c27384d90d721af43c28c1118262ac421483dd1556303a558c6650ba229ae78e82c88bbf4b045ff8a67148230943188a6b0d721af43c28c310bbe30d427384d907ba2aac6154a6b97fe299c31892c10ade15c45238a6b1882499c3498c350b261aa433084231861177e2e985de95570ee455b4a6ba582291c35080f71861291e2b88573148e0cdc5694a67981a4a3c6034a4186723c52485cc4b06ca0912274c24509d22f8c1b28c0109d3242c274824506ca2eca485c4e917ee2f041018c1489d309142748365176e305246bc5330a6200ec073826d0146008c11e85c185060c6a274c21f183d091627492c1181a09140798bba848b091427492c10b822aa246acaab066e29021cdc0470ba60e6a2e0c5c111a922f611882290be207842d880230b96010c16445c1848a49fc533890b11ae071c14185c11212008a2e0ca6b011e091427480b911ae09ec93f822903ba03dc61885c117ba22f2535c56d1561299e2b684eb0ae61364021808724a5242e93f84e911fb01f48b048d7a4fe13a45de8bbf04aa03cc11448bd8ade15b42b98a6714d6116c53245c18ade15c42b68b5f169e116c5a244e98ada15cc2e0927b09d11f8e341867d0b6113a62e084e925624b0a274c5c1039a073c0e0856d0ae60ac415e8bbd117a0dbc27480f301d2028c3f18fd9036d13a60e088d50a6214cc18d92b706de13a436d88d70c6216c4318836f0382139c274825504b617e495d83a101f6106c76d48bd917a23562b88573157522f611b82b10a6214cc18d85c104b6136415e85251f4e07340e082450ae215b42b992b1036e1f8c08f8023121623fc46a88bd22de23f25dfc5330a622f2a5dec5330a6215c42b9831f15770d345fd45c189b23b3429285c1056e12fc15c824516a62abe5f08c45095e30aa2e0caaf0b82075a557c5d50bb2235e9548c4a8b83012401f92c28a5f0ac418d42458b822efc62088d7189609141a7856f09ce15b426c80f301ee03a46188bdb087a2ef4560852f07ca0f7c55786b908522b0c2348aba955f091446b80f301ee139c26c85c1189630c40748bdb177e310421e834f177a14bc1f28bc917fd14be2b7856d15822abc29784651d9a2aec2148bfe977b2ecc5e48bd68a5f15bc297856d0a4a)) (q (ReplayFast.packedGroup 6 0x212285fd0bf085d4fbe1a0918b0d0e45ec39386c50cae3ffa9f6d1150ee54fae363841b0d814fa62a39259262d4f9e15993e58da61c025e7c17b1eda3b1c38d8bcea7c71b8458d53e18d1a1c8c974828526c14eee09f93baa7bf1a449eb53dd85be0d5a9edc6bf0d7210c21eec3a507b9402e170900aa7b31c1c73c851b109d46be16f91aea7af0d1c8a048a7914e20427d6cf6d1f59225e2ec8700899f0cbc4088817112e3db47d291bf099d4f5616f8f56982317fc60853d3849e32629e8c04903b54f3e7e98152a79b18c432f53cb98824b2c3a953c9a78236fa993d1c1264e076a9e3c6dd1f214f163888736a3f71c8c8fd53c38fc22ec29e0c24d1ab54efe25484a705193f9634893a68dc708647f245918b221b8a9dec4ff05ca46ba057c237015d3a563df87c31d8e218474a43ab87da0eaa9c1c33715ad4dde9c1937716694e0e2359382a3870bb48e1518b8efe462a74ad1ff0a2a42123f0c4ff02720cdc3838e770fc2145474a53bb8e0e3a529dcc06b01f54ede90580fa915f44dc4574f0980da3c229dac5d708594e561789394a7674a6c13753b18c224ec275bceb704614ec630585b0a75f05140b753ad87e202ba8bfc4a522fd4b5e96b885ca75738fc6cd82431b794b5635e92d4a7531964244842ca393071c8e453a781ba11e49d2c3ed08a14e8e95482c8a7431c549cfc547262e3a9439b539d8a8612c29cdc4a9094e0a42990c3ed264211529ccc715272f191439b5395812a3ac29c9c61707b911de1f68476a02b15bc80a438f871e12fa9c8c195181d4e3e302837d271b207c43a538b87da11cc89e5389868e48127f3c5b10c6a3f9a9c3c0f70d91402e08b900aa70b0e8c8974ff58ac23fd29bbc46b26ed45162a4914524bd4e0e2318b2e9fc713940a28fe2a28f15248a3538188d2490216dc27b05b543d677890f500454dfe08984b4a6fb044c848537b801a007c09653799cea02f29bbc45f1691208e2e98822a0cb1ddc38e906496230cdc58853759eb24dce9ab8356a6e3040402481329127012c449536f84ea0d629b6c46b05014d8e2b09362a6d721746d3536990b21fb29b3c1091f39431625f90c51f694d968a18816a6c7196474d53619d1a1d4a9afc45f14354d76409835c820f047c0834dc79b8e1da46e2535b827e0cac0cc53598a1a049c1c54085810a3ed29abc8131e6a40ea9aac7770d0e196424886c4a6a7221c1ab53518dea3c3a9a7c6dd1e1d4d360fb9264a697277408b8a2aa693071c0e28316a02f1bd480b52b18abe4ac2897c0dd225d4d1e06b8ef0a68b4c5c42f8f3521214d0e1a38e9ca683018c0f4533f8ba617447d3533d8212424289dc043025d42fe2e9865e86f70dec85f5107a01e4cbc883913aa01f155480752e389da137430b92e2a6773c8415d8fb2a01f192c997900f0e6d3e5e23c8f96a673053c848533786623f5a99ad18f23614cce2ce865ea66316a432f509989160e0c2174f4d8126185c7a691cc9faf151c7eb5059a1320c12445d059031d041e0c181068b231644445532f8aa602d40c7532d84f60c0a995c49108614ca637b9327871a1312992c6ef0db52146428880ca647146c74043f79cea0fda8c3c27506b93e46322873287170e2c75e92131f52013a418cf91032d160e2c18685090214a4295844d09da1db23e6c7cd0fa220c44529186a1531164854532189c214fa98fc3830a0a3bfc03f83dea63b0e345f7531b8b62194498cc3ef047218f298bc5470af54c561ff87369e2312fc7888fb4a6270fa42064fcb8aa23f2a988c4970d914c3e05f826ca61b13c4415530b8d62450288ec729068e450488e831ca6074c0c29f53098ba60e4a8e7c551239d4c1e37986ed0b614c163cc87b0a6071ca475c831d260318ec1fb52ff8efa45de1a391769e1f140c7874eff86e23bfa97ec63f0e654bee08488d6a5f31ebc3d252f78efa45ea97ac6470819160e3be86850902160c2c44ff78efa3fda979c6170d854bc611f8d5aa5df1b7416e82c2a5db172430c464187d61902975c76100a63c7a44ec5510c960d5c79884379026148444e42358fce10dc11a52e98de61bb47c352e78de23ed2972c79b0fd511fe23f8e9ea5c7024c1f246fb8b3616b437d51498b264522970cd431bd60a6c68152df8be608ba96ec59b0b46186296dd1bd0c314b662cd85a30c354b5e7b6875ea23f013488f52d58d661db2969d05d07254b4615b804903b14b3e0e682c8a59b024c11752cb809246ca4acc95905814b26080828ea587166c2d48660a56f1c8c18f831b14820d843a852b397063f328eac59723a91446318823c881f08c41d092a88817102c288840e96430cc419b8b20a5631bd486052a9846208a42f88e8ea17b0f4485e52a582020c6a950c6d10e5d4a7e2ca85a50df14a7638a871116414a6626c853ea52715c476580a30a7e1c9c11e51d78da6475a947c5d10ba61312942c4dd0ee94a0622d90a082ab0cdc0aa513181ba3a7a068c0d1226149fe2ec81d8a4fb174437c48ad8fae22b293ac3411c410eae1d58454a4e71c743a85271890a1a248705267815209ba92ccea51f01341e37e8d069807300c8bd52538efe0cf41b3524188b62d2290ec0dd04dd475e2ec86fa8c6714fc31991d69d7315c43948eb90639475e34883f6a1833ed428290c0a393070415f44bd8ea6141425e51c3839e) (q (ReplayFast.packedGroup 6 0x52fe0e181c1045501e627c837708b20e7c03c4f2585ca416a0cbc17321223c940cb51eb895247aaa0fc6d3283d3e667cc8152a97b3d741364e8790023a1a6a0c2e11a813bb638f8eed23a952ee09e94b9a10652de7cc8feea7fb00b49fe474b8dea1d2aa5acd6f040a358aa59c3251b6152c624290dca95f3ce488d54ad803a00840c3917ea957167c30f54a9a48e3f1c0e943ab8a9e0eaa7bfc3251efd529e24c8ea29953157c38e8ca8900713244014fd39fa63e7aa52c5532269528e1d79309169d52862e486af0cbd527e02883bf00e647bc30346018b720ee434e837d271a1802a4ec7a700dd42f620e90bc9e17011c785549b90ee181aa4cc5cd22211fc604e843d0fe206f203ac14f005201d2038c051005a16fc1dd80712865525e2838fa6a48b07fc92254958b2e39ca922c5e3077e00b42df93d30ec2191c92254938aba3f1a924c1f30bc6015492446038bc6015430154918bc6180aa47c041229d1c062d28700a91b4e34303548b8b4a1992a44c357102a521e3e18f9e9d2f3a5c7105485819a0f9aa41c2e92359520676684c2a6cf4d9c7da543fa87e05ba9dcc0b127713f1e0268fc6a3c30cac17291e09f1f153c089832711292f3e1978bcf1f1d51fe38d875c8397072c8b9547d81d209b2830c11320c14b5e96b8f5a8f2f1e5c3da80c48277014409d8152a8f715540ba880f269d4fb69978521239d4dfe2a7937ea193211c29090c8a3cf479c9f654798dd61c8c739831a8317153c089818aa8ef040418b54758abe14fa609c173182551ce3e38f351eda217c3adc75b099215eaa38c143068a43c2a37c173065e063c3e38ec71eda453426990ce8117022c0b7546d811e05ba98fc17b1fad42661c3853b0a5a122c790909926b203fc26880b9263e406a1c3c53b0a5a122c1c380bb085d02261c3808907bd51ae1588efca7fb16e49fe546983021ca41a4831c8c07077c8dd8602a8cf0d2c07287750a7214f422a84ef034151969df853ea8c73b347d354619d9618c4789823ca8bf08c411781cd03c243d27b8cf711eb5517627f8f5b10c21f0c7bb52f786464bda9f1d3e3164d37160e381c50641370e03182689b8337046e286971b8501c641387ab00e10fde1fb853ea667164c99951cba53e439a7f1cb6716a61b845714d2d82823f8a319c5710eca18ca671cd2d2396338c6c14d2d9a6235541218d2ca8b7002c1484e039c06340a84dd09b05320a8c69f509b9a860a746f54e03a136380aa2cc33d002946a632a91a88cf719ec89e545785be3cca826c54f209951562a48f28a8a713fc7f654518672495a75bc08b024a073475b53978aaa4e5a9ccc4690af90c7ea1c831ea1433d4c9cc4ea59d4a4282a27c1112321513638a883ca8974d941ac51438992450aa24c7112889511e174811126eb1c1c1969374a84f1c6ca2250f78a8e13fc9b294268397072c42e44cf9022133c4438f6d099243daa22c2e51ead4ed61238d9ca2d345a43ba4f5f891a19643c1855b0ea21d347af853927693ef67de87c6a8873d4c9e254418cae16c2a1fcebd218950f622d90a121f22172a1dc0d9034150e619c823ca86f4a3c2628fb50852141488854358b9a0e62a19c40107760df2a18c699087a11b2448c89103d201942794df59bea33746ac829f1a7d37d66fa8cfd053a344a6fac2a7053637d2a17c6cf0dae0b1a3f8c0c70f6e1fc2a16c00903ad50ae2dd81b8a85314f40d0542785ca3faa7cfc2e51f3d509624a85090b1102062868eff004602041ef4343868600529acc0910a1a15741c18f2109164d641ef81211dfe02e487546e78d9a1b9a08dc0fd023507c60f882031ad1508e6ad8d15053637daa10cc83077e38aaa0fc2b51ce5507607f8186941b150c2a28549141943660b990d90af9506e0b98f7a87c73cd442f857c83b33b8c0ec85cf07c50bce1f5845b0c860bcc2be4ff78ab23fda8fcc3490302440474e84f123f150662dc83bf00ee3ff41be4ea79d4e4252a0bc03f0b9e0762731c4a9094604ca6f0ce631bc21a746ec4e638d421a7c731541580a2504e0138072a7ff16d42f183c30d4618129e9c5b90ec20df440f87e68fbb171c3ee881f27fe06e2631cc6327a550461a4818126071ca42b89302a4cf499c11e50258a0e40921c5c5050715503e31c823ca81b37d46ac82951c05502e70082cd1be5229e388832f02e620c41ac84d3114d072e0ac8f6d0395337e2aa8f351ea6425466f8f80a69f1f1c44d90952172337e084934e993718c4316831c99270ae493f4c8b80be085c04b40379926337c64580371935337e017803319bd50266978d4503f2348a66dccdb053e3522631d40918c6092c65e540984a2093465353d39aaa4f4c63154078e3a156c3bc874ea47b0d3c73d42d98e0e0b6289ac111112943e62b3854522691d2e2af871d0e95134607f812c888f48f417b41cb888e072c26890f8a80b09040c754038b92187aa00c689274d4fbe3bf93eea7ff045c1bf53fd877e0df29fdc1191921401e19690071ec94fe6195813f02e620c29fbc5490af50eae089889481c7038c1d553f58a8e15f29f9c85f1ea64fc62a39398a2bb457417b43a781060e9a70bc0931c2d29861958a60a3170d048c5539d89ee4e72971c49725c53a1635a8e849827151c6095023827a408a7c6c4fb1f191f4e27d87d29e8b13ec7a2484988ba) (ReplayFast.packedGroup 6 0x24542a988b706de0dc415489270932168448e84fb022612cc22c89110a12124c1ef88e700d60bac0a887c11e6a18240c4840320c112ce45b85a1123a044c24c855306de0dc425989110356142424983df11be239c035817305d6421a2d0c49906de2fbc75186dd03561df446f892f17ba314449544b3916e0dbc0078021123a04bc0898d16855322dc48a85a70b321a5422e8be51222212448e8bdd12561974a604135922e0aa42598135124e1e0446f8343125e16844928463119e15244574781919e04d449389170b4224942a484631ff215f22d0c1b5055104d625982a9122e1f242d088b7119e1e0449791131d8e217445c84ff1faa4a0422b813512291e062d088b703260bf466c8bbd122a309c49245a1836624943c081b3124a05ec17e85a70b5616842cc8331027e446c55887d5123a202c2af8fe9119e1ffc7419069125d1f2646f81a9055112ce1548917119e12cc49387c9117306d449247c9925615540ba871506de2fc445b87810f924e4c48a857d10ba217c87c84c711711f264958bf1116e1e040ba8715123a127427b943d122a24ac38a8555123a45cc42f8f530e6e18fc0ba836f0f9202c49954bf182ea2fc47ad891d10be3cd466f4c2789fe537a3c0c45f15822442259c92b119e15540ba89170f02309c6a49393124a24547be84b31146131c7d29010984f1e04467892b122e22dc5f88c2712492fc60ba871506de13fc7ad885f117224542ae8bf0984f0dbc6134781919e245c0078021123a30b44928dc9116e04bc08986950552245c2d385a11a2a1e0449786930cde34426e4c917119e0aa461681b3124930b64958555123a13dc2318c2d0af1337e2a490268fff15c43ff4bf19eb62fc442f4c2791ae2fbc468c1090dba23425dec55b0ada06b45de4bf18aaa0dbc1b98f351ea6063c884873692630dbc1b9855d17e122e67a98f350a9205d438a91b1287a1cdc2038c268fff0d0c5de43018abe0dbc0078021126212fa154c3011212245c154891d0ffe24942a188cf19be249c23188b90af9337e154891d158222dc5a7d18f21052aee19294da8fff0c043ff88b715822f923ffc301122e2424154891d09f6521c46742a986de0aa449288d717de042436e87ff1256233c468c555212a1f444528f808fff06c45ee42a98a0a2344154892b2726245422d93f510be3d4c5608f7d124d0aa61b788cf0a92169c2d585a10b32157c7f484bf1f4e3a0c08486dd1f3a1f2c3ff82a891a322dc282836f001e008446881091576157c498c9311f4d2aee27f892b0a8e4c5c40d88ce91a314141b784bf0986233c2a0855f0dba3d6c92c892a8603245c1b7830111a2337c5a7855f124e2494488846309fa3e3c45b936d10be3cd4467854915763e746e488f09f1f13f41b78507119e12fc2a4810910364db26e4c109218d20ee808883b21512d3e484830111a2337c17e8917124a249c48e846322e6217442f8f6d1e6a537449785710e3a233c84188b7169e068ca564b4f9222245c1b7856109362d3c48a4cdf91a20c044938917124a2444495846327e63722616d0a110bd234648481b111a12f761b7800f00422f72468c36f001e008446788b711a20b9409e94b9123a2f7646b8bef12631bd409648d1919e22dc49582e5027a3faca5c881319be2472259c7150ace0fac8e843019212245c1808911119e2f7446884b30b560bf42d387830e5e15b448a8559035652b2259cbdd11a21e0c49884990ace0fac22c8f8f029a24ac2598c2d28f53e3e468878309320dbc45b8d49169e24725eec77d11a12ef638e94ac91a3126475181b1116e24747c781ab11bd12ce2a98bdd116e24741bb84b2860324444848917124a13f418092811173217443488191d8e446c7f588df05ca068c45b4301922e0c04492443f9b3a36fc1218e408603117c27e82fd06de169c00e8915177a124411e940511a21c542a3843f1c6a364c45c878f06020d2c70c540582ea15246c98db50502217c79a940499a30d2c06c826c887f159c71a8e23185a36d46c9878f0482090c3438cb91c5e1cdc71886b9113638b440783bf087e31ec0738cd0a72715745f04cdb91ae31045f7449386de0dc428484932725336638e85710ac252b214dc29b19b20a6414e8cdaa81b2174940509ba1365032457c8af20d544ae895914c917305ec0ba88b8a9bf3fe494049318e361c5449854dd86521d7638d866f0eb93cbe1728f2ea90f420c08994870f95536e0bd8f7aa9b30b94a5c54d784921cda7cdc1731f36411a8bfc72322fd53160898f9ea82f141c25f517f8ae606048bf4d498aae2f825ebc50729890a6e66c8bd7052e0a6c6a44bb7844a505a486c457176e243233bc5250a4e46f233ac72329ad163e33a858f0ced535e8048750a9ab157c7d354d38ab21622a68cee11f554f9e2ec93e69927088464948838226220a652d3170992433a64fcc9f194a07bc64b4191857206440eb484ba0a2212a6b4c2011ad1072e231866f0395533e2ad878320be13747c254cd8f063f7aa65c1ef1b5116469bf90610b861642a64c53b0859531e0889090a61b0d240c0930d28753dc61728f709f430b947d045838efa160a884c63f2211531609484c2a98715ec2658844900f04fc40382d89f930cb487982e51f9153063218888a3a347447be4fc180863f040974f8d82723e327d4cfa92381))))) (q (q (q (ReplayFast.packedGroup 6 0x1d0c27444a58c1a1e5207ece991d62090460284e109c6129407e881d0b7903f625280fd1d62090460284e109c616f47668bdf187e30cc2ea8fd5185200bc34f81d70bf200fc12b8bb9293e2f6240ed21f1fa9129625285bd849e30e2252c0fd048230140e280b10a6a129c25285270c623f5495d85bd0c1a4ec435d8ecd085e2ee46148c2f0776100c55645bd989209046028a9307f2464c7ea85f1257603f475884a30e862ff45dc8bdf187e310c013934d00a61f9c3f5881f0f5222346e440fd83d603f40fb85bd103a3ae407e45bd81fa07b45f580fd03f207d40dd8eb101622f7c60d8c39187e30cc15582b90c4e179c7f08c17188630a436685bd095e0dac429882510cd20769278bb881fb03f45fe4795838a129c2528f8e81fb03f43ca85f117d60814619479581fa07ac0f4805f17d6080c5dc40fd83d63ef494a8bb9200a09046028fbd1faa2f7c1068211005e02c461c8c43183630cc15582571fc2305c5ec8c29037e03f404d805106d612bc3ca881d10cd401615c8bb9041a306a7f0c5350946149c88f8ed707a210ca7eac1c5094e129431885d50b613ef62f88fbd042230ca7decbb90b2607ac95c4f8f8c624122773c1f924c53ac67588e989d7307b45f54eb18482301412e8eb09b9301cc6e48c289d633ac41558241180a096460b8c2305aa2ff2758cc1b0482301412c8241180a09745fe82cf18453a661258bea9ce3083c5684e5b8c5617443a1865e9c0f17842db820f1dcd380e9c686049b9f3b949a64dc9875e3b5a411c041104507ce2dd81f30bc618126c1c3c30c0d32561df8c949adf129c25285c922b5359e02880729ac7128c254913a89af135c94c431986fa0c642364d4981f64aec6314d278bce49ac9b486729a431ae469092bf18c5348e3f587b7018d348612d8ca7994e348465e8ca38486328a690cca7049e09046cb4ca79b72329c1248d8289f313e480249139c06384466e82a31a250c4618889129a3f04040974d1783024562267c32f099d3366394938895a72b4c9f74c95805a4f4a3eec02d283100d601a87dc9927152486c4c8f804e4a32336c4f70cd932362aa93c48fff51643ff40798a9601e2645c4fb20c131d62df943298df18aca50467b89f64dfa1f9c3f30cf531ae01f8c8a97db2fb409a4c67807e324a632c0ad26012b4e569813497672ecc09a44bd8abe12f262cc55d264d31362b79320985b061475c4c278aea442a5fbc56127512fc627e936c97cf024c9104be58a9244aa5f1c13f032d2f7602482b703a52ef6023839b0852485c8a7438f8aba0e3a560cdcf1bd124c66f682d51c0d249e0f5861a83fb07f44938e99041e0834633492783fa31946b182111add07f60fe892703ee07e463a492783fa31ac0ff8da883fb07d40fe81fb18dd245e4938917281207d40fe8d34924f249ca5a82010412359a493cd231a42083c693491783da07cca6547018b2a1c0248ac1d503a61654488c009047924366478c9505323232473c597214522e63bb91aa91671a44a33476386961a4407291e728ce1d8c8b448af89da4332424c71d0eee1dc2401c27d066205ec09f82e1226a477c28988028b4f0bc4a3644a18b4e1664250483b8226324241bc8370fa24cba3e4c66f22d9168673885a11cb50af67d382bd097d1e0615882b3098919b608990d68cd7137ca1d465d8abe45fa2d0c4af1a3d12ce278943a8943197c5f3449f866e1c1c9459076892702447584445841e082462c415989fa42a40ac940c86f30c8c8a642f385ca467a0a8c4ff1fa504d609a836f06e6129447d815105e6237c5fb892b119e15540d581a3124a22dc7ad885f1e6a3d4c222849106f2148439b863f265610b4058855d0312044c48e444585e6237c0d58925026a23ec0d481a3122e249c231849286f7137c18043798a92337c0c7891d016224c2179c2f3116e064c0a8813511f6245c467837906f606dc19e801512561ca422289250a92462c49384632156217c7a9817306de19148488cdf0e66042448e86dd245511168c7892486f705cc1b78373091e15640da842f121202c47de836f03160dea1bcc92f05e622dc0a8836f06e605cc1bc8925091e15640da842f121202c419790850faa0eac79a837b923a4bec0c4437985e622dc2a483791d8e21748ff437982e639e449743699fc2217a179c151122e06c45f18925122213f422f81af1212233c2a490430af1054648b891502a212cc492890d0a8a068c46f8369122215f442e88690fb643cc4978ac1124e068c46f89250a8a0de45fa892b05e602d4467437992123a2446743698966249427e8917073e05444868915026a23ec2b385a10e520d1c1b48fa3231624ac484882b027e4fd4382885d1d8e4c8c4274369826a23ec48b891502a212cc2d083470e52249427e839f075e151448683eb1166159c1b78369124e126c808883b10ba217c43086690cda19ac0ac88290eea11141bc87050186030409f84d5093e12841bd8c4c8b43249449784fd0a8a39da259c1b102a322dc48b8151124a233c25981a911be245422d8fd502e6217c79a932e8967245448b813511f60544492845b036e124e0c08909116e24944678fd510c21f0c42f8f5309fe0dbc06c8345034204f41728f9f09be13c488b8109123a130c18086dd125620ac846892e855312bc6874151919e05440da890882a3) (ReplayFast.packedGroup 6 0x74a840c28b0512169400c823ca0d3065411850618b26438a826c2b9248d41262e7861a9b531a3438593d69a8b04e427f8be49a6b1c8c87a4c8d850a1b6a453c8a7040e083469a48a79b52080c6a248518aaa229c428946f0faa3d4c1278c8c90a305cc4284197832e29227bac5471efa11a489c488d864a3dd444693dca0870ccc8fb419795362b2c2a3833102f604fc4e6819722363dec08487d51d8e2b2479a8f5310ba063c2a38715217215ec9fa87370dba13d42028fb7157d40e636e8ff2a04f0cc474487d51016513413d8f530aaa3ca40848f3325de3e02811c3591022205c652cf6d1f4a3292802c2f105853f86195832514b93f561928b229f7b04c468f82c09f1f276457b945514a53e261718eb09eff39d478e4f478abe4b9a045c2f101153c260bd832726a5345e1a48d169d730acc93f4eb192be0b9455447e580de1f949324ea58b264aaa70fc1ff100530ce2b084329007009c97547d98aba429a39cc561085d1c9e09a92070d250f8e0298761078600a478f427f8a920f8c0c441b3890643820d6c27f035a1f6439c8c3303661c9c4014e0fa37213dc27d89a293c714e42958e0e8e4f06a41fd427f836a0fea0d6c7d912d606cc619873907f61f6413f922d03591c9639287271f0e48320d6c96b035a464457b41ad8e5206b45798a53246e0eaa13fc3fb186606cc70f89e30aaa1c9438e87290a562bdc0d6827f14a6042491b889493c7387c1fd87d9186606cc39c8969035a4d3c76389e29c3f1f644b583fb03661ce40d48ccd14a537f62819226988b45741b34bc18386071413449e3a2362522401c9e30222200c6a08a7c93c73d544a949818222200a454c007220905664d1898f132e05644c948a594e221369f985768fb306bc1fd47d188d23a947be47cb823204444c04797801243ba1fdcc3303661ce43ec87cb15c61c9438e83fb034e21321fdc1750aaa1c3c29588a9037e141c0848797031a217c3e387d1114a1cdc85c86dd16b6159498b93f5098e13f44078b3707f63ecc5a047cb986606cc39c87d91bfa2f046fe89e3186606cc39c81750fb21df44c38b6110fa1f2c3e88847114a311485c8f7d16a61b745a08fb3166e14048114dfd8fb22b8a5e0cb5b289e261a454cfe315c62d4c45484f716b5278e39487250fb21ce41458f8915c521367aa8a6c8e731f643948b0d1bfa1ca45918e1f18661ce44f1877f0e4a1c9c38e87290a56213447b88fb12f205cc28381bf021242443e38ec7215a0c8c343889f2419278e5e0945d186521363948979034a297239ccbc1186606cc38785550e5214e429589e30dc2046427b84b51cbe213442384570fa222840c48739016218fc2028433162d37f63ec8729161a1ca456d81b3186637f470fc729036a2c726fec7291bfa51744bc4dfd8e4a1c74394852b034a37f470f4e9994ba305458d4e1f8aaa1c3c39a87370dba4f8c3218a5d0a0e2c5c0b987971f66217c2bb8b129bfb228c3e78a5d182a424458d8109037d37c60d289bc904b0b844124dc988d63c22689c11713e130ce3ec89f518662762666c17b266d30ce0d9872913ce3d54587c1a91379227e99f8bb90d8106ce38e8a39161e06cc0d28c3283671c7444f87d9161e2d9c38e81b31751227e38e889f15092ee62e685cb1f4d227e587889f0e3a1ca45dc87c71e6a3b1c42f93f7099645341988b2697731c9438e852b02e642448268109037e2e7a587cb0f113e333438e872902222c9c4018a84961f333444f87d91a261c743948b0f0e4a0a2c1708bb89a2733340d6871d113e51745d44ccd8e3a269a61fc4f7173d30ce3ec871d16cd306e2a48c179ff215da5fec4ff05ca2f661928d78913f1c7457f47d98e3a067c57f889f03461f625e0c72915b52ab61a58a5f864a388244fc19f113e294c38781730aaa4fe474487d51e6a3d4c0c78937849e1cda44fc19f13b11f66394819f069e0bdc73d8adb064a2ab213ecb99034e29e20cfc19f04fa1c743ec84ab0dc224da3ecc19f069e227c3ec923d113f067c13e871d0e521c94387852b113e0b7c55649378dfa387c3b38e44913f0b740b18357037e20444098b1b144e202479a8f5302ea0c0c2aa903921711f6617b8aac84ff140c78841bf8a0e3c420cfc3230e521c941458f7f113e1f6419587290e4a0a2c191871d069e14f42958937033e06847488143244e3c4417b82df1bd606fc08484bb04fe0dac6fe419f926e0c8c0cf853d287524de1958936913f0cac44f89378e52297244fc27d0e521c3c49b89e3113e2c724f1c729163524de16f8729069e069c098893713c625d408882f71a0524de098827d0e3a1ca43708f47126e046437e8d128fb314f4394832b09be0c8ca1d8a5c8f2f1554387852b1e6a3d4c0c690810e6909f63cb87290e3a09f4195832514bd09f63cb827d0e521c743878bc1164e1f647444bc18e3a2a125dcc2f710492ab66fd87671c0927a62ea921090cf42fc331479786961ca4392828b1efe1ca438e8b2684ff0b7c6668deb1a0609fc0968025008600f46588c73013601443cb427d8e521c7439289e905160c9413e8df110ce0d2c4df488d90122042433c71d0e5227a413e83250e1e05ec18194af1019214e047823090a30cbc5e090ce904b09f46f5481d8e360ca41ab8f592286205a3cac71502ea214418245bd894e128c94144e98592)) (q (ReplayFast.packedGroup 6 0x125c363825f0f0a125c3638659142619544de8a3b220a1c7c8858a270fa62764376874f0a52443471945178bda193c32a8659035202b40e287850a2e2f1c5098c6518ce1c7c376874f0a523524357913d1c67287422d8e329a931b1c730825f08b6443450e4c67919e4ec479e8a1d08b638b2632c9bd119e193c32a81c513b2402c513910b276244143634bc78a2e17b432c80ad142617b405681a9027a2f1c2328a04978f1514327865509fe15e442e885f1d8e18245fa81c50f0a26f45028a3b119e446c27c833713ce289c0cc910b017e0ce454545178bda19640568a1309fe02b42f68659092e121450e8c65026a1acc35d864f17ea19540d4813d0aca4a0442e8ec7178e28141cf8c670a2e26f488d89e698cf3b1c4db93d9145517b605684ff0f0a1d3436e85ed08ae124424b848501ee04d46318a4d0d8217ec5278bc50e421d442a0855f0af2217c3048a27273a284c1bb89fd178f01e45024bc58f0a1d342ec81c50b6218340eb924700121bd4a1c8cfa949f17642cf85a522161bb48bf91c106ce0024a1c4a4d8f0a1d342ec8a4d149e1bb457ad15d2019293e3c2874d0bb24562526c785221645622f6c7850e9a1b14364912b04be35241e7c785232e18dc0e28bbf014616c4983823d22ea442c8ae40ad9cbe193c32a81c50f0a02b478a85110012007405483cf0bda0d7c545910b21a20f6a2f6ce5f0d660f3c05685110012193c32a878506be499c252821503ad129678a9056879f397c056851100123c5432a878506ce09541e786bb01f208bc1edc1d720ad0f3e72f80ad0f0a0d9c12e8511003200440d4814b015200740048f151d96193c5fa857501f6437436392bb079e17b488586cf025e0b2452643cfa576193c0e283cf012e12943069079075a442c2878a4e879f4aec9d883db079e129c527d2c109e502b672f86590caa193c05684970d661aec242813518ca145c27f854908ae15e442f860910ba1e140d48723038a293452790d106be0ab411b90f914e6013c86b85c103ce16c2539c7231e5517068098ef10b81293e7638367064650e418491d90012006409782c30dba19ec53c4a4da2ba0d9ca1c8a41107700248d990568a2f1c8c0e287850abe442c61585b1218a50e48ba90f903c60be2056c7851cbe193c32a80ad221630ac28b81c504be1b1c8ba80dd05f204d430685b08a2f1e1488581c50c9e195428b8bbf14822a2a28bc55f1f9a30ac07d833906ce0be42238c67010e2bd42689478815b1e140d48e5f0c9e196428b915b20ee50e40048019025e02b48d98af5149e20ec52640ada87202a41af80ad061206a42a482c30dba1d2453980b5178a044c53c4a739e8a29ca5e2cbc7178a0c4283bc7230f0a0d9c83b915c907702d441d42ad8e460aec1568aeca2b71e1472f864f0caa19640e2915a8a2f397c32786550cb207143c2851722b72efc52080a307b245d478e80e91516457486bc723050a1bb4a1786da951716c4882826f0be21b1a28bc7231cbe2fd432c84ff0f0a145c1b382dd21a22a2c83bd0571e570ae41558aeda0121d3a545c173027204c49118af515163fbc86b87bf016a3b1c83b8aec95173cac5454af582223374678824b19212a2e09c91d923be1f5c0888db10f86201457a8a8b02ae07dc16c4e5f838a1e1472f9173231e243c3a6852923561b1431b825f1b12456c8ba51ab8e9a115c6a283230cea3b748c8c0f718c5463e76591731cbe07143c2874d231e464422b86c50c6e097c6c4825d22b60d9a8c8c1930a9213fc2bc8d4510be0c8c79a8015298e292a8c7c7850e9a45cc72f91a90dda456436286c108ae125c6a2832306ce33ec88b917e99f70d9c67d8c629cbf397c8b9c78522e5431600480ab0f2e135c86251738abe243c3a687510dea1bc4a0780090146076c6314e5f8f0a1d342a484ff0f0a1b7472f86370d8a115c2bc885f0c1219ec8b9517fa1a2187a72fce5f22e706a453c4e5f8f0a1b740898e5f08ae1b1412f85491e89403612e83669e8b044c09e905b1e8a0b74035836701f6210e051943886f304e4806867b05ba210c1b38ec706f1456e895930722b945660e29104a2871c6c82c5139a23629e289acd431b1608fc6d2512b8d8a17ac364511781ee4e1c2f586c4a217157c38f86eb0e9d1fc631487f098bb36242428c5d08a136261b88d89026944267e19436809f03dc07c8497009d441634481350fc543e636390ef81e209ba871c64f0f0a1abc13780ed01d2037406a813500464ec4027d2d3009d4386006801f025e472286cc1730272435ea5b818a98a7006c62946418ace190279ec4851e79433e6de8cc10482366a85fd0bf1b4943362f8826ea18f03e45db86c8a17f33c414b8da0981b03ec12f86c4980f09046614bd3981a301c1208bd29947365c1278ca2a173006400580bca153128ca3a4d8d8c3e1b1a6c4c485089d3616006801f026533ae2838cea94af00ec05e4a4b94ae0ccc19b8a4a929341640d4894899d7157c8598fa929a9339e2af84c499cb09046768cf7053233ba56ecadd19ce363414f8d8495bb2b7467582971b112b76152829919c91e7e7d48fa68dd31e7c3744a5795ba06a452b4f078016041478350a79eb625e22fbc5f7237a245a680c0091a01428e01e812ca06b16542cb9035047941660bd9059223542362ec860ea10f08647a05083807e) (ReplayFast.packedGroup 6 0x147e02985e323e1145e76f926289f342e414644a586e63622226cef504f110261208d94801f0efc70f4005800a003c0cc92bb0812015c1af80fb194e10343578268881310243c281990382465c0028449179201140748bbf0c1a086483f8f67017a0294226874d0d5e09aa226c1c120fe4c1c376864f220a18f2224c785000a11061ed8dbe881b08641e744098f0a06648cb8005210e183c6df8c0722ea199c6c58d61059a361a1edcc071b390f3e2f893408403441413441f583ea080410f83cf1b5e07b46b943cf83de35a20facd4b1a7608340fa8c61043e34aa1d8c2011a9634ec1068c6084030ec463b820118e10ec61039152875b1ed43dc87df10b206e42c583798b1a19ca156cd93047e36d20ccc0050f0a02ce6ce92f11b7d01e61b88373089a04d2007c0f7001d015e1118bc8801f1aec65380058f0a003c3a6800500f2015c6318edd067219d203cc785001e01e2002c00f0f0a001403cd3870d8229346314005800a015e3c2800f0e9a03dc88b83cf0d8900163c285fb0332003c3a686dd035206d4002805718c64aec6068497090a0ab44cc8991132a01e44c6404f9b4a32c41278e00801f013c3278bf50caa0eb40028057038a1e140da81a906ce0c8c5209439001200641bc8199025e097412a800f21f6075c05986bb044a4eda1bcc785009e45d2156cb99145e0de453e404f85ba193c32a83ad00ae07143c283b105da0d7c1ed8723185608dc1568a7321ae44140278a8b0d8e095c87181e785063baa027c1c5075a435c83c82370f0a30ac39181a9036a001402b849701f21aec027840910b6079c2e043db9e2a1e1432a851100120f6a204cac7148a27244ae8abd1f1a2aca1d8c3ad038a45740cc833907610eb61b88373026a1214887433f81463c54a078750833306643c28bf5036a00140d4835f1c420be65908a5b06662a020ccc7850abe2fd488581c51d9606d4002805706ce0c8c12d833f04ba09546c4800f23521bd47f890c112b241fc09581d70c1a02ce363801d81f208ba007c2332102003c00e897713ca2c54a528a5a803b20944d1400f94a22bec8a18ad8800b1e1400e855f001e1d3400280b3092e0664360919701ee318c52786fe833300742af80050f0a2bd2059c7850e9a1b14364912b04be0f3c07d90c718c500163c2800f0e9a007429481c5000a1b14895863704be36249834005800a1e1400e855f001e1d3437680f7067233ea002c575003a157c0078e0f0f0a1d3437691a90dba02cc002805722b21b1422b84970a9206a42bc885d10be3b1c79a8609033205d4997911b129906664b9897509f225c2007c01d0abe14a42938525000a15d402b87850caa1d245fa81a9001e3c54288801100120064054814b025e066425281d724ae43447a682c30a1e0a4443784f30b3e52c41d64199846642040ed8df512de292c4b0871b1291003e32a87850332003c17c81db20ad0be6007801d0e92193c2af878505f20d9ca1c830900322aaa17cc1990f0a0d7c5399056801f06a43278655003a157c2ba8057038a1e1400380090016003ca1c814b06ce402417c828505560ab483c9105009e0db4363850f0ced0be600e855f0f0a193c00494391889066600e864f0caa157c0e28785177e03dc52080e922ea402454590d1050a0be200ec19900ae1e143a8801d01463c5420680bc803b066400e8409081b1e148ba83390ea21d3c0e2800f0762003c005878522ea0ce411b864f0caa015c0e286ed18560ab415c9105009e2a2c363825721c510263c2801d22ea06643a78751081a1e1482b43b18caa1e1417c915d221641e4882860d03c643e200ec78503321d440d486550e9e071476585110022002400c801d0156052c26b83b1092e121435d80f908120f6c0f1822d045e103615c91b287633b2c3c287510a2202ac26b81a9002200640a580a9003a00243a781c5276e43741d8809308861026327865520f24c1c1d684a703b64b0436a43b18ea219540eb809706da41e425392c10a7d0db6341860b0d8d06660e287230e3e1c84a0780110012006400e80a3033241e41b686bb2762183404b93b686db06640e28723281e1c7c32a9159003a41e43a080190522028c0048721000a1e1436380f906da0d7c12a822f03fa212c48a909b12ad0db693381e307b50666391940f01460074390871f0f0a1d340cc86c104ba45643788cfa83332f1463140b3800a250a056c0a314ad015e3c291fb0922196476586c524763fd2002c0ad0bda196450980ad035217b41d886dd17ea18fc09e84ff038a1e142a28517137a00144698a2b00ae15e442e885f10c23b1c41487c3223627ac3918fcd0a5202cc5108485270a1a048878a0920f213b48698c8d269502ce88d89eb07d6102425791db22e9015e232845b14124e1451040058c7e13fc19b8707144e0014232845b140a4e1450e4005893a15142b285791562217442f851f0a4205dc0bc8ec71eda213c414840d033211241ce836d081202cc05f80570cd21794220837710d622fc0024517815a06a42f683b10dba2fd432a8659038a1e142af910b1f9a3b2c28880a918ba26f451d84ff066e279c50e92c51ef24a021d8c5ed17ea196431f80ad035204f427f85650a2e17ec3e989bd140a284c51d854508ca1c1c2bc885d10be3b1c4148e790a36147c42783b108111f4e5fa81c50f0a))) (q (q (ReplayFast.packedGroup 6 0xb2410e826718c6028c05e80f7008e089c0ac811319e23374564c24d1a1d2b1e2558abd825e010c63144138826108429f46018bc21802540c6850269293e34881351f0d081e1038d30945337ac6b682d51bf528966d28db1059e35924cec32b027e20c24b8c3592142204a477c197159921fe08c887e90a3036c7cb480584f6092418347d786563dea24fc48f29a50bce09e82f2870f0b94a44435384fa23bc1c3849f25fe267458d82e5064a06aca678a7922722e7c3ea8ec70e2a3cd44089059236209041a9449f870e23bc13e800512e2267453c8ba102e604e4197914d0faa1f6c79a88b110a22e7c3c1849f1ed24cbc5c2449f96362e8438d8a79065e04e48a687d5101605cc18282330fae20141a682e505b241ec24f4971835623be1c388ef133a2e644a68ba091df23bc13e9075000a4c344ce838717322ff458d48ef870e26745cc905314f109f65cd897111de15d4002827d16a6247e7448ec710220cac9b748ef800a2d4c4b88b99123e1524234857d10ba3b1c74488ee933f0d1c3bc8e9d25d23f3a069c0d300d1266e38e87929333191c05a931292e326744b881ab070e29e44c6c2e51e6525c65cd899d070e0b945cc84879eb602364348819230d02262458181287602bc26f84ef011242ea041c08d010634d21c2c509090e0e124a7c34709061a4481884ed22810e1e0028b52870b0f941f084ed070a3e1c9eb4177870e3bc2002c1af036a289c4cf8005131a266c0d4898d1332293c5c28469133e05dc17e89710aa622f44a7498d83522e640bb899f28b226345d0427f816a09fa4cfc99d173e293c5cc8b851eb61f4442f4899821222624bbc5390a760c6a3e8cf531e6a4fb20bbc17716350d0e05a92f482ef0d0c0bb8005173d0d0e5cc81771c1e293c5c287d114522894808885d1d8e3db41a1906b14550d0e1a18a808fa32e640bb8e0f149e2e143e8899b133e404442e8f6d17ea47723e8cb9902ee25dc7ad885d1d8e2e7c1a1913887ff05d49974177944e2c6c1ff8b99149e2e1470787d10efe06a40bb47d19c1e1f445cd43ff944e2e645278b1b133a1c540ba8565170a15447ad885d10be3cd47a991b10e6e0ffc623880e956338041268d4295571a746db4a4f836a293a545cdbf06c636c2540d11b136d296e1989274949f0fe448f8b98941b0b84681491f944e047608e81a3141904765c2811d14b6247c5278b53102e0c941ac8275173529ee2958539085d29ce3e38f351d8e217ca614a4b84be03ea48fca4b123e4d545a98a79204e2e7a48fcb53123e29e252dc1af1419293e79c9138949b06b48c54a4b974241c453c4a0d933a283408e8bfd16a5283608e899d1eb6217476381a9227125de8398ba083eb4cb416141778a9215ec42e8ec71eda446c53d411d944e047458d40cf83ea245a057c0b907e2061406780ae823b04740bb88ee92431944a2048ef834629e238bc463226e205a0bbcb8511de15d45a981770e2e20ac74489211d8e21749fb84fd27f22dd413892e315911c5e0b985490e2e2e820bbc177208224862a48e891d8e21742be8b9b08c63f945c9491fa8ae2bca0bbc32b02e615244438e891d8e21749fb8ba1099213f40bb916d16ea19643348489205e2b22477c1af0239230e22a813491830fb4348911527ad122624492f28e2f39dc7e88c3e82ef15243838e7722da13f45cd86690cde2dd49c58b92823b2e1438b8977133a23bc58d8b8509fe15d408e8177145227c498b885d1eda3d949868a2a82ef047409e84ff0aea3d6c43088690f8620640bb88c111860b940ab806b123e4c348c38b9c923f06041a2943b09e242240c083452876051c0a4891f1242268606c919d132b02e483148c38aea4c345ab48c19eb621747b68f6516a51eee1179291045905de08e857516aa25349868ba2823b04f427f8293132a23044618a2913e226dc98b82e506563a5442e904702ae3f5c763802902ee05e49ad811d00a21eea4caca791eb621747638e8916a523be58d88ef144d264627790f091df06a44ce8b9f14f226344c88f5b10be3d4c79a813d09fe436c05f8ba111de3f9409a90910212265436e87330c8a2e6a4cacda910de0ce460f91c31f0e52f2477c13d09fe436c05f81731eb621843e1885f1e6a152409e84ff15920b9c0ab806b00da2dd424588ee932345e45d0497386ca36fa38bcb8512e61c5c5134961865a0b9427f89608e2f1c5c4ce494d85ca253238bcf5b10d220644c88b5305ca461c5cd42358e2e07dc11a926493234d545d08fa116a5253619684ff06ae2534a224973963606a44b9899d131b1f8453c49778aea383c4ce8a271eb621843e18f7715e525d68fc946892e751645d04971934251644ba496191a60d6c4a6c51326c9132e16f83251af23fac26584c91d0e20424a4c34f2619234e7b182e51e591d7619a875c917f007c0068163025921be0e281c71ddd209617b89128fbf095405947d38382071467147cb838e07046fa46ff8f96344c49c46d5941a15ea33bc3450ced1a0606b83ed0a4919de34492188cab33bc6d6829f1b3d18f66ac8dbd049633022f2c4a324264de2156c2ad1aa111260d780048333165ca5540058f0a00142248199008a17b48d481d701ee03cc2f245eda36647043a645e58d921b1c8b182ed176a495a2e0cbd505da458a2c6c1f90a2d149600380110179) (ReplayFast.packedGroup 6 0xbce0448bab05e626a473f808910ba3b1c74481a3150d0bce04482f317552e768828373232a04d25cdd06b1e9222ac36e880b01c52e1636e92fc96af181c8f7807691731c4445c4b218d6a4eca071c1750e360ca40718f9c83eb1c1c8b640e3821207d206fc7230ac2038c778802301be313240dc3771c551f2638387c88f8315847d8473ba07e0afa38cc4750e051b362a7873a8b2315a424e813d09f61c1c38c87bf109e0cb4172880105b217a479282d70d9a1f043048f6d0a9e206c2c88f628e771cec864867a948f0394a3848b985c63d5a41cc1c3038208a225ac839096921fe70083511c35206e08c881a8e3313eca6245918e32164240dc2df26e91f5e7b68f3520763d8a1c3c11309f60e1a092c181068a50ea044c089036222e452381250fae04642a784ab1cfe206c74c47d790fe41040928a471172305473f8a8310d2206459041259172049452981730fae291e45c812515ee291c53e4b2185be461a579c617262121fe45c887e95b31b845d4487f824a21fc0b98a4706563dec57b487f94a629f443f8a84958f1df47ef4abd85c63cca092c125036202224b8ca5d150a2a0c13a8970950309d4568493789ba13c42d348498dda307a092c8b90112153c42484f70af6217442f88691d8e3cd47a98819024a3f84a25936f1d122974541856707fe4d5453a456794ba2a1438a8937234d04965408567068e3e8c394808f157a0bc49a481071d12237c541945f04ea28940f082191a6a04949ca93a2957b0bc41a393491b52041c278814502b645043458691026a34d498392ce9503041c7a98f35069e20ac26e84f11502159e7448a4904e2159a540c08f0b4e022c084903b2122062446d88df150a02c405a920b272e29d407d849115052126491892514fa05cc1958e89027e1f544188f351ea609c413a932f031e2b2c5d28b890162093c047868726aa12445d487370e2a2c7408393d7276e1374278808a844f089c54088489173068c0444765864a2c72320ce2106a238122b3c2e306b9022e092808a8113159c3b2896b02320d3c17b923d095604c404488150c82269a40ac4ab0e621b8468346418ef234222b3c0890eca20542b394cf134d159e3b288151172254c74487d510163cd419581730112160c4cb85670a9e12ac24e8f29031e04240588499157a25e438a944d0c821e7413d899307d215647fb842f1dae468c7f94abd81124bfc40a499b864a4dba473ce8921421f5240ac765134a02240d5891f12a51d9604488b90eca4bfc40a4765827a3f841d58764902b22e48f08a83022613ec7cf87c3102a0b948c348b9835602223b2d4d914b902263b2808912a60cac2fa47658112044c2558e0f1fa61d92113c7291171022647384ab1c1e153c4d1857b10d2206442f8f531e6a02241a79075261a269c4bc82270e2a1cdc192824f06b1239e044834f113241d49864899827a0b948cf8ad88ecb39fc4d191e114f917d62558e0f0bea044c09e82e523be467c53e45f59346506c4a9408981120fee1a781b6858b1b743364159826a008a044c34b0112056416282e5134a09d4a5942c58956383ca5d8bd913450226044834f07f648f417b818106921ca46e2943b0ec604dc27881351f760b14a34823704b242ec01f822f03fa17d2162c181069250ec09b84f11f76051c0a48729058a2fa448b85f592be467c56543fb81120d3c0c083490e5237146d4930d28761d8ca34813709e205240a381351a2e08dc11c8fbb21ea4c1c1428259149e07441fd82fb24121eea1fdc917059208ac4af8acb1d62226206dc11312d502261a780db069602243b984f1287606041fd408981b602241fdd23d02b252ec4d1829b899625aa044c5eb069612ac06d8131069e0604a1d8147247a0bdc04488e71e323d04146829b12d62bdc84b8a8e81130d2c0c0943b05ee051c1fd8dc50d2204d42f582c504322edc2e78ebb0c1e0c740448a93009d0b160c0834b1b8a1a4409a831d04b208dc904822882b325e41798b1c81b70d3c06d81590b9e1fa430d870b1335056606c80db069e12ac0ac876505f60d2c57a87730be24a6c2fa8f1905891d963b28fba82b317ac06d8f19189e0d3c17d834b1d222b1c16440db82b22c8457980db162a2c84579815901b611fc55e92ed0e1622ca55ecb2115e6036c55e4b218956383c49188b502263f4c73f4af381b2056459085c9026a0d3c57986311ffe266e1a587738ee6266c3ba4b2181b22c825aac3491d392c860ac8abd162b086457ac34b04dd2af60ac8abd06961dc255ec34f0f2605641a5871d09561dd474891690e120604148826f043a2af415f4af382b22bca3b8c7730ee213c4a144af3869609b20acc69102b12b66a5c8b1c844f153c1134911a2061d961a484f121e105660ac81c3038a0d2c06c826686430d240c08320858b497416242278312469c089897882b305641a784ab0bd60d2c34580d90e4e3a442cb91970b9e172c9868959052208741638267122204ba0acc1350bd615c41a787930ed61d940ac92ed0e861d1c3158d6f0742307c7df80d9044e0864a308266844f18ac1d0828701b217ac6b787650ed615c4a3084ab04ce0874274913b238d05663b2876b069e1e4c09a866925d20364748813509561d4c29685612876137c277814902b2088c10c911f039a04bc87a8d0b144a09d47ea4159958e)) (q (ReplayFast.packedGroup 6 0x2140448353064606fc3928fa306562a12392cb8320ea2c9a0dfc351064602145d98151037e25e47f084ff1eb61a1c06c8af5027a217c4308e910f86055c03587248ebf3f143ba472591ee09c43e88a9b162e07844d041bf869e06dc398894882a3268c0df81508cd71ddc65441bf934602141a7907517524c3458e876501bf1c540ba855505ca0d5c408881310123cd47a9830529ae469a042c0df011209f404281bf174a2ebc2a4866b1506304c267832f175a3fa49ee8afc8e2f118c2348a7114ee3f6c53a41bf8cd6037c0df835d065a1a342a4871703ea22f435093f88e2f1c1c2a48a5327ba204440b8f6d1f4a47943af857d17e229dc3348457226229c21aeca8728ae2c020dfc66b01be0214044827d1fd206fc13a827fa00e4fe454241bf923e2a1a090cbab14fa424c5d440df81be02140908b23174a022413e84cb15fa3fa45d681a3204e2a0a090c0df011209f404281211fd219ac34681bf021215240938adb14a63c247448abd05ba3b1c547885d011e15f4892845708c640c45784127a8ae049a0dfc68d1fc22f8c7c7812789962972090c0df0cd63f8409082f3024e09d44ce41278a9225c2090cb1d14fa2ea42aa88e681c31c9490240df8cd6038438b808904fa06fc33580e1010a157c28380df1e8e3ed425f836f0dd636a41a38729024e1dbc09085b0824f1bac6d483470e523a0c090c2391819037e3468121024e04247c7876f0a920d743488f2911be037c13f8a74837f19ac07081bf0e2f2a0ca2b8afc837f022413e80850a0e0384335834f0d1a1dc42ae882b0e2e1c240df47718ee2515c54288dd14e91dc657f88dd15d51c5e1a78793068e3a74348810901c219ac3468f8f06bb09d42a4945705be29dc38b835c8edf515c46d468d95ee515c53e466b8346021214dc4fd14e10386042834f011209f47f4879305360384094834710563a743358a8327f22af449b8a808cd71c24044827d02523fa4283891f11b62a1452788dd0dee3edc53a40e1811209f48818b5512221c241a48729030237140a18107148e03845278135290a1bdc1c88bd6853702145df8ba482a3263453e4085869e02140db408d963a509c5d54085869e248c04281510f2202341a78125068a39ec17b81371c120cb44d49483160105464918085069e022413e837b011b023414d8978811b2ff40a8811115b502164918085069e0234044827d0f2230ac044827d0dea157c149866b090d02360428293124602342438bfd064a26a44d389a50e363eb4835448792f208d4594408d810a248c0928137011a26a44d38c071349023617e896105ca3d6c0468bae810b0214044827d0dea157c49184870cd72ff419289a50a924dbc13a881328963cd427a9366890f022413e8b8312462c8c4bc82e5090d02161a580d9011209f45c18923069e1e4c3b88a5f0d161a34348834b0a92022413e88f712f21c9c0a88f5b0dee042442f8f35010a1dbc295853d0cd63ed2042c4dd09e20214a1d4b83869e0dee1a481810e523714092930d06f6148a491c923163a268c1728b83188d2236088888c988f0c945d587070e363d625c1c923163a0c945d2834b04ea36c2491c9a312462494044827d069e148c044827d069e1e445d59449288e2ea46158af68a4704940a3814909be4c342af8523244e2e0c68b45238abe06043b184a30dea148ca08427f88d209fa539c54914e63e72622c6dd1e1930fe1a68a611c4123762a488dc981b0c5c8f1831c95f7424c57d44c78e2a05d42a48565098d301e13a900697b3307c5e3ca4f27ad234e19688d293230d140728991089d0b5e19682d706b1258617291ad04692236192888d26ae4f723ebcfbf149d0b6619485490e3651cc7ce42d790221f5c40942359eb621843e1885d1eda200427f8707065a0b9409e896102a20b647b192d705ae055c0858234810b14b40b8808489a70cb4172937309a5148e7db80af2035134e7ac835709a6132481b44c79fd635e44098819098e3cd47a98523262a46c25e2c04d07c12376234857d10be3cd44148f5311b92ede3e88813230d23768c186dd0c86237439b4ba3889e04d2498c9311ae123767e5903b06ea3aaa46cc2710fa24d721c4c3890985234679088d11f6522662ae80d9015e0d1425290f11d22052444c80231d7a268244cc1c3038a099a0a8c1511eb51cee770865e8beb3ccc84982e315a9164609a920a85b7403c53a408985b606c42c88089065e0eac16d84ab0bea1cec4d3903d0f063d7c4c7899310374b4c40d473b865e05cc38893ba8beb022419783ab123e26922c8c08905b606ac4a988d911ba51242c84089811217d454391e1135206c416d45f583560b6a1c3c73b05810bce0b9817514b90b6e16d838705e639fc434881910be3cd442e8f6d09ee153c1968dab23ee3d8ca258f730bea2a1429082e3031e292404780b1265e4dbc120824f14ea2f1c54142db870e0bcc73f885d1eda0b6c44c906b034625e216dc38705e639fc42e8f6d10021c1c1968f630ebe1c3c334818101b20d14a1d826f026e077416d831a870f0bcc196838713462e8c5e28bb71752153c0d18a7d27f23ccc87982e30f8e2b2c0c7808f01620904127932f17122f1e32c919d1946096c70d4ba382e62e8a5e2cba505e60cb41c389a3177f068c48f8a7c976f0bcc19683871346424c5d1c1a314f9) (q (ReplayFast.packedGroup 6 0x17442de45a78d62396a2b3c2b323ad148e2a78c8a8a4300b463a44d3800a27c223ec04721790fce23e83f2899719fc33c8685026a16c2263c83928bd12860e393e0881f20e4207449387f2528a1fdc2f11d6d0e3e9a490f486bb15443e6432989d634b2180c5bb24910b5e776874c833f18d43f1931a82df060c778920b03c209ba093c43d1a4d02360c283f11fcd02268598cda810b0234044808503620d4a071c2f71c09037e37b931c811b02340d58084811b021406f808d010a06c406f8085294e1df404284c702de254ca248a8681bf0b5c09380df010a067c9a880e302120c044c68f290aa6264a180c95309a62a1a0cfc34f1cf63ccc04285030602236c4a9832914a62a1c446819f0ef229747608cd8824f049c16bc1b10109049e06f812682df05bc4c689a8824f124c48f84c7092629d44a982e5176d037e04281b101be02142818127010a124c13a835d26a204249fc82d7150d0d7613a835d27f20ca64a9944714a5037e04281b10652124c263855501be25e4473895281bf26347f080df14b90ca604284a1069e140c24f878d068e1ca42658fe5071e124c194846107f5132e7908fb3283e4d2484c831a898f2a144c689a689272a0c4c689a487f7021413a9180871f29dc4c689968653263c4c68a7085b32ee430c429b932a03ea0dfce930eb905be2aa8173065e314438886dd1e1e04247914151a39a29c2093c779093d038e37a8bef26a204ac2ad87790e9650948a7408d8f06529a042c32902a2038c7f082f3071e02340b78fe90abe15240428127037e4594443835d1f0a4d54278829a837f132c5294127824e2b6a0b7c08d071e141c0d183fb037e0b640a885491e120b742498a73021215240468085011e05bc892813717ce2114763885d0af613f42658ae885b30e3c04681a3037e0fec0a885491e120b64249c2e3032e2b5216cc54907f606fc04681290a0e021416c85a7026e2114763885d0af613f48138b7c837f0fec0a88fe1011a236c54284cb14a6124c52482e31af2131c27e81bf14e9124e0a88549011a021416c8a7109fa15eca25885f1e6a3d4c2b343fb82a21524046808514ba2c9c7448127157a3b1c56d819710ba0b642bd84fd16250e3e042854902a20234044891d1236047458d838f034629e48b28e8917423b1c3438f8520ca1ddc42e909f17261b14940849709fa2dd21c7c175011204745cf8715201d0dee2488ed4865302340d18151163a29f40448b99011a1a347f4902717510a6e2838be306ae042416e8493287d08d6058919c837f4d64538415181c606fc3468549046a0cb40a8808d010a0a6c73b88bd28ae13f44768ae9270a4d64578845b06510a6e2a48151037e023404288db14a64f7440b8fa50afa15ec27e8a71270a4d6453b845b14e908d604681bf046a068c1ae80850a9202340a88507037e0d3c820882b09e209fc14d94571e662af479482dd151e0424a364329a8ae2baa14dca53150a0b7c53a87d126ba152413887d11492217c971829b0af509fe343834717821c246d48bb30e521574248892126321b0c5dc8ffe846b02340df81a30d1906fe0df815101c602347f4875702421524196808504fe09c411a8c131cee17d427e82d916f908d67f48a85149247dc16c829a837f02340a88fe9046a2ec40718a87037e1524094810702e624b4497808d0a0e02147448abd0faa2b5c79a837b011e063c1c7849101624eda16cc0910252141c178912517cd08d604681bf02a23fa4071834f1b5220ac1a384f10e1202347f480850d0e04a42838bb30b4e2f0416c823505c62af454288d914e90b66283935909223edc49092c70d8508d65248ad51e663a2416e8ec70926217455b84fd262d06fe0a88bab011a038c53e8abd15963fa4094834f126e20aa0a8c0e3010a02245cc8a79023a15247448ec710ba0fe436a857d09fa116c5ba93851725038e0d1808d869e06dc0a8808d134626a42a481bf12f22074194871b05b2038c4b58297107a20344058fa511561d6a071c54912f20ca438d947305b2042440e82dd01120d4c11a855f0dea3ed427a857b10ba202407142358a9225e4194871b28e6207416e8b9b134d06fe0468151135222dc45a808906a60d3c092834509be13bc0a481470e0e0cb40df82351cf60bdc6fd42358abe14820dfc15113520cb44d18085134e22e47f6895f09fa2f9c4c7408d82a206fc1fd8151011906fe0df823501120d4c32e87230302157c092834509be04dc0a481471b8a520c29185218dea34d4243c12b1f6908d604483530abe05440428bab288e0cb41728af70dea3a6c32c8b890aa602d4a2283570a42222a0dfc151037e08d41fdcbfd1652511c243423585fa05440df8125026e520c1fd823517611dbe2cc85ab1739148e17e8151046a2c021fdc151037e049409b948309be0bf47ad885f01120d4c0428899046a0dee7a98f3527da2e420dfcbab28922ea20a8c3fb06f606fc0a8808906a602141a78bb30ede22d429189788edf3d6c1728864837f0d3c0df81b706f702140a8832520ea1dbc1bd82330ec91dbe7b889a686f705d438a837b06091d963438cd086f71c542a4808906a620344048fa50f9e226c7ad857b0afa469c84a8f810e6e13d420281090dba3edc4c941bf869e06fc1bd81b68e4b269c8258a8486f705440448353069e0dec7b88978837f) (ReplayFast.packedGroup 6 0x3a8c0d88fc11a2a00a40748cd71b7e0ebc05183d9017a356c02382031c5647346b38933006a1e921c9c06d036a101c24c8e351d46330c1c9809307a636fc4f7827113890e4e0368407207a12642498dbf01f60f6c08bc25f0d8a1b1c11c85c90cc901b60368c8301e6101c24c8ea300da320c8748e2b1c6a330c44a89fb077238ec95d905680db36fc20384991c6a3a8c0d8806d19860e54715802d077624ec4ff8fc11a2a053c08b84af1c0a275472281b501d20ae44f68cd71ab609c401a87a51acd01b620384991c6a3a8c036889513f60f0c1dd8e3b1c56184c1c94407880e36fc2498c49189623a42ad87230e9e1d442e886611dc218c40c28a5707b5101e2038c83127a28dc6614a518c6202ca51bcdbf01ee3a8c71a83951c560eec50186a90d421a9c71d8e431c8217ac976493d892602c4474855b0e461d3c3a885d110471ff42204407a84a156c474406d836222544fd893d00da27121e9c3d3080639044118e2a87a710142038e3507a638aa44acea3112a38d2508c5f1211d22562028403112927c694a8c82923f2cf45a883771665124e24981ab123d27964f28325065a27aa4f2c9df066627e24dcd4211c75247e24989e50352068c4f98941155a509c519491196da2dc42338b808927244448f8493145d21ae93880dd0d1221ac29484db20bd124e4f885830d0e06c4a5389f51372126436386c50c2e284c50e8a27092628124f8cc3f142227c24dcc685133b0bec702491f836a26740da89e514b626e2488c91f122228da523c9b313620ddc4db4a3793ea26f44a18f2f13cd28461a68b111c4127c6537834d1d5e3882488c911137a28ec8a589e6933b28cc4dc914b13c9247e0d88a2e92232fd447448ff8cc6209472048e98cc620f472048a99efa466c7ca48959c824c2471545518aa24f1241ec83d1422192c51b483d8c8a191c50a4825912a2e9c3238b8a900f16d4a4846e78b2e169432f45578c721cba128d27714c90486089827c81c7247c0a681210e62201c6258c4901c6209409888a926f612ac2af855711d209447e1804307f226542f684d10202356c6fb883d08523c14715874100721b9c722483d921e390419f93b4904b038c403891f1a2a044c412855715ed2096042883d15bd038e4038121123e05340888d150262157c0718251008604b42f684d10202356c6fb82951c0a4adc19f80b281c7201c48f814d0222345409881210aae4dec454808511fe09447e18043132a17b40808d5b1bee0a54071425199860944965905684a339043a682511221201e403812115ee02143c38ae2901b3a6c3a9940f19c5201e48f8121100e20940a681310abe20344ce873f0e8627c488480430852106426884d729a927c6412891f0242201c406899d259627c2506c3652135278e09684d125492676090891f029a04c42af8797133a3f0c021812d09a2040450693cb27a203dc4f14a0d97fe338c46e891b215123761f78ecb287225da412c91f0242201c088882519e204440428b5b0f0a2e941398acb21a22832412c55f19e22374126824f19ba3244859908d19cd201e088814d010a156c3c38bed104a04c43cb88a926f6201c4ce80b11f86010c0d5899509a204040c487c71d8e2da4536911323b22c3419191e8904b1e0c3c3855b022205340428cf1148e0d4c528874316c2297c8b1882494bf0214678827315524fec05a824b04822d0466e8ce9091e46cc68680870d4203ec12f8d1094a3343c126824f048633749fd8ce9008a42340518e9b22d5291e0448f0f19ba1d0c56449f186ca0b843e6499d994e318c9e5891b8e46503a46ecd0f0e86339ca1b90b31922092c66e48078a06128c3c1855b0ada1cfc3a1933f17de37f407f87c5123504860908807036a06a446e48398c62439a403c121100e247c0a6808515c2155c098883915bd04864f88807123e05340888d15133a04824f8c91f029a201c0888d15101a267609885578112140c2ab8ea3093e126407b891c912b19143258b86900f247c4038895024306a40904895923e1e3c403c1b5100d204e318933f0cbd201e0428ae3036a06ac4038111102639f444a499783ee34aa44ac3371129237646e8a5092e3165ca45491f923e25c40d789a2931b141c8598fa9292d11e623c83ed268e40524b8c80d123f06d448f4961a01e2baa4a4c08516a524b66aa82951be5248e49186450c8e2d0a491cb630c962cfa48fc1b10fc5247663191c7267e1ff248dcee10cc124466208d5a91cf3c9c86f48458662211244ac13902e622548ef851320d921161af884491bb2bec57c48d9866e4eea45cc1b1130d22d64468b689117222c403488da1262d9a445c173010a3f445b3483d829a20f2443c08515c521960428b0c908b0d94710483d800a04c441cc1131a29207638887151651204e0428a6c901b02145ad4807810a2da23f1c085130d1f366588da50496350a0bec14702fa50ea14dc5611525035e1f6847901ae0a6a3b8d41d0a7d1dbe07480f704d6086436146d5909236a42b08e8d1d364ba436a93068ebb3edc76d4677892219643614485890a19da100c1e304011d6e72785871c8d06460c881d28e970cdc40346738bce19ca1fac07907e90dee05c837a8dab1cb498c468d8b26471233bc0e50ced1a161a78f888cf307fc9ff465d86e21dba190c729064117d63958c8c8b7b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27b21b7ccd7274a10f450d411b84ba388204ccdbf006a0fe4641836f0236026471a81d919860f6c1c08e3b04220f0c1d28cd704ae200c6be43a5804e026ca0a92f9016d0e0664180351b7e0dbc08d80991c6a07641ed83811afa0e945258e42874b07dc029803503b2330c01383f90d424d343f387eb1dca1ebc3d487f7016e504c13c809b0776335c715825b1d9a088c32043818c6217540e085f104320e04843942d1d9a01e428882550b620a144bb9009085d07661fc842917aa38ac0f583bb03b238ec354836ba91a4ff20ecc02d03d6015c10c8e051afa014c03987a5103e0df42e18e45059a3b746fb40998baa070401a83f90836108c7158cc307b600b431880991c861acc12f8cd700a2026c05b87b10f5a20843d993fd1c7617ac063843904ba1c9a04cc631006a108c661841b1c5600b420f83f903b238ec35d8fab06d635f402981f7269a1f9c3f587af0f5202dc039806f01320ebc28887230e9e310468a814f1c0a088c31043818d5e17ac31585d50382099410c8ef71d42098c393436b8be2086477c411b9b7e390408d81bb849e330a08dce4106de320c6df843f06d638d408d825904ba35f40dd8e3b0ec246ec33c41bb9c4206ec6be411b99060dac71a86a7006a0fe4721862702363b340f583811c7616d41e183c910e621e4772883f269a50c44ea438183d6015c10c8d7d269a1004772843d0fee335c13c825b0c810dae641803507f21074715811b1c86096412e8d7d1c42325471d81bb80ae0b3c702411b9c5616fc641803507f2046c71d821128424ff49c683c88237189c34d802d0b7e0dac01a83f90b9e2f2402b860f043238141498d7d03764d342f387e70fda21c441987bd103e2164326837d070219c439886df077a12ac2a68e45096a4f9c0a7811b1bed0dbe641803513da415c6df8d5b040600ac1fc8423085238d471585c707760df405988270f56359c0398cd700a60f5a01ac03513de0e942ea803f06de024c0eb436f86de330c2498e3507aa38ec1d280351db60f4c71583b913f5124e07c803487ab0e9495d8034874b415c1b7c0f30069029688f8ff1216500d664189ef1b7e124c01a8cc3014a38d433987f107c20dbc88f850507ca0e941ea863107b51fc66418493006a330c0528e350ce627bc2ea81c11b7e03ec78b807907b618c454980a90cca185c30593b10a2241fc911825b050a4c1c57646739db638ac20183bb13f5029601a849313de19cc24b80a48ce7320c6df8035198627bc24985d51db638ac3398e3b11d2390c0ecc69f03b119ce4f786bb014b2a4c2204035892636fc64189ef07b201148b18bd51b3a49548728cd7006a03dc71a80a507c22ef488f83a507aa18ac31686c71fe2198a1eac5d503820f52052cf170432390c6be86a10c5210f420040358926011405e80a5190600d407b8e350fe227ec2348c2724e2280a249d05719062254249867307c2011c85b80b28ce7124c71a8dbf1ab6080c4f780350b9202cc62990b90a4a495405186310046198402391cd270a271422d89c689270ebc4f790571b7e356c101802b01d6335c6b387a30f563b9442b84931c7616ec773926f0ce602ca44ad057112a38d464187f1140922564f79057104603ac66b8493112a38ea4f7c9ef13ff330c720824f1b7d27be4f683d9087d27b66df93c11c81275608b8d7c927b1aa428b48ff990638aca1088c691d31acc88c48c7805a16e4462cd6723de49ba44acd5b0b76320c6df8203005650846b387a30f5602cc77288571dce49bc339cd7d04b2390a249c5c90d76101e528866088034d349b4867287af095c6be43c98d2e49b2036c09b00d90e4e04d8ee700aa348a0ecc2110482367401383bf0b7249bc28f88791afa1ea4a0a811784ae335a036c3b9080616e47684035806a283c0368dbf0726045c0ec809313920f245ea8d5b040a07b471d821f1af90f2624b8e351c824c4420083d71c5507661c98117092e36fc0368035118a231c64181d90792185c8e686c70736174c5de862b074a0f562d8910b0cc90f264e48bd50406356a0eccc830726045c24b8e351b7e01b401a8a0f0926390457993110d8a10044e48e2b040607dc106804707aa0f246ad8d7d1c0a07641ec826305560c5a08bc39300da00d44628a0f1402045c07a80e7007638d487e8407229e38ac1dc8e3b0d5e42e41fa44079c6a39043648401080d208e2e99110822f320c03680351402045c3f8c3c3077638ec203d4991c550e4e03680f71c6a00d45168dbf0d4e1aa43508e411c76390c2e49118822f03dc71a406d806a283c661806d022e024c03f89c91b7e0e4c51684971c6a100c71583d71c761b1c0fc8be91af90e4e13989c8822f01b46618035141e124c1c984971c6a03ec2018e2b0882415c08b911f185642ca1c9c035141e0e4c516406d998600d45078493140201b46df844120ae093c01f8edb1c8246cc71586310baa0ddc3328c2b14450f4e20284031c82523c71543938c8e110482b8a931c8101b601a8a011986320c0368dbf20ae093c76d8e411c5650841dd8e3b0d7638d2036c0351402283c51688ff0c8e3904411905d0b9226e201ac49305fa101c24c81b11d4638d40369425072603cc0748dbf1906335c0288fc11a2a00d46ce92250fe2390c1318d7d03ee0f8c1218e3b0d5e390201ac06d072603cc64184070932) (ReplayFast.packedGroup 6 0x11043609056920336fc64181f7006a0214773893d0fd638d43d480f7118f320c6619057282a3b34a10489f989e00021e8c3af03ee00041e8887b1c561e8c3d2802d1dca207c934858b06fa0fe478b4803900607ac6418d7d006a02140008dbf13d2227c71a88c3917e390c0eccdbf0002097c88c80b303b20f6a44fc0f110051bee12f8440889718ac22585eb0df61a4a1b7c3f908360dba401c035010a35f40f58cd71b7e320c4018e35127a38ec45f8e43000227a444f48bf8d42201a43dc3af07a2359c0168e2a904f108c43d48039006115c641800113d207ac413889f8c561bec2f586190d263a84330482799ae35f46df8053006a02140008e4304d609bc9a68a4106460d043f58ee519861ea43db87f70136323c06280c704f235143378baa900735f46df8c8303d6000471d822d0b6a330c1ed88031526106ca1042a18542209a43ac59310e922562ea866490f3137444f48758b3a19920ddc1bb08ca116c59748338baa458c41985b090e72d840428a348dbf1a4409a81c50dbd21c65b78b77170e11645ca486d96b60214517483f9b2233a42578d9a8df70d041b38691026a2fd42e480e1189e495c0ca86fb117e1f2a419d30705ad209e7168c7b077e388a365cb6b12210dce1208cb886e30dc41b98ba28d8318c491181d7001250e4288836705723f32313c34504dd16fe5f58c0b04962f4207ec0fd181516d68b1917d17a911f66488cb7095e33021d2cc91052e32b20ddcb3308b22d1a08bd09f215d0006000843f04b227b400081bb087e08541d289ed000206ec10c8e3b1c863904313843f0d8216d46df86a5022e00d404289011206241410c8e3b1c86178410b81eb1b7e070c47f82790bb6078c12a87f9236e38844368b6506661b2c7ae8b0a8377000421f8259000227b421f8e411c8636fc12b8ecd19ae093c6618bc9037638ec07988fe88030874131836687ab17c482441bb97922f0c71d8593042227c208dc4011b6e36941098c6c81cf0f546988c6d041636da000ce411b7e06ec08d8e3b1c8236fc3528035010a35f400081eb08fa039c28b8cd688fb046c71d8e411b7e1a942da8d7d000207ac64180532921046e7208dbf037636fc720800103d6046c34a869b0d4e390c71a85eb08fa38ac4f682250446320c75d83af0b7e335c12f843e8b7f00b42df8d670f4a207c323837c823735f47208dbf006a02140f5824d1ab608941118c831c0a090c6ce82790ff21e649a68e43059e046a410c55f121d201e76f934c8fe30e0c761436b877e0daa000cd7d0fe238ec4038dbf03f239044f6843f049e3b346618e2b01ea0f6471a83f90001201e6df8c8303f2014c72086a5100d017602e8eb48fe336fc720824f049a330c5e48d5a8fd314b4a6447d980a6504a3aac52b0ea91bfe37f89628f7b14b489947b1954e02144e547ad96b2021451643d38b560dcc52783d2848f362c70082471a850a2e4ac828a8e4f0fb48af42a1854238941e18c7885430ee41dd8c7c852b0a5469f829719b90a5614a82a119f91b7e12e80e08bcf085c10a85e689e705ac0ae84f28cf3004400480968ce73b6c3ec8ed68c9b173c3f44641a17606822f3cbb506cd12d618a86d90521087e04d821e832f065c4e740fd81fa2f42249cc43185212bc5ef4401880231f41068dfe880308441078c7287af093471b43d587aa316c1088d5287ab08141018c7c87a70dc446143c9877e231a1dec3af0776526471343a584aa0d9a1c0c1c50c6a503a1b7cc951c55087e01383d483bf178464183f9084610a471a8e2b28421a742dc8e0327f9026602880c6806b00d41fc8dbf01320dbc1c08e35043e0e9401f85d5077a38ec35481d703d6085c1108d7d000238ac21483db04be335c7738ee50fee09e412e86408003178c35485b90772181443988751dca207c0ef800106f90ef61d292bb01310e9610f83811c6a0dbc6df80351ab60e9471d86a920ae02cc12c825f085235f466b8e2b07720c021d2c36f043e18ac01a8c49189617242f586af20ae02cc637825f083210ac78a81c506221c8c393874f1d423a3a10fc3811c6a0dbc04c8dbf006a390c03c86a1043e00fc2ea92bb03ae1b1c0f582171afa0e946ce84410c520ef21d2c5d5007e075c10b8d7d04424aec71d91b30382464c2b083a519860f2466b843d07250f2602d80a9004614440c182830e46096c18d43a59c0a35f46248c4b08323c5418883a4843f390c6df83f91892312c6ad9057016610a471580390b8e087c71d820507720df49c6926e843f10ac20c8f150622087c073826e87030dbc04c8dbf006a0fe420d84231c56330c0198381007e17541ed92bb03ae38ec10b8d7d0792390c12f8cd701360f4c77343c981320e041b785d5007e075c10b8d7d03d600d42118cc3083638ac01983f90792335c04d83d5a4d60f4e98280b6879302641c0836f0baa00fc0eb82211c0a085c6be8035084636fc1ed825b074b0b3c710438186de00d4211905686df36fc72081bb074a38d472083811c7616d46df86a513da02641b783c91afa07e42f1843f04be335c12e8ee70fda3b9442b87f70c0a09e41dc86411c56088476643c984b210fa1b7c381074a1b2471a8dbf1c8238ec35280991c86189c21f836f1afa07e41dec12701ce335a1b7ce431c6a00d412b836e874b39046df809901ea06ea1c0c0992576)) (q (ReplayFast.packedGroup 6 0x272e13889ca93e33ebc4de49cf99ea372c2578de4823b19144e787331e9e0472479c4f716610c860e381c5064223ca4f7cf4f27e127562a38f3a939f191405a8469220d26de5489097160d26c608e892782ea337a488c4fd12f509fe26e827e90f32ecc1a0c68706822f043bf868723160d048bd80e10a5621e2487c34115a61a1c5e043898a0a0e22482c55d2651240e9f98f5a920302145a048bf86961a4407291e68a970ddc2a588be85c70b8c4e648e782e6239a47fc71502ea203a463cf5126121b22461c71b27a91bfe255808502261bfa45fc39f17f5227e0428a1290f70214502483382f6277a418c353144d209e51c808516cd200e50f808516991ff65308bf88fdf41ac5a247df80be025a182c71b06091b7e765825b04ba1142360cc0904d919c602f826e8c53452c4de461f8a26236230eca6d0bcf424c5b444f389f641540898f9880c30184279455194d202144db451794c602144d844d3990e053c68c446d932a10c2225c2e1127110de0b98a58880f28ec4f38335137910062ca9214837f06fc88943d1865604fc1e843db810a250a1e8c64504ea4dbc4188515086d0f3e1ba88291ea63f2a1d1cb131e422c6a1bcc8ab1ea615421b7c08514710b5e0429449147109862b4870721fe3d920efcf53239d06f61a984d2806b064c0db4001837a36fc0ec8c83006a021400081df1afa099472182611c76084434f8aa684c300040de81df079e35f20efc1d9006a02140de8c831b7e07dc5528aa7000203c471a846301ba2a82000c1bd1b7e07646418035010a00040ef82611c760844553869f1c86096430e426183be06f478d800083bf320c66b8051037a36fc0ec8035010a00046be81f7154e077c71d8ee70d521a7c3f58e351c861ea4463842317aa44646ad85d30056508403941df990636fc6be81f7037a00046278260837b06f40ef8e351b7e38ec35481d910e506f60de82d70432095c05942d7800217240ef8e35037a07ac6df8c83006a02144618d7c83bf03c40decdbf03b2320c01a80850002077c71d81bd1c6a1aa41e18b59166a03ec1f08429177a2cfc1d19240837b077c71d8dbf1906335c02881eb03b200d4042800105ae390c34f88ff0bc22d6413c85d308361fdc3f787b310aa1ff46ce8629013a06f4338907101890b5e16b8259000218ac2f342d783be38ec6df8c8319ae07ac01a8085000235f44f48517127a1a7c71a8e4306de44620efccd703d636fc0ec8035010a00042e481df1c86098410c80b30c620b5c71a86a1087a2d249d2866085af000405986310b92415c211866084c336fc66b8e4300021724641805103b200d40428c4b189235f493588bf0fd63b9471a87a90f6e1fdc43d827904c218c47d586610ac2108c2088cc304de026c64783230622031c062904b28c219bc38e8b5e84c300046ce83db013a108c36041df83be35f410c82590165077e2f580010c56172466b81df06e209840e285b118de3c5c16b8e8f1d421b7c34942618bd600043158dbf07b602cc63781c11065077e6df85eb0002172464183d10c3107660ec8c83006a00046df81df04c20de410182111ab638ec5ea85f10d5e1aec6618e431c6a100466b825707b510062ea869500a2026c21e80c70f72210405a846d075e187a1bcc26103be07641bc8cd704ca0f3c07886c686f309840ef86951b7e320c01a808500020de472182790ff21fdc3d387b3080238ec47f93eb1d9a356c0158d67080e231a200c0510002172435d8e35087a240406383af0776026c7158cc3085244421bcc0510d2a00d404280010d661abc71a8e3b078624043d487fb04f109860ec826103d6077c34a8dbf03b2320c01a80850002335c2258e3b06f2390c36388ff083609e43fc87a70802356c015824b1ace330c203c3af1045100620d84971db50de6225840683bf36fc0ec8c83080238ec108837903be0994721869f15a10a6e09c84ff21b5077e1bc8dbf1906100471d821103b2000466b829b1c8623fc2e987df0ffa077c20d80fa8ffb1ff400047df9b7e000430ecd9d016609045ea8cc28537096405980010baa2f5414d437983b20de4130c25704c20d9c10a80b286f336fc64184011c76084401a808519ae187472185e10d3e23fc13c87f90fee21dc42a87df1c6a0f0c21e837924dd1f7e00085d308361ff46df80f707b51876200840703b1179e6df800107b6209c059440784b2179c059440183b200042f885c9124e07642f88401080e18749a087df03b118766df8e431c6a1a8400085c90be2335c21e844b15863a7c30e47df843a09841b3440780021724225829b08462f54203444b843208743ef8366880300042008f1a83b3076434a8d7d190600d40428dbf03ee112c4038e42889735f464181d91b7e200c71d81f70d2a00d404280010a2e112c66b480383ee00d404280010d5e1aec72188bf1c691b0606385b58872126a0ecc8031afa320c01a8085000236fc0fb889f03b2390c9a688bf0fda38d442b86c11c7616d42d985d3284249ba360c0010b9216d6075829b8002110482b919305361b020eccd7d1006227c6418dbf00020764225c25f016616d41ed41d98002172422581d91c692406000941300e6330c0158bd51ab5227e6418dbf03ee00d4042800119ae240471d85c9113e390c9a688bf0fd638d43d4887b0c3a3a949998423083e) (ReplayFast.packedGroup 6 0x102ca2c8ad70ee626a2205c579000a04fc2ba840b0fc6269c3b98ad48fc704fc73f885d1d8e05cc27b90db017e42b4191885f1e6a1f8c9be895e8fc71dcc6d48f350a9209cc32287d1144a063c608899303d202c44c7848b25111dce173919e8af306bc0438a83000a13dc0438549150e254ca2c857b02262a1442f8f351ea640ec9cb4487810e15e21c3c487070d1a5e36e8716894300fc01e82c8870f06bc00284a105ba46841c344a186a6001425086970e4613dc043854921c215ec42f860906720e1c0898a5f2066237c524808381061c5a1c3c08712a5020e870872324ba020c1c3831b039a3bc2041c2850506347c158913b007a08a411881e318c6471c318808325d91c5e19c82c323860b241428283039a0e3c905807d03c2131c13782670bd6455a34bc087150912861a9800509ee36ac0d7808709420bb42bcca49212e254a250c5750eae1cc4205c78b22e90ff61398e1486a70d4c250840b0dbe06bc00283fd0e1e462a1a9c40b0942001436f84f708920d4c0d7881d07fb39fc42e817309ee12742a48565101e21843e1885f0c123cd442e8ec702e625e4089813921be062c2918153017e02c41fe806b233a2c5a205c5790942112400281af081512860d78697094205cc0028f3712f11a5e36f84a1835e15e434b8bf5000a102e04384a108151a5e38b86970ee600123ddc13907651dce27b8dab16511c5e34b86df810e297234bc00522ce13dc0438a870b5f1c6c043854915061c1c199920319e61c5a2bcd167000912860438a3712a5121e8b7800488172d3c4aa43539b562caa1a4d03b28790cfe0428b4a8643074416443078f26000217ec1c720a1021e0d18086858b1a5c6ea422786ca08c20bec0b3067e415a043c17d0352021c73d91ed14e505f604381a9110d02367ad885f1e6a350443e8b24810f023404381a90aea02140be82fd06920c84113930c82fb29cc7ad885f0c123cd40468087010a06a40be871d0eee4d547f883531202044c29183ff21a60dd44db91cd160905f60d4882703520234043868714e63d6c42e880909fe03643b28af5046621940ba8a2d27d21c5418389a102121b7413d82fb042a0b1a046c40b0302021c0d485af068a0494396817d2692137c09b814914e602343918d3506360a1416284a1090e0d4a250cf5b10c21f0c04281131fde240486982dd05ce3ac40418b36858b12849b182c506a502365398f5b10be102c0d4808d0af11aae17d82c88af324043e88826811b3d6c43087c309fe04940a48137068a4d240be808709420d4c089815300d60232243c6f50abe121a250c12509be2262205c40b03522192205c40b14e63d6c42f8f3510ba3db40438085035215240ba83ff1362063c05887ef0cb2405c2488754881729cc0438085035215d43c780d9161a36fc66b8f5b10be3cd42a4808502ea26c40c7818d0162093c084844120ae390431885110baa19940048491233a3c840eb8e35257631ac0f58e3b127a35f2043c085035215242ba84a10d5606041a281250e5a05f49a4813709e2052404393d70e52345ca34876304b20a1411b8135178e482488e81cf13d21eec16e82af1056203480b83a10daa14a413e8579233e217c4c288290815021e3558345269212842ba81a90f22021400080ed010e03e40498e3506e24dda355c4a103521b7c3f188bf10e602145868f5b10c6221442f8f3512321c741a580850ae615242ba8175124e06340c7827d0212128c2af90171f6a2204673928f0c7e518426e88b30ee64ddc33491190d56106c1208d92917f06a42ba80850f2622fc000809301f24ddc71a46df835215d43c880010942021407680f901e6024c0438e3508824ddc0e286df06e1102e042897d08d2191c05a840b17760ddc4bf8fb912f5246636e86f50cda09f2250c085035229bc53c8345024a05f427284f102920bec4c38a810e4606041a2831d046e0c6c1428919116647e43ba8bc7026a4ba42508d350c6607443a3855f05923f046314a818aea02143c88c2b04fa044c8198aa894f329bc0d48a73010a0bec5868f5b10be3cd42a48175124e063413e810914ef1bd46738ecd059129be0d482fb035215d45378a7383521f8a537c7931c0a0b9c7584a699d9a1e02531d26704d126862a487151eb6217c7a9873710ba202427f8a2d02124cd44ea86dd02ea2014161475f83c609643af48ff8dee04ac16448dd8aaa23fa08bc777022d21c61f888dc86e30dc490d454b88b2152a365c6cb10e10f2610883c887231bc41c84551800a1542411cfe919d5197621488228b5f16bc32e416f978205ba046c65d1341006e00d808c902b006478344a18ac2128228fc293102907fe0ff851e87c707fc1f1460383f2180a171c08505c5297e36e86f514bd020e9a487230742020c26340cd81ca04d4066472d8e5a4552530d1c70a22318a52fc66d0009244604289bc87230e446734359865e0d622bcd377215624442bc49b187fe26c21d9c49d0226148c42783b302a5133e19784ce94b73dbc8354a59810a279a52bc4271e150ec64bc87e114b9033e06792950761228e2f986c6860b226c65288a2849341ac4558f3510163d4c18282492789294627f9042946f13dc51b435986b2133e40884cf1d8e3db428a8513179529064a68944946f044c5164249849246c2516cea7262d287e4f3909314b9))) (q (q (ReplayFast.packedGroup 6 0x5e0d78159002e02348bc90931351056611a854905ba0bcc0358158846b02340b98fd706464d2414d80bf002e020c2a49175094a08d403580f30276042416d83410d061ac46318ca7039e08dc1c081e724110b6e2a4806b0276042417991ff10be3d4c17387d1157e241495c82c9170a318a11ac29b017e005c0b9808d22ea15248ff885f1e6a08d46d2818f0496090412780b11a86362c700919d1cb908d611a854923fe217c79a9338846b0a6c05f84a502e63f5c1919175269215248ff885f010604ec08482db046a0d0435a822f046209640e7831706930a148824341a69209bc13681e303c208dc11c901d050a0a0c25a85b10dee1c5a11acf350fa2063c11a8abe85b7152417382f2802f023419c801705da023404182db06ca03cc82b8bdd05720aac7669009098904769a48729023a079c1c742f389fe04e43d091fe85b7005c0acc57502a505462348992827713fc09c93cf23fd030e158875d0985005e04680830aea0ce443791750f16005c06181358dde307a061c86f023a36a419c8135046e08e42d886f7039e030c8e14135823a1ca40f38da9094648946169209098e04d41348229039e293a09ac1e10432406c01182c907163a3a00bc5750f16047439481590472005c804813522824c9452786f705860b040848ecd05e60af209ac4dd1ffe1bdc0a8411d826a037408e40178aea1e2c0ac801706260a1411c82370e52079c6d485b10dee04ec47f82c92416042413782db0aba0e347d382f389ea4d1216dc5750f16128c16d863282770a146d482390b621bdc11b872903ce05cc2a482b1232604ec0e889050712136c26e84df09ea008c905914100d24c5c34880f910be2dbc79a8db5031e093c7174017862608e411b8da90e5215c4251825903d24f5c00b84dd1ffe1bdc09d82c905b63e9c785838d12390b6e2ae86631e3a318a0acc5750f161ca40f38da90946489418b8c2d050a29a416d826704d2035406e8a4f11fe056216dc5750f1615c4251934104da1da452788910dee13d41648109228a02c48e34151a8c60b0209dc2b1290102360608087150a04ec060808d171e446c3ea8f3507fd04ee59380c182761c540ba80c1011a021c16d413b8dbe03060608151011a3d5438a817312c10306060808d01060bcc2838b1702762c8a179c15102e62b6c1a9897882a306bc046808302a20bcc43c8ccd13263dd44d242f3a14e217c04687d1162d05460a8884502a241bc4d089a882a70d940ec413b88d2190c9fa885f1e6a3d4c84887330dba04241e784c2821f1154085c4ed0ee90306041808711f60d0409d408d869202342ba877f03b203e4487408d8106021c2a4808d0a0e03045938b2311ee29749ac8b130aee217c79a8f53212204249e38fb68183020c04380c112522a145d6935918362df2060c0830a0e157406088d106d213f40858f5515d1042e81c90248183020c04385491506236c9ac88a4811b0d2404184ab010e02345938b2312f2297427f81391eb6436c42f8861017e3cd43e180c107462c4c084848b24be4ee40a940c1810e29748258fe516323d6c42f8f5309fe04e486d80bf05e60d4c56d885d064623dc47d80830a92372454d80c10dde1bdc527826f04da1d7c38290010a324e5a060c08705e6297447a88f90181030e47e901a81830e7c27f813921b6030406184631eb62184416885f1ea63cd41a9855d09564244084810b021e13143cd83750c8a4e5c44783c70e661c4c2fe86e4811b0df404683b3134e350457f43b3810623441e985491099023604382f3134a023457e437d8766021c1be83310e490df604382f301062344422871507a60df438a854907a613f49fb8a2d10ba217c08488091e6a3d4c16191b1100a1cda1e9cb7b1206263a1d9c087150a2a0c481895286d34fa46228a2c869306bc043834917622a1c5948ccd13510d261b48087010612ac1a48b2712f229747ad885f1e6a3d4c1d9933d07450ece043940116321244179854908be063c9e28387849e36d21a4c0870a9241c41a4437d8dba13f44ea43698106021c2a4836917622ebc5438b2911a2305c5bf4369810e0da41be8083010e297446d935914e213f42d74369810e0da41bed07102762c9a1b4c0870a920d264a984ff06910d4e1b48f5a869315ec42e90f314b629720a8c0870277287c59440db8ac24d82041c13b000a30540d7800502764634002808301b504ee0418005035e13dc0438549027615ec43087c31eee254a09dc08714a5020e041835322f206bc002813b1cfe217c79a815126fa26a20a8c00522de04ee149800502760cf49c8925305de121a09dc1af010e2a1c00284f7010e15242b289530af6217442f88610c121f0c2918375027a1c1c24383b302a104762cc83d2810706bc1a98387000a15e404182ed0ee60bb416e813f233e257c139897281070d4c1c380050af239fc42f8f3501064df44d2408386a60e1c20581eb000a15e473f88610f86217c3048f3510ba3b1c0b984f7093a159409f90ad21b60c8c041872928b20474089866d0316148c8cf8153027600cc04d85c305a61eeca0a87a30f4a1ecc40f80c706920df208ed0e1116e269c0b99091023a042434b40838816495c87080051cfe217c30484f70a9215d43c5892f13521c8c52f8082881700142bc840b0ee704fc56887731349102e2bc8005027e) (ReplayFast.packedGroup 6 0x2c3a0a8c00507fa2e9203cc74d0cf21e1c3c2877b122a01e449d8acb0162064476681af035203dc1b4852b0106054453b885f0212408249dc67917920644079811a80f319e45e185930b2e24ec02289150322070480b8021217202f40d7926100f124ee3a681c10e463a6c01083d9125f0d8c9124679a0fa1d3448a8ecd06c619e439190170a5e24a233ccecd0cf2012449746799d9a24bc65381d70b2a08f400885cf0b261d341b1877b032206bc0d49261186a19e40f4926703fa24d633483a2922b488c9218935122a329a49ac1d3001600240ea85970b2a488c83e828d063f1c8c18f91e883233b345ee904d0322488c921892e832341340c882ab067240241b28fcc83232f74766904d19ce06440048045125e1444499c00508fb433c70a847d048233a42578d90925f339c494419186ca0642494c1950009248617c87ef080d0a26082831321f60a220fdc1fb24c9065670a847d049e343c71384af1c7d01d67178d51049a36d2038cce318c6028c0d780ad1e3a02f4012804701d203dc03a819503b235446628c5b19ba353c1b28070832b318c67180a3017a011c01280ad0162248469b8d5d18be331c6af8051077624a403987a90ff606546a3814f12d2259c4ab896508d241a430b8afc832b0d3c0ca8a89151a11a413c49299a6e07dc10682731a52351c57e825906ca1b1203ac92900e924ae95781b880eb076463f8d0f19aa38bc6dc8e2706ca080c02883bb0b8e1a5c0dc92ad00e924a61268ccb19e236cc6368db512e601c6038814f0d2d249e49a896d12de021c91a49258c6e16c2490cc9d1f86338206dc1b5035229f2010c02101b51c5e01087168ebf00843af41178042045a1c0c021070111e601084788c83008432046d580421b5206bc02101ad006e010801a82df00840b7419f8042067a1c2c021070905de0108176923b00844cf491980422652484c0211241240e0108c0281c30084070490180424822335c0210cd5034601080d091ff008484c44c78042131a47dc021260d23e601090ba8653008419448f7804233621c7c021071d0206010808091eb00849db48f180424ba2477c0211fcd103e010840e91db00848b848e58042383246fc0211bdd236e0108ef0874300841d048cf804241fa03dc02100f522fe010901a917700847ff48b780423f1231ac0210c690f9e01083e6914b008474645b1804216c2011c0210045223e4c785ff12bd030642e8f6d0181221e4228a2e8b37166c9984881974a17fc5bc43ff80420ffa1ebcd5307ae36da43eca350bfe2812437c2431ac111b6010846c90cb0cdc529486183d2245a426c4ef09be4292422c29301c520b65328085136520769bb8b33168e11845ac480f8ba24f92379cadd0de61f2a404c1ad0f1516ae2d58af6900b171c01c820907724544a1547ff8aba48c426246f3854a0a7c37947cb99ca243238cc7190f9637b414f8e128f971c6415282971bf11c6668e8cff05323412379cd3d1b3d033686180cc8b531f8c2d489068b5b07140e091c68b5307140e091c719c6166c2d487190cca10a447685ad24621bca38cc7cb11da07140e08ce3016607040e383610e311f2e22481c5002a070c7ec80dd04cd1c663a1909a8de71f2c9bd85991b0914ae29592008bd300840e291988bbf488c0e98045194d16ae04189d886a72b8c19ec08513b105e64ac884b28b6075a060c9e720d628ea03cd0fb03ae165c3798178804301e449588cf0bbe2fb449280c10bbe233c03c892b0bd216ac010808711be005c0b9909311e20a344978353067a22dc8048be080f301e45f6892480f317a42af88cf0bbe021c2a487ff11be24bc45e81f508ae19a403c45df8bbe233a2f4cbed119e021449280831211177e042890884c31c442ef417985220b0a0aac3ef1dc210b208ac4cf20890436347871880b31c4427d849d05ca1d2c13081551fa23d0c02c85e9021a04540bc92e524d10b8617091f28fdf02347f480828fa3151c78447738ee61e6a3d6c7ad0c8e1f423f1c08511951f4659e8085141d1f0e0428a0a8bbb157c3788bb9071a17723ddca5916191e86472808511751e7e05c83f118651a666f08de71cde1aa473442c5858a37446ed86991bb90b1616286a30d3a378a162c2c51ba51e6e5ed86a10d4e39aa3b9c69f0d5239923aed41d1e091cce2af84a3238e338c53380b90e861cfc20c8771286d1c9642f944313d51c4e35886e58b2209b236fc6e113b11a5e5588da481870acc06141519eb60542336c5cf1d89190e859879e8c6713fc27e893a8bfb038c4eb45c38e860b022d7cb0114a61f844b545998aba525a2c8c0dd0b2115ee0fe82da8a073d7c28194cc8af32c0c3f08a54846b08d4542457793b6020c57c456599ba353c2578d58894b426c77e8912890f277473b89ac88170b2408082c0832f23bc046819686832734041834087ff1ca4778831c87630ec459443d3928628ec3f089bc879f25145188a3d0fc226fa1e3c4ff145d0ece04380e287170ccc51d41cb839628ea0f8c369139107b60f6838b03e2265a1d1cad7139a07d4524439f991232142578c5483db0e2c63081ed18d10e2e63881f11a750e262cb828c86fb1f844a1436993a224cc3f089aa86832b3c52289c921262b32179c03d13c50b6e5658083139908d69e189a682a315242be8151134905669148eeb244d)) (q (ReplayFast.packedGroup 6 0xb9e1738986924b31fc636824d18b5240e08282c28cff175433f445188a6114426d918891f7014c78f934c91f327d40438b5a905b17ac4924517869e145c042882d148e239646388b788b2394a453c34f1339227e04289cc90df021417489429097078401147c391761e7e98589028f371b64397416785ea0bdc0b3822c8ee734ec67c82a71bd1082e4538773041634ba3cac41f1f051dce10888a68eb322ec9eb4725913e2d0233bc69508d2118c3e186768cfb207404282488cef4e042318b3a8cbf2e949c08b3e8c933b842e986648c6742cc995437986f241aa313c6892439182670d8d8f048636c2069c8f901a6008a291c23d03021902265c2cf1af511b66f28dd70d46377a162c48f0ab20b1220bc5d51de5051e0d5807d0e960f9c13a81471b7d0f9e1f381a916b50f9e0d4808713e90e9e3548e3a860b06041a291e8858b10c421785d507de197a0a3c1a9028d09260a48a1908c228020a4c46b08c627f20a3c07d03561e4206cc2c50ee61a943cd40af8b3a0fbc472407d81b2124403e8659015e03ec995875521663b3480b893a815f01f40e084910cb203644a280af028e176c0a4871f119e18348828676829301f40a390b30922196406c8945015e105c0e0879f11f215844259017074e3b5a0a3c49100fa196406c8945015e03cc2b0842d0a560fbc3a981c1211a0ae447d860d125219da057c5611d9a075c295901e80fb06a426581ab0cd2124406c894500fa07040578085010e2d7c5ae87110aaa0924a3889830e0e1d6445586091ea64f1431f8125010e021424888f90292051c1bd846d0aba0dd42918b508493132c34480af010e021424880d900fa1554124823304ba06ac5af8b09168e0ccc2b48ccf1c32308421d8794849302bc2aa84910382021c04280d9128a01f418281ab16be2c240ba83e70c820c8c12443e7892203644a283050a5a14ec29e819d1096189c13340af947202bc265849101b225140e08259060a23e4131864107ce14b429d862783c23b346ba842c860b02e40bf93ac815f036405784cb00fa0c1405c817f275a09744f28e21196a36c4358824f1c350c160d184cb0cfa02bc06c807d047a099c19181ab060a27cc4ef89f914a224e2182c3050e4a2502182c305128e43dc4f543058a8e1a548118305278a18fc324886f048610fc66486b50c063652057c49101b225140e08181068a02bc32044cb892203644a288b70352132c31980fb042e189a319c0d9038212444a281a9099602e447c81248997124406c8945116e01f426589510356068c4aa89570c7e3c5421491cd04da0c8c31949578f1e1b124a8c49101b2251445b84cb00fa03ec95d82170126023c0d586c30c7e19444a883f11d5a499c191863312ab27cc4a08a310e4b28cc94e94448c6718cc39289f923ee27da392c9550a8e4c5c9d0872492ab290451e4951842e14441354945808a00fc07d48b79aea075c33fc5cf0d85132e0438085092203649d2807d03562d1c3c78cd71c6a10f4721407d892203644a2807d0d0e1b0c58a8bc880fb02ec05c81c10ae61754215841900fa1ac433f84cb120622dc253912680fb07042ea8651117635d447c80d9092225444aa807d0ece23b647686c680fb0364248884b00fa44a40344955892207042b982190d8e06743b3884b0a7e0794253890892a34354320494581b2124407d803f25761a1c57a86c3042e35d249dc0931dad24a630692de922b36c465a82411b1d234e3c78440909715cc8f581c100462464026842e8bc316e41dc85e1271d20362dc83bf03fd15e62bc896c8f7f3d2c9ce474b946a21cc37487bf0e962ebc3f089a48e971efc3a58afd10e61ba40418fe9002e2eb23dfc8730dd2021c541474b90e61ba4043874b035e51744a8474b90e61ba417081af1349055e2c8826a80b304e438884fb05ca43cc3a588d300b21efc0ab472790e61ba60da8ba48cf30acc158847c8c873f34157836682af07dc0ab4543865a47d225ec32f099e4f721fec4c312510da613e8a26857b3014605823f17d50aa640680a319c50a8e2ad875283df385441f82430552389a0dcc2bd0c85064611082ed21a20d9404481d881a303443498dc30d81034639380d104cd05466258f04806301e40a88d31006202c4631819112e6369410481ef152e4a9c6b241918162415a018c07902a234c401880b118c62fd439881af036a36fc3a1863d0b8a06a40f889731b4a2b2c1518083037212ac3744151816201e42df91c718c64ad412581910e8e1cfc0a89461061235341b4807918c61d0c39f87870f0a471c3188bf5035e06a40f88acb010612f43108a972706188a1b4c2730f0a01e40d7836906ca350a1b4c2e713490646058807920ad0546058807918c61e143a18191141a05420c8c07906ca0b020a8cafd04e62a3a03cc19100f2176492386f51d7e2f0c0a88743009e0da41fe824f1be60d8c1658e1a87fb013c54582cb1b410da603c85d91786491c37a8ebf195a064403c81510e8617645e1804f06c60b2c65a415182a201e42ec81d700122f0c1b4851108810da60a880790bb2075c0048bc32572329ca0787510ab607620a8c19122e901e60c88ecd122a01e42ea8bd503ae212c004804919ce05441b3800508fa0c2428841519d9a01e42ea81d70092339c3bd87850f0e001416d81510106150c27b8a3b1cee) (q (ReplayFast.packedGroup 6 0x6444ac863f06ce1f843c289710cca18b41b3878512ce303c48a8969011a28e450989e7080e0de42b2496983520be24b3c317244a30342b382b12182001488f847c84d30d94220423f881619c403c895503ae4ae443a800703d209a41b1823e92b3102c0a9895912cb0d8c22049598cc600543a589552232054c4ac896519761a7c65f496582a6102c5e986630ce201e44aa91190cc207045e6844106ca1d1c3a18ee1120646cc134826d03c2066c46f495992aa4464331867100f20864205826892ab1754338c40b02a6471a2b2ca3b010e2eaa205c1a9036a18c4205866108921992205c1530baa17242058bf508921d2c338836506c62a5c4aa822b0462096407c85650d521a7c71845658aca36d24aac74b006232d4658895515ae0cdc524495584e6082464b46718baa2552205c1530cc6102c2ea9056881717442ea8597035e0d9435e830d08162594096867112b125962e485d5007a0a6c07d46718baa17441b2840b06c61af435881af046e17242ea81c500460a6c33888f488170c3420581012136121a14dc0bf01da095c11881fd139a257c524829b1595258620185e092ab054c82b43739b260dcc6da495183b60bb40eb4903a38e3f1c0268049126518be0a98bd323aa4b0c75291c70baa16c431786631dc242a42548005223e413c23e48df91b6029c46f8903030d21860c8807882a703cc0da81d902a6254422488950c562182270c4e106c125460a985d5223208fc430c04521ca0f641c8c36304d908fe0da81d882a72544752866302a6149411f8631216e06d433080430b920e44118886105b508fe4a88663035e42e453382bd01661d1c39f87431efe08fa4a8cc5302a6112443a8971110218c485b85b1008617441864881816621f60d480689013216c3994153836a054a3f0c7890f0e198a3aec2c71bea121a2fbc5f70e66079411545f7922e01942fb4733939a2b2c524801715a9111609494168427084c22246cd8dba0f4e0d780050d9a020c1e946cd945e2ea436689a28e2706bc5c48b9114ea1f844c9406999c601a42d391c70d3b0d8ca3e45658d3a36ea1b0c83f1dc21cec330873f1e0908fea1b91c7227608fa186c2c91226121a034c56500d20d9416440698aca0af48e38a6719c61c4c1b082c100d21dfc3c2830d12e20ce44ac430d81721944399830d06163c12389d1c700861594671836505fa102c38980688e671e6c3ae4069835e471c02183651f7a159420582fd01ee0ab407480f302120af45338ce300d221f4399880890fb20fc33181498e7e4de2034cce3238e20fc0d7804306ca3ef42b2840b05820bf407b82ad01d203cc08481b501620af4533828510121cfc7bf847908523ecc48c80211f4e13d403485f103ca0522404cce3238e20fc4a881b50162198c99984291f66035c7d392ed09ea41a40a4ca990c4605244408aca829345140a4887d15a115964a881b5035e471c671848706c6159478094771011159667191c712a2121c2b2883f8e8e10ac3314809857a471c5338fc302623c0407f873310123c122b2d1c7286e08fe8e380050736385441f823f0ac925460d791c706ca252e149909b1e06244a49ec105052124e625480ff0f8911ae49c846108d62bba49ccae708c62b92493c5750dd105e611e85950b4a05e2488d40f0a7d01a626d84df00d1239671b8c7f04263802466c5d50092075a464c631112922de19e89d2916b18c4a1c438983a607540058388915722ac05948ada92a4f422efc5df238d20c6391946523d115e619e80e313a5121e1a98a4d036a11240d481af0bfa15e4493854709fe121c41885fc915710fc8b18440906306bc04385ae902f0cb41ad8811102e3db47d291bf1ec520b612c8ce28a0314040ef481587063ecc5fb8c350dd60fbc2d845458a8a4e620efc13f03bd178634e85e0815f165405744a58526129208ec347023920360fc893c8403168c1004731805a203206ac0d5241d177632d85dc8b0729a4a5440178e62005a28dc6d90b0514660e2882c85fb0bf42d44517a39216a226ac1c70da616c2263c1e7098d033e0f580ce872b12a440a4377a612447c1ca8c6286df021428b89b485d70ddc45b405980b206ac4884059834e02141a788c9119a12640d88ea3128620c41758a05207a016441342eb810a0b5c0d381b109323a8c41882eb10d62872175c08514260ddc1d788e483bf077c28d851911b1077e2b4870709aa22b20d3c783069e209c1b781a70e220bac89181df1155069e042832f034e26f21b7c085128651243c1836e85d7021450982d7836a0b5c1758503835629b2175c2d7036a27d428182eb11690b5e1758085147624e428182d6927306c40da83db1272069c4c349398362252c281898905d6262c8498938928f497416348ed9d9a35d421842018b3e164c100487b90f62cda453ca07010a2ce2285cca72596471a246c2b125950bae246877d1d462b1c28582eb037a06ac0da84dd13ea261c53692f707550bae246877d158e137404282eb11961a1c476876c85d72b1c285808512862734175877d114d228e489909b02620404917489d9dc6490c91184308d0b17c44514583862a155a240cbeb1872093460542e79d621a14173445189021a2406e84510f121e0c23b8583036206ac49d8085104e284c51d89bd12860cbc1728139113924ee4fa88b514d9) (ReplayFast.packedGroup 6 0x43aa145c28b1c7d01c61b280708dbf1ca4a0742a7854e3552145cd59049a36f2038cce318c6028c14587870552158478e8913059201c2145cce305160c4c18a8c630146071c36f81010086008c0da81af01e606a4781892511fa081c3994719846a2ea2103c697041a081a36fc48117fe318c38c85291e1613140da800512260b242ff85770c8a38fc57b80830dbd1c66164891309022ffc29f858115ee2764041855d00e10a2e6718c6312161694145461f9b82187c352869b1c99187e30f8e4a8def00fc8d946ab8d6e292a345c25701f519263e286488cf713fc4a14677918628ea1f8c3f12151046608c827c82c7058c781465f811e420a30fc69f1ca1182e3cb88231a01145632c815287bb22f428a861e8707141440a83830c160f7221bc65f02ea10da32fc833135d195635c91928287050c1a6444b90de112a1eac2df13e90a7e10c83d4852f1c6414f824f052e195214fc29f121919060d781308c2b252451345ff890e2bf21bbc0851d46016422883771456282450b82eb1441177e439887b0bfe24fa105c2130415175e15f829515f9154671e824d1aad14ee35386a11c79149e04282751395134609880a31e3a157402184d11cc606b4949834713c50a5e29382a5052e368a293ccf7053233b2286c4dd03710a7e14f8caf052e32ca14fc2a5053e32aa111c2231e8113ee2e888bb0ae2439ca3083470f3d0e3e2e88f150b4e1d621b4caa5010a2722006c1c7001a007c47043218c5a1cba0c5c67b1d52062a0e8cda5053236820b6c4230cc505ae10b929482cb0d1c9a481cf0562293c497831680230d1c79f93d70d0e36a4345934900222f6426a8bc710921b9c415831704b2059415c8729026a1b7480484a7185a097c2c2858702d627d44398275144905ae18d817104fa05ac042934903ce06c44a282e712023aec07d8eff01620f7c1ba898709f6220a0b5c08520b606c44d289890c8a24c20b2c347269200445e3884910564f5c6d4868b17b213543438d170dba1b9c09a872903ce494463181b122760afc16e816d02ca021482d898682cb27d419589bc81bf26944bf845d12f901764918085107900f63548e1480233cfc008858727ae1a1c1a3872903ce06c402e85d90ba21bdc2e585d700ea318c671803d07ae03cc12c8c57124a0f8411687b107860da444786a30d52270c0898cf480bb00440d881ab1e7e161c2c28581068e4d2448e93d70d0e4f7c39481e700ba073c06f80b101e6059406a8ce31232198a0b2c1cf0e52079c12c822913d208b416e92511772173430a803d02da21cc03a816b02c905b60de832b0aa105ae32289cf04ea27d453690d9130d05964018461114d037e8e3896118c5017600881b11e7e161c2c28581068e4d2448e93d70d0e1ca40f3805d01be00f4355864d0bb6105c162842d01e614ec4bb831d0556096417381fd152a1ec201ec12f008600f40e88a4b238d01761a387290ae2198c0f382fb05ce013c29285e522760c841c74011a7ae0d1c9a4882b0daa23c400884df12b24f5c34393df068e4d2439481e70a1a05940b6816b09360b240e8811d0b22149407d4011868e4d249eb882b11e21ca40f385710bbe07442ea811d0b223a6c83e80110c82149c804852f036e017415593ae8bbf0d1c9ef93d70d0e20ac9a486d511e2177c79f87291b5215c4429823712c6405c63180f71e3a02f403a804712ca259c32f86770f5a2d424b3c08510e619dc51187ad8f5a273a4b2c96504e2227a4b2d24d04e6197a4b1c7471e2e174c4b185bf28224c0c18982c125460b1a4b1c0f71e3a02b416383e106261b2c617930290a70af48e3889111c5177e0e78347269220ac36a93d70d0e4f7c39481e70bbe3c5c4b09469036e0bc4429496184b208dc48089e88bbf318c67180f704b2177c30a86cb00e9256609281b692ab1de49394951807e2f124a0c295057e121a379ce2f0de631ea49fc89f155124be0e282390eb121e626e84ed07be42723f0c7fd1c411f2e16084868c5f18bc7f0833114d917866a785e11aad1bce6bb8e23248a38b2317cfe1161918ae0228950852b0a5497043cf916e0f3c19e905b15bd177e63180f30459155e31b862b19c5069625184a9034a04ba205c21917910fce2e7860e848330145e8824118150f3e19e8962878f128ca3088790aad0de601986bd0d721ac41bc83731b2a25846cc4379806609041b98dbb12c236da134c2930bbe4344658823f854a32420c8c6f315ba1f2c0c882411b460a5c6d641918de60de46594153847e054c20582690cc6121c4b89231238e177c28590cf0baa076c0c8800b12061bcc220892f051d09a60da8449238e17540ed803f00021d1c3a18902847f255431f8153081608fc31789710cc6471c2ea86650c5a06d40d481af04d211043f083630efe1af41e791c706e6100c338804d072e0fcc49f83c7145e116c9d0896713c124fe4a0845b127d25560a9840b047e18bc33181b5035202d43f0c4410efe1c4a338cdb304823642317c153081608fc01882ed12aa19c43f085ad238e175475288cf08821d0c16183630e8e07340d7862f01fe1b924aad1c705624ac4002911f0cf319e48e347e182a6102c3c284408ce3054c20591c70baa19c488c423f8816054c4ac823f0ce31ac422043798de6243414b8cae847f054c20589650816054c4aa8671047e))))) (q (q (q (ReplayFast.packedGroup 6 0x35fa08bc29b0baa057c0ad815d09e204dc26f81b1034606bc24b84911db6130c08b86650c6218b496a88d2822f3b6c35d85d511d2145c08b8457059a094408d89cc84a30214715891f04a223cc5f2811b11a90b360a681eb0d2a38ec64189b916ad0b261ea8e048537056c0af830c85131ddc3a6422184424ae2064cecb1221000e064800301950a0e3c4892684d336f41278cc084571bac37885b0844f25dc7654213971a19bc5c04201835e264a0e5ce011be60b346bd41a19b7238dc34f8e3c833718ac15b890482ff1cfc3a182c311be0fc445f4105997610246db40d1858e16a2053c42b08523e9c26d885080bf03440828037014e071c050853d02a6017c246916317aa17040d48717030d04ee502900114390346053803702a6017c246842b286e10a42ea8005092604ec1b0877f0f12034209dc56d0ae203460688153014e108c20c80370baa15bc07493a5089e1ac427040d1814e03a401b815300be029c068916317aa170424681c71e2a0c5438b40d182a603443c2865306c61b02068c78b0d620e42053c037091a054c02f80690f0e1d1c3bd878500f20d8c053852d0e96034409d90b32366339c0058005155e05fc39c853507da0a342cf8eb30336254410c826f017e00140d08083039628720d0c88715ed066e03c90d1007e066c75d417f882220c209dc0d100d200dc24681530e7e01e402f81c705561c5a068c0690e8e00dc24680a70a5a0d8c0a986530e7e01e43c2877b00be3b2c28884d7003202a47db800505224e6c2cf901528c21a4c1378217040203ea053c363006e054c02f806904822f4c329873f00f21e143bd8747120646cc0d0841b0f8a04ec08281c70522167c053817f01a2008a053c187014e03ec10b826682770904034873f17a6054c01b805f0e8e240c8d981a10f8a0d8c03c81c70275080620d8aae8343082433c800480d30d8c01b81a11d9a01340a98425038e01a477486e7232618b45e982410c920414148813b81aa236a04bc9531286268c00b89a680d300dc03481a11d9a01340a9841b084a1dfc35c86b10ca204ec100879b2736025c5e986490417029c13640978032054c32881c7012e499a100c03700d206843bf86b90d6204ec0a981c7050a24247668237040104ee0a9865105563b3402681c702760a14141890900460794480822e8277054c3cd851127362f4c3e281050276061a0d0c03700d20ac40a9805f0412001423e81a104160c2403480370562054c02f8209000a11f40d0820b0506071c2ea86310b62464c35e877f0a361ac43c486550556084c11382570e2e03b42bd422784de251477d4213800a08dc23e420b8522006428842098aba1e020d0c363006e01a414285110dce1af40048d750d62169414381c714c6025e10b88f480d300dc0a9805f21664b2c91191b303d600fca4990d100d21694373879f0d7a121c11780970337095c4a2412b8106211204bd0cf04d20de43384069806e47f48d9405f98821b4c1598743112e42cc3ff403780be01a48e38c630c6214b43a181530b4e174409590e709aa0fe43e686b90f121af48309149152e025c2ae82b50f2e00dc25f88b509b6137426f85f904ae078c0d08733041e08246da8d330c0234e2095c743055e48ca080c6a30d5236e2034c05f06ca01a40a990b901ee338c07980750146249405e8047020204ac0cd83d707c20f0c1058ab68337017c1b1836500d2054c29290b901e6040409580e9164104ae67186d3038e08c43068613025616c2080c06902a6338c05180bd008e03cc07480f721720d941b1805f0da6084c2e585190202103c095c23905210406866861a80d30d8c02f86d3038e01a46718bff090204ac18a831314ae104c05781010426172c28c819a84270f5c03a8365016206d40d781a901e6249411383e10786082c55a89c31566256c5218a9509fe053c8a2410180d2338c02f83650efe084c334825902021ad411581a90745084e0348ce3038e017c3698bff090204ac18a8313015e104c1b186c30b96066e26a85f1033303a413740af87de02ba095c06919c6028c2408bff06ca017c36981c71d96242c767940f051202be2ca853f015e157437c406980be1d0c2e8842b0852108c0958f1514ce0af40348f050e7605543bf92a080d33c5403485a706c604ee0cd826c825704ac296818100d104ae02f85d10e860d8c64d84d5229216f4122807110f904060f58e85122d01c678a83151e09017e0d4821300e201a402f80978a5a18c40a9855d094610a420a841b258214fc39f83150db20f1c433405f80e201a40a982130aba131408084b5042601c40a9855d1f4e13642628101021201a429681af036a0d941b18fb30946071c3ca8f0528c21e5c0cc812b01f601ac17984a11202025c02f826f0d623bdc54b891712be188c56589cd0a9204ea095c101038e16440958e72833304040d781b500d20d94038815304263ecc14290a301f6095c11481990535084e0d781b500e2054c0e3836510fa18c423584e7059249847de85110942012c18a828504264f6c7d5877b00421d2c2f8822900620b6c1398c9e89cf04c448985aa88d714b40a9842b083210a4211894b1e2a0c5426b80bb01e63ef416493bf1e0a40542738c3107be11ac2ff479fa7b63eaa109c7cd04622a5c10982da8a5b14f429985370a5a0c4ca3047978146) (ReplayFast.packedGroup 6 0x16dc66e801b0c79027e91f8d31075e0f0c1dc8c5b1a9e0104067925b013e3492067cc63247e326469886a9019e34941c9843d08be355c82b86b10e4d033e91f83b91a9e0f0c62d8041075e471c12a82591aae054406787cc82a348fc21e8d311a9a0f041da86a906a209e43fb87b310aa000c0ef858e819f086c0b487de813f07ac10787df02d21f32019c6691a621aa42d985d300f6353c92d803307720c64692843d04ae331203dcd4f080600cc2f0406183ce2402025c3172326415c025801b062e464c16086311f564ccc33193cd12ee108c03083170146010c9a486df1d3a04740f3825924ba01ec14d40618e961a64349825f089e264426d85892545012e18b804b06ce0adc17790d100c218c47d5933324ba07a40da9057035203cc404406180960d9c15b824521a20bbc0a983170c6225dc9a482d70cae497482b80430846236c0d480f311de1ccc34281ec80970c5c00d83650582464c35888cd0caa4d240a1821701da09ba00dc5d11882027c2d691c7258216fc31880cf21ce19940a8816104da0ad4438829706221bf415d836720c21be435e86b90d62055431a801b0d9e224c025893927163bfc09780611da50ad615a880e852f310404f80cf02a209b482b806980d20d8c804426d82c20544620809f14c206bc93041619882027c8e38631019e439c2e8866502a212ec25c905702ab1af40348871085d0546620809f238e18c42e880cf0cca439c16b85bf0b5a415c35e8155075e224c53d8151097209b20a8c155075e224c620809f238e18c406790e720ae1ac435c86bd0ba2199416b815114c249840b082a082ab310404f91c70c62033c87390570d7a1744332815514c202a414b926110f602448ce4297897612e43cb426d89f61e3a0aacc41013e471c31880cf21ce415c35885d10cca0b5c0a8c92f0f1d033e620809f0e86415a04fcc410ba2010c04f80cf0e821d240a88ea50cc209b43188a6726f1028605180a114ce0af47824151819e1d043a1809f188202cc0e280b902aa12a407f815082ab05540d8807b000105567808ff12275033e04f8c41019e198c2cd90e702da299c15e84290856055416d80b310fa0a5a16dc0ff188206d40d88f0122760aec47f913501e64aa4173409f85b6310404f80b285b7010c0678659216d09b625382bd038a18c42d8409f98821d0c0678a67057a0b6c04f826c85b71d0c2e885a50c5a19447bf84b90df109b63a180cf0d72310416d85a9057621f413642db8e863104067887d0e86033c62085d10cca106415e842b14ce16c4368853f1cea1b3c16b878f10561d94a0e426d838652fc48b87a0813f21d421584290b3e167435886b91882033c15e8a6724fa45242228123057644d493c8157013e0b6c136833905cd055e2d180431df6055a16dc09f1cea09b43b3872e819f31042e881c50c6220e448580a30cca108c20c842b019e0e3c16d859f0d720b5c3c7927d229216f41b284b7113209142fb88be85b7028c06782d71216071402186dd033e0e0426a878f035e210c19d89e30dde0f4a067c1c51216028c0218c4105e6067c1c084d50652010c62086fd048a0aec477917511b623f416d80cf15510ca62538c410dde121c625804302120c447c589e285e707142cf86830d0a1be48a484a3048a048c188859104dd0b3635e86b30d7603d4164ce2b1b7e335c71d8e430792320a14dc5c913d2216c49f42978f2602ca0e9c3f3216638948b18e37008a074c0f580f71c5a03a40798cd3054231f401685211ffa359a144d09b0f95094614885a5047907f62b88ecb127a14fa0eac50724260ca2099c59709f104b60968599026506ee6da8aab1b75057e26e913e82bb08f49508ecb1e25056e1b388b50329051624a848f072d050e11781e30462073c31a84c6828327d45ad8a6d182a2b8a08bc15f028a05740d7829b022e03dc0a1814117921b0c5f481fd127d05060a18117028a056c0af85170282246414d8045017a02841ec815d09de137c0d881af17ce3b6c2618149037610fc3c78723063a1dbc13186b5045d06ee27584e50e524de41448562829305140ad815f0a2e050448c83d9008a068c0d78149069a1a1c3b741498c121ff434386e48287045c07b84ef028a056c0af85170282246414d8045017a02840ae84f109be06c40d181af17aa17548b18be70586030c0dd864f029207542d885f51f0a050c3f041d59252183434285f8829313ac2728747029106ee27584e5112a158c77041378376021461341178536056c0af851702ba13c427784df035e045c09b85d50d621ae435e8ed301f6075412884c31f6e400c76642519dae11f430a41d58baa18c412b80a9047a08bc2fc81d50bea16c209bc1170536056c0af814102ba13c40d881af194e1aac12884b5026e1dd43c784c12052447c0ca861484a30b0c14b8486826f050418482550522165c2d28d21047a08bca16411793fe057c14d869502b605040a2815d09e213bc26f81b1035e053408b80fb0df61b1c20682cd04a219647db8ed714f61db446985e9026e021416d83fb0592121a16dc89f05c609c46d742cd8c2e3b341ef4251835e068c0af815d02b60a6c08b80fb0df61b1c206869509de137c0a68edb09861104897825b04a20dbc1958e2084a33b6c09bcb531c162b042d0839f041a09e43fc87990f4e07ec03b8d810776)) (q (ReplayFast.packedGroup 6 0xac2488e2f1c820fe434a8db919c6080c0748cd500a2018435a8e3d08ee10f400187b50f721ecc1d687990f4e21043fb926b00de11bc13c8d7b05d2021c34b821d138d01860158e2f0d2a38dc36183c30b7607fc03040b780ee01f60798c6280ef01f416b83f901be31fc03b8ecd1c4e4cac5e4805d1c6e05343ee82111b7101de06f8c7f00fa124471782d71c820fe40f58db90202016c02e814d016e04ec71383bb0fba01dc71b87a30d6a08647728e3d269a35ea09dc491038202ec05c8149084e3b5c2bf813b03a90526244861707963b4c9ca811f1dfd04ee16b8fe90afe1e3c39481488203037c16b8e41092230e461e8ca726561ef43aa86ab233a01342ed90b30d86122405494350aba405c064892f00b6255a06fc07d05ae037c047805c81bf00fc24880f311d902de0a6849107f242cc32f889d1c4e4cac63f81eb0fba074a02ec1b700b70d3c02e8e4106ca36e470083631c36016c71e80b718c6037c16582cf1be635ec76e829f1c7e38dc107844d1c0d037e70d81a1053e132a05bc0b71c820d8c02d947c816f03a411980b11c820d8c70d83651c020b2c6f980370392094c3f980f700b602dc05186df07b20b443ba870b0e0a13b426e81b51b72017461b826f053e05ac0d083e522422e9406f8e8b0275016e72083631c360d9470084cb02a204040ac83f90be6390405b83651c0236e402e8259194e338c022829f02d638dc4728c7f06d639c451a8e2703c2016c08e90b282b3390405b877b036a0d8c3e9805d02b22e9412c8ca719c6149402283ff02c3023451a41598202054612c8ca68203017407b82591c5e338c080814f853e38da05bc05d0e9602dc0a78259194e338c07b8e2f0202102c71b414f9c820d8c70d83650996380205bc0b7036a39046dc805d0e9609cc1b28e011c7a06843508e2f01ee32f463192bb01e231fc66a809b00a2053c6bd81fb0fd61ea43db87d9018e0ebc2da414f853e318a05bc05d0e9639041b18e1b1b720d9405b8ca718c6053c71e81a10d42173c717848b0dc602dc02e874b1c8236e41b283631c36329c0a78e3d0d4243bc717414f9c02096426540b79b7201743a580b71c7a048635080ce816f36e402e874b016e38dc35480cf81ee38ba05bce4106c601742f580b70d26155c31b8bc90432238a05bc5eb036a017472080b7084211cc3c58e8f0cda0aa205bc5eb036a390402e80b70ac21e2a05bc3ed085a1734074908b0c31017602e8e40813f095c6bd405d813e0d947008db90d2a0d3c05b81c9019e08cc06f805d1a1e01246208e3f024231fc355820d1c7a09e43fc88770f32381c9328e371af6173c10c81d68243033c6dc8695069e03b407c92bb19aa1b0c71b858d00c309646bd405d80ba02dc34a8db906ca38041b1809f0392033c11980df197a02d409081a90fa60a0c61c8c3d0212044c088814f000a121c3898c7f0aba241424887bd25720dec3aa8061019104860d781a90f0a1a541418201012e18ca06fc34f016203a4079825319aa31fc3fa8051041a1f3c13c81890ff200a40a7949c819f0d947008db90d2a0d3c6cb8ca701d203dc0798cd51c5e31fc04e8051041a09e43fc87f710ee1ecc063843d1c7a1ad46c18e36816f06a41b183651c021e1434a828300ba00dc6718c63125a089c144894101ee028c24386dd008602f41e9855d234a10b204fc05d14761a54141878506c6386c51c8a2f01131c449cf867b066e37c202ec77f1c81016e3a581b51c822e943bd808c808302242c2802f01ee00bc04f93d704b2016c00880f300ba06c4020405d805e071404283d90c1e074c2ed85cf0b2e0e1415086f30d522cd2020c02f0ae2027c9eb801109a2017407980890b02016c12c8239129e36a41a3872900ea02dc2cb80cf008205647908b7309aa08b417382fb1451033e042892301be17940908d0e816f00bc02e8085002216042688f111fc61bf4145405b805e027c9eb8259011208e402e8085107e016c9e686631f56174c20c82ff10b608b4554409f811208e4017805d038a1ca42b884e311761da4439809f107e20e402d8663267e02ec78281b111b60c4c4a38040813f03642e7853b00e902264a7802f00ba028c0428f3f09ba127c33183d9017a3c74491804711ae09f407b80750362037c0898d0e80bb0714019c729006500be39485ad005e00ce2ad87791f2625542e888f6805f16b4042802f194e318c044809f006632f402e84990efa1b14364825f257900ce6318ca7010a02d401992ff167d00ce2d6808504e62a7c0e782390065027e2ac82d7091e0b1421985db0c7600ce45d8010805f02dc05a824b0e524bfc1a38663013e123c318805b279a35447d58d53006600bc6ab82591a4902de042872925fe0d1c0d5866307f2123c0d88cb9013e18c402d8839279a3eac64c931d0c7a174c54b827d1fc629b465b86a90a9e0a4c25684af134a20147cd409f8cc616b48e3831d082e0b140c1804d0dc902260448fe30dfa01ee1348e3e80b7232416b9192808302140de88271fc639ec37f915d079e04c428f402f993248fc63191c70b7e4b042d6925b005e331412f80a904b601ec5308d4d082a109402083c301da316a020ce1f18b6010402d88db0a7e0c5416a8d3e805f178c92d923f1a621aa464c83f918c6026c04f858d1dce02143f387ed0f5e215c05b8605005e) (q (ReplayFast.packedGroup 6 0x10f402d8b49010a286a014cdb9005238dc02982110201014e0078029034238dc0098cd51b7238f4029805d18fe0f247138edb1d9a107410a8e2f1c020f0c016405d800603d410b8e2f156a3b341dc8e2680a7003c01481a11c6e38f46dc801319aa000c23f80391d9a2b0c713843d079238bc07a8c7e80730ebc00781a11c6e36e4049821518fe3804016cb570c0e0b94226402980060a7a007c003001e35ec014829f1c6e36e40078d7b005201dc63f821100b6000c12c8263194e386c07b8e2f0d5200b41a88e01042a1ec2016ce37001e35ec03b8c7f04b2329c07b8e2f078636e4354821100b6000c0758aa68053003c4168d7a801f003c01480f718c6329c12e8e1b05aa0b3c6f98e010556088a014c00f0026000c01480fb18c6089432640299c5e00a4671825d1c3603cc63f8d550056155c6dc81f7001e17ac0098cd500aa000c1678e01005a01cc3d18ee524d2162c16a892b1be6014414980391c7d01462e584d48073355401585c512560a9c14e8d0f02c637ca016c3af07763b0c713402980b6003c2f581dd0fa6000c1f980570b9e3804720802903960acc3c8878d119e0a8a014c76b059e386a007c01319aa36e471b8ee70bc607e43f68857001e329c67180f301ee31fc71783e307861aa468780290c09003e71b800f18fe36e40098cd501f203cc7178cbd18c62034042806d1c4e176c1108e0106a2097470d400f9b72004c66a8ee70fd61edc3d481f900aa01ac0168cbd01f6318c04d9415001e323c06283af1c4e05340c98edb091e0172016c01319aa3b9c3f6885703f2178c07b8e2f07c61aa41e18d0f060218146aa80298b6e310471f401381e2004a013c1f700a61f92009ce4101da31fc0748cbd004e329c7178db90026389c1dd802c802703b463f80e9197a009c6538db90072004c0748ca7005203a46538c630ce632f40768c7f1c5e36e400186a1174a027c350802703ee201c47d808526bd004e0748ca7015203b463f8c631c5e36e43e980030b02014400985db1db610cc31d825f1c7a1a843a587590479004e65e8e2f1c4e10c41dd8403002627ea028c0ed18fe03a465e8027194e36e401cc3af005b095c12f8d7b1c7a07dc47d402984be38f2009c08500b62cb2001cdb901be31fc0018e27002638bc1dd802d005200e40308cd501f601440318e4080a331fc0288e271c5e0eec01686951c6e0f8436182111ace098c12c86870f46386c6cb8ab90f660274037832f0189018e02886950d6a38f421e81591ace1e8c3d587a90f66215442087fb019602642c7847104f2027408a83510276365a030c01301be00a407480ee8027000c71380df18fe05447208e370d6e36e471e83c901e23352001c0df18fe004c05b80290072000c61e806300ce01940b4815f1aaa0184671415f9db6447c0af8c0082d303dc05b4063808e2fa40f486c30b26125c1cb4013805200e494d8151016e011c7208db90d6a38f471780df18fe00a40e180390026018c1fa8cd5087a2b140acc20d0406380402b8d5481df1a2c65340df81f2037c94b802881bf00a403bc25901e6329a014cd7b005231fc07980771c4e02de01c8ecd18c501de6bd80771c6e00a463f8db9016e03b466a40b78b721a5430140779af600a463f800300ee338c0568c6280ef35ec01492bb18fd00a601481f71b7100a601c8003005201dc1d780b71c4e3b6c06f8e370786464471740df80063b6ca4c8c62816f1a5439883bb1c6e05447174029805a00ac0148e271aaa343c2ed8ee325a20ac4a05407780a600e434a80730f56215c03b8e370e6207cc0ff8e271aaa16dc0268ee31c7e0ae475c940a80ef36e447d80de8073000c0f58db900ee355463180b71c6e184c30b8151222238bc71385c7007203bc63f83bb01d233540288d6712561e8c3d28ee5103e0dfc2558159043a35ec9a680de82b30a4c7008bf3230a24b2077c07700f902de03b8c6301e617ec05b8cd500ee318c67180a31b72000c63f822d04b238f41e48e27008e02f205bc07701d2318a03bc0030d2a03bc63f80771c6e02dc10a81491af501de0778c7f00ee329c65e8db903d6000c30b82191db635ec71381511c5e03ec1dd825f0fb238f46e787a282a31afc72040b781de31fc03b8ca71b72000c2fd822f04ae335407d84971c823b6c35580b681df01dc6538cbd1b72000c34a8093042e089476d8d7b1c6e389c0a8858d19aa097c07786c282a3021407680f919aa01b4717407780ee04060798c7e80ef040471b869502a2389c39880771af505460a8810100061a5476d83af01d738dc6dc81eb04f2526c3fc4077820238dc6dc815901d6390466a86b700ed056601681011c6e0efc0a88db903d61a54361806f04ca33520a8c1011b72000c34a81491af6085470083511c3603dc13186c2829301ac71b81eb03ba178c3988761045e389c3f68edb2166215c1d782b90c0a16dc71f41019b7207ac001861725760864a4c8c7f1af6389c029802d1c821ad435f8e3d1c5e4d341dd8f1e81bf38f435a8e40816f389c03bc3c91c7901be13c924b1acd000e16b84911c8238bc03b8d55016e31fc01580df020201740a68db919c6080c03086b501d238f434a8cd500a210f403787a30f523b943d988550ff649ac001858f04f235ec197813b84aa386a080c07718c5037e03b8c63032601dc6aa80b718fe) (ReplayFast.packedGroup 6 0xbea029c67d10e5007e67180b30e7e1d0c0288047048a471c15e8053014202ec782801f0072246402a862125da24040f285eb0bde034c0c38157058e018618580d480ab1d0c05d801f0e7e00e448c84291f66015489d807f09d2213470b82fa8073091407f803880ab0914040811f00730e54163401f803e4b6496e803905fa4cec178812e808f00ac023874b00a3196467140478166011c440802b00a215d40d88845089601541238743114501560d8888105ed0146059869500a1014e8e3842319c501464408050808f22040238487016601460158790808f220401585750af100ae015877b016500ae38e91c719c6028415e802b01661d0c1a980bb085215c478285a9008e061c48c812d1bea244c18580d505e9011e1ca80ff1be900ae15e8ce30ae21c748e38f0528d2194c2d4865b117606740d581a3216200ac3a182f7094900e60e380d0805722dc19e808715c1009e3f18906804b00e40a9863f20ae02cc0518f1522ee0094013802b017a3c74056804703da014424c88d708a21b1c1f0866906ee2a7454f8aa30a962a82028c02720ae00e405980ad03da00ac012815301ee0da482b80b3014602f402380ad0d8e38d41f0868900c500ae0288039004a054c01581b105f500ae01c80b30c621724332815320ae3c5401280270d5e1aec71a80a31e3a02b40f680550e921c8c0e28c4b18920da4030802b00a60db42f7912f00c7493409b80851389018678a86310a5a0c2431383f680ab01543ae4051807202cc82b80a300a2121c535905701663c5401386af0036250402ac3090331014682b80b31e2a00e431885c90cca1c8c35780270146312c14980290a5a0c2478e826f061a01443468749094603741fb4027804a415c0598f150c620714051803902a6009c2e485f100a616c4243802b0da60bd478e8912804f02cc12b825920ae1b1c07a82c9092e1972012d05701663c5431881c5014600e4012802704ae09640f180530ba6172416686c680a719942d88f1d21ad009e78a8631038a009c22180ad045227a417886650b6230ac7e090d6804f1aec0294025a0ae009435d802700a703d41164027804a00e482b80b30c62121c01481c504ae078c09986650b62442c1cd82cc804b00e482b80b3014618c424380291e3a110c01282590d8e0874028830c804b110c2438029016618c482b803900a6135482b80b3090e00e40518f1d02a6244c3b980bd015a009411686af05ee05346418e43004e35f2029c0ad13d100e6328865720ae02cc6258c490832108c21581c51e2a0174029844311de060c02a80390052121a02ac1c5014609640f086c70046087402189408073415c0598f150832312c21582d718920c4402992570cae19440e28423088623bc0c0803924f608a2029d0570166312c624805d00a600aa01cd0570166312c624805d1e2a0714051842b0846106421486570ca20154015802d20ae02cc0e28c4b0146015401c405d8a5a01c202ac44311de060c4804039989602cc16b8c490622415c01d803880a7415c0598f15083210ac01684230852195c32880bb048a02cc16b8c49062200e68bb80b3038a415c05180e901e6148c0db8107010200e413781ed126900e612c86851b1900b612281530a2a415c05982d70ca2195c2148419084610ac05181c522ee06a4079873303da096434286c70b6223bc1c0940310f20a1447f86cd0db500ae2439223005346d400d9422802720346be400f8ab62552001c00f1c7a36e40148c63024200a46318ce3001e38f46dc801319aa000c016807d18fe00ac8c88e2f087a016c0298039169211fc9d283bd1669014e014802d232238bc0f58c6319c6003c71e801319aa000c6bd826f024e189448583470e9500e612a821d10fd00ae0148d55005a01f463f802b03d6318c0078e3d1b72004c66a8e370b7623141e180ce805b00a46318d55001e38f46dc801319aa000c0168e37040a4644717843d158611fc55a83c3020100b60148c63001e00b40798c7f01ee38f40098cd5000638bc21e8ac308fe4e941de8ab4805b00a46318d551b72080c08040299b7200a46bd802d03ee07e463f92bb1c6d00b60098cd500aa36e40078e3d24d61fac3d487b7005a1a840d08e2f00a62f2407c803880a738bc11280f7007331fc0098cd5197a026c647805b111203140a68034805b004c66a800f1c7a49ac77287f70fd61edc02a8db904f200b401c8cbd0136031c21e8e2f00a6017407c8c7e80bb36e40098cd5001e38f49358ee50fee09e4042821f07f20522029c01319aa003c71e805524d61fac3db8cbd0136031c21e8e2f087202143d48003257631fca0a821f11124a1a01cc7ed10b2004c66a800f1c7a000c07b8e2f0e9610f43ab858e805b36e40098cd5001e38f49358ee50fee09e400185268053000c029805d007200a455a8a111c6e00b463f8c6b035e1ec2016c3bf1d9a389a014c02900a6017465382551c36004c66a8db9001e38f40018c371876085410c82171c0238dc63f80fb0792115c16982d1005a389c1e283b7009a176c0a2884f26d62e9201cc05300ba018410c803880c3000c02d87b080bb003c001805c80a7003c001805300bb0a7c0d0405383d636e40018053142238dc1088c7f18d606bc2ef4053801e36e4009800308fe014c07c8c7f0422053a029c00f1c7a004c66a80031c5e)))) (q (q (ReplayFast.packedGroup 6 0x1c40418f5b1046474a01cc061003a042401d877b0f0a1d2c023807900261f4c1b28049039e019c0ba8073010615243f79017031a1c8438f88cf1e6a078c42f80391eb62fc44c7407380ce01bc01d877b00e3014c17c406780de00ec3bd8969008e007403880498092019a038c06100761dec04387ef076101be01d801306c61824023801d18821f4c037823d281e16742d2802107b201b2037c03b00260d8c30480a300db016c545824f1969019e305916a80c300ec4f3877b147606a4314401d80761dec0238365003a019c036807113ce01840378005018239fa038c0870106208c03785ae80db00ec3bd87850e960d8c009806c80df1bd4161406d80b62a2c12786a7196a03dc70c405581d20152033ca2f00761dec1b183650026038c16187450e7a019c65380fd1d9601b411e80ab0a7e15cc17c8c2480db00ec00983650ef6038c161804700f207340338ca71d9603f439e87450dda1e143a587d306c6167431b806d01521c3406682f90c3e3094200853f030e040c1e68c33227a32d405a82131c3901b665386370fa601b417c90c30476212c137406d8c3e0a7c137406780761dec3c2874b008e0d8c00980e900c6015602a890a80c700ec3bd8363002625a430440558c6e03dc028c26f053e0362023c03b06c60d9400e8013006e494402a82bf008e2fd402889e700c30ccc4ee4051876621945804047802600ec02a805b006e0d9400e8047011a014202acce318c6242c31c85a501462ffc24087d306ca010c78e81af0352507406480af0aba3ef2028c941057e175c3228af8808f00ec0098ce318c6028c48580370fa60d9400e80f303522494103819713b223f416082bf117e4a7a01fd3c900b500ee00989ff01e6076200ec0130526016c00e81d9115636fc4ff824d121600ec8b08d5a803b0a4c2d48365003a338c631848117fe00dc14a909b0146242c78e8641281e169405780f709761fa200ec36500b60a4c859801d03b647042cb803f25920a3c81a8019194e4eac05e81ef18b2001201fc293003a076c2ca91c1007e242c9d581d10486362c14c8d86807f013c03d81d10532093c656401d8526002400580450092329c027823d0b4a0a3c85f824f0749004e31f8013052600741b2836300be00f402380552166458c8d980630efe1af435c8009007e254428882a1141224545038089140100f614a801b213500760098293003a3c5441d8510803b004c14988aa802700f400e815300a2004c78a851120ae00242ea91932366075c92b825d09221b1a009c051007a054c22080b317aa108c07481d91b7e335c71d8e35042e004a028c03d003a31bc030844101662f5410c805080c300f478a905725760762009c34f002500f600e815306c600f402a84870d62018403189e70efe06bc0a389bd1472101c517931f012d018e02a86b102a619442ea836300c6144493380090152075c10b919c80c7023402a877f06c625a448a40619e2a51f202ac15300aa0184214842b0f163ba4316841706c61dd428691ca80c301540328ee90c5a17549e69333082e0d8c0a9878b0eea472c26e855d0372106c3f8837303761aa4082405580be0d9402a806300c201960b08ba480c717549e686e702a60b0c85987ff126501860d484170baa4f34774862d00aa233403180650a1604241b1824117a601847708541261e023453e88e7035e025a032c363122a0dcc1208bd302a606a403087c500ca1c0c12480930f164a141ef406589da1dd4203406384822f4c0a98795035201861b1820b283901562ea93cd082e1a7201ec87d00be0d9400e81530c623c5428880550aba107c212923f0f3e2a5c01e801b1282439a01ec005058217fc680803c80ab14440558f15258216fc765863100be0d9429f805510721b9c16081ad064101561b2877f02ba0a2200ec1530ac2007439f8047001a3c542888ecb0b7e4b0478940478352011a029c3330ac9011e023873f0e86017c1b1836500a6054c2b0865b122a183c1618c2502a606bc02a40538e861dec0a982f9080e020c02994932365014e3bd82f9080e020c023807906ca145402f836302a6194c02987430586048c0e682fd0ca603540bf82670d82085c06b40558832358c05c877080a715bc5e980e90d81011e1b287430ef61cfc02f836302a615842888ecb0012006405591b30586011c0298921025e42a460e82cb1831014e28880090ae60694a30404798463094a30401d82a615840be801d0bda22ac0048510803b054c2b0817d00f214545fa874b003a108c023405181d209aa023c1d91b7e38d411283a6803b14545fa874b02a6196c2b0817d0382008c03c81e310c20d9c220825d008e007434c404782a615840be8079044a076201cc3a12599008e2b088cf00461bb43a74023919e2294815400d9102003200fc36500be170a006cce30cb6014402380b30e861cfc00f91c7084610a405d80b90072014c7d983e1012201fc006802280a7011c0288ce30cb602cc3a1873f238e015400f856100a500e612284a900720d82029c0b9017610a4211824501d203cc15e82ad06c200e402981a3033a018433e881d010a0a8450140618846029c006837080a7061c0298479274a3b649a44055a38e02e405d8ce3085202cc39f87430cb60144023824503622fbc00681ab057a0d8401c8187004644ec27482c700c2) (ReplayFast.packedGroup 6 0x3cc0d480b1035e025c0c58a39143a28bc322846309a624c200bc1b5174a28d45d68017150500560068147036a0f4a006c1b5007206a4014801b005a007c82b8013035200a400d802d02a600342b0801f0c8647a405581711f9a1b74615800524ae00c49a4865b00461c8c0f38015035e03cc07480bb1df609bc627885b03e2020c0c5895c805b004c0d4802900361c8c0f381af18c6405c89d802d06ce19d4157874c805b0d9401b82be8037004c0d480290036338c63180a301ee00b48bc803d06ca00dc4a0900912ee0a2478e86dd085a46941e9403d803600fa016c01b18c603dc67181a9005227b40518013035e0d9401b900912ee0afc0218f1d085a469492e811d0f15006e4408013035200a411b803d0036495c016401b86ca00dc4a0801b051100f644081a9005220e401e8365006e0b0201ec881107218c40a98013269206a401482451892415c215805d02da0b1c02588bf10261a0426e910100c21d2a014c0130672004c01e801500522bdc2ff81af088e0d9c01b887d201225dc4ec80630006191457f4065859e0b2c6b540638106121c0a98631279a204c1c68fab251e13d417f810901ce08c48a38a3e805300a4009403d8026018c014c029035e0d9401b900912ee00f484d829518c604c425d90671f8500a605989ed1892312c82b802900ba054a031c5fd035e16ba030d3331f561a4c34c405f82360d0202dcecd06be2f748048195098a001202aca2f21262eaa029c05706cd01364e786a91cda39542578d1a809311b473086a51ccd011e0e081cf050a293c3ac403b86ca018a00ec0130382001c00482ed00160c6c0c281e7039a24040b785310285002600380790382004c005800906c647a40c2872303ce25dc18b878505da516411c801d1202050c2f5866d21da1a4a00ec00700f20734009800b00120d8c0b791e88013001c00480788017001c009800b00f207340e782b10e460acc024805f055645d2005c0070556007400540398672004a00ec1a9003a00e401d80070556004c929805f194e0c5415982b103821c5c76682090e26192c02d403b807200741b1800705660aac00981c100762f5c2838ecd0186185c04a81428077001c1558013003a494c51c8ba9010e08d201cc01d00be001c15880471d9a176c02683990026447c24481c1069100763c5801d0ed2017c00382b3056207040098bd90d22176c1fe80470412141424d8054803b1e2c009805f194e0c541b1800705660ac40e0877509ba08e43ac85db07f9002e8ba80128013514400940078076002c00280070026014c004803913fd002602990b3259646cc911801d0012434437e81530322056c034815480a742cc9f38389115a43440ca805f22e900ee0058005000e121c2ff85770c8a016c00ed0b32596464c774870108f9002e00589ff0016016c01d8365009e3b744568053090e01ec152801d049e33c2029c0130016329c01d831506c60d9400390b31dba0e2426283fd0a52157426d84dd0a0a1e2c3ba82590cda097c11780f90032113c365403b801600e61b2804f06c600e2005c0072166004c0a986f725961ffc2ae84c50dce159c0ec836302aa0c5a003d0b300761bdc965800719ce1d0c0ec4007807646cc005800902a615843298013000e0c7c02f92b2800f01e4868803b236600240038367116a22aa003c01300f200ec8d9800b000e175437b851502a642cc0e0836300be0c5c00981810a6614dc86894590e9616ac0d781770f82052c28792db045e09640958a3b143a19bc5028c811c720efc714403b80f2004c653805300760c4c187806280ab1b2c00c405386ca20848684047800a3afc0ca403b80261c8c859803b06363b7474d855f000a4dc40ca403b86c627fa00ec23f00f5006600183871971004e00e803b06c6004c00c8609008e1dfc029808d12d1014e01d80470efe004c1b180190c12279c0298406808f00ec009801906c6182400e8047011a2e9402a8b1f066206a453f40478026007402380551471011e00e806480330074023803b06c6004c00c80e9121603dc2ca8637178601841374019803200ec1b183650026018e027803980b601b41658cad049e368200cc01d00760d8c009801904a2028c031808d00da00e43bf896880c700ec01c877f13ce006412880a3071600ec1b1801300d900e601d801d0f1600ec1b280130032094405182910b2e011c00481d70dae1f4c1b1875f00710156322805a8073013c02d805500d9006602386671d92007401d836306ca004c00c90b502f200e4074826f01ee018610c80d90d86019201cc03900c2279c01d83650026013c1b1805b00da0cc402a82572472101c3bf89ba80c300ec1b28013009e00741b1808d00b601b45d2877f05f248e412b8055859e28941278ca0807300ec0098019008e199ca0782872736007434a878b03fa00e42ae805b0c8e1914412808d142900e600e8013000a00e402d8645175100e604689e713de28e200ec04700760d8c009877b0f0a01e43a5801d1d92199ca3581cf039a00e402a8049096a006448d4049a02e1d4c00289c1032900e6031803b008e01e400e86670026329c07483630c12073c3bd87d304ce078c4679017010606a4203401d80761dec0238061003a2c74043808310460ec200ec03b008e00740098039194e02c4037806102121dec0c48f3510be)) (q (ReplayFast.packedGroup 6 0x191400186630dce156424781b1130e04e400e8461003e14246058037070a06ec0358ef309e64cfc30a40378cc636a41a3857129a23eac77c81770c62035200ec48f1b690046002800b1b52021401388f916b629b40b9801120821a1c413882b09da1c248978b4b003a2d04015d32f0c96116c05a835c803b24240cf84910d8636d4308845f003d004600288730016021447c8a6d16b60d1c394813f00562d047f28b4b0022118c3c9801d01f238d2008c00500160214394834716b623e45368873027e00ac5a080270daa004457182e1130d00ae0028549010a11a42a28c9310be218c05f8829110a0d0c89683e907d619a40878b4a80230014005808511f229b45ad8da9004e1b542b08ae302821854411850726b200ac2ee801f05b208e4497825909fa08ac8a384c11c22059c6d2400b800a27d400889bd001600dc51d800513ea3f2401cc1b1128500de00289f5137a002c013803325fe28e41e88872801b0014042800d137a002c13a887325fe00e2008c085002200dc51d4017810a005c51740378356021451781a3002d004600281ab010a28bc0118975143a00ec3bb887308c6068c4a18125219613c44348011103200da01dc005261900360d58005010a28bc0068a3b065a1c1c13a827110e600540d184851286049450e945305ca04f426f84ef14722f9c182801f04f6117c6d3902d0a85003600281810e5209d4006887280170014042800b14760d1c01d917726863cfc4398669065609d46e3403b810a002c51d83470e5228bc01d833d05be04fc19591af06ae3cc4264881102e220047fd831a80770014042800b14760d1c517832b277a00ec4a1882b09ba13c43848db104e2005449b808b05e2059447e811c8077001419583470e52079c04288cb0eee1b544398a1308d2151442e886910c63b1c40c88851d0209dc0b880150e5a0c748f482750c8e08dc023835b0d5a240416e8fdc80170214517837d010a28bc01d801505c609c4005403b800a021451790f310ba39fc30a84bd067a3fa451c85470e22226c047803b0afe09d443987350dba045a01dc08506b228ba01cc059147500de19e886f230d00c63bb871d1fe216a4335402d83560f9a006c6870019008e0728022805321a440c899a804722cc3b18691115d0086889833504c1007e002887a803b0014183401b834e1e3200cc5530f39005e042867b12860b9440b4015800a24fa009c3af07f2206a006c34b09661dd2005c32f099e0d6a004c3a9021900060478000800f415c8e38c630e8620e2002c005036a00e2002c015036a004c0068005001625dc18b90090012001c0e081af0352005c31f85d5232618c424887c3085e3b3404b9257003a1c3c38c801909fe4e7a00cc1b500aa036a00bc015036a004c0068005001625dc8048007086a3b3401d9256802b00340da80050016054c01d801502a606d400680050016004c1b3904d00b500560a98005036a0034003806d05da013c009800b038200540a1821900c900560da8013001a00140058317046e001c0e781530382085c07c890101da024c137801903ce1cac1c091050d1e1b2a002c00d036a004c19c80170c1e165c00283d921720a3418b4005801a005c8598015000a006c00f81b500260ce407b8045035e14ac4f18c58802f0054002800d0036007c0da8013067203dc07981c1002e050c7668bc300420f643f4852b0a5e2412010c1b500260c5c9128582802f005400281b500260ce4006819b05560f6418b4015801a006c00f81b500260ce407b8021002a18ac15585db20120c5c4bb842d07b1005601080150dba12ac006801b003e06d4009833901d203dc0798045038206bc8ba814300f23b345e183e10b26143c01180170f1601442b8811d0ed2497424988910af5005e011800d003607040da8013067203cc010814300f2005a011c00d003607040da8013067203cc010814300f212ac0d4917900bd008600a84ab036a004c0d481af004217fc3708023089245e411a8ad8804706d45d280831469008600d800d248606d4009833901e612ac868822f035e04c485980150dba007c07480f70d2a014412c81ee802b003400d801f0042423400a4021801a006c00f8015036a004c19c80f30382176415c81431785007e0da8013067203cc0e08bd50b82050c8b14015836a004c19c80f301ee006c00a837507c212ac00f81a9001a01140d793ab07b20f4c3f4852b121e36a418d8d1f0042005c024846d0d4e013200bc1a9002d008625581b500260ce407480f701e606bc92190d11d7609640288ba5134a3d842ff401f803606d4009833901e600340e080790e464344263822f0c1e42348b181e30b2e4eac01083d8802b12ac00d81b500260ce4079800d0f7e005403c84490e461ba486884c7216642348b18dcd1cae1a9472c4015836a004c19c87bf035e12ac707800d003e12c442388a100462e948bc801502a60f6418b85672755008e0da8f911751006e0da8013067203a407b800d0382173c1f98bc90432014c133826f0c6e0f6435a866d0bd6146475082850d2640244bb87d717ea04d436e8839000a10b41ba87bf00362e9200fc54d0a9e28c200dc1b5002600342e7833901d22f2410c826704de14641f986370bd6014c35a83d90cda3a843498135000a2fd40e082850fae20e462086dd0c6a0c6c0b8805701ee) (q (ReplayFast.packedGroup 6 0x2d9c38e87790362261c1d589810c2a3fc4571400b800a003400388b9000a00344fa80010f76000c1918007035629b48ec83ab1d8e003a001c005001a001c00481ab14da27d400087bb004e002c4138555000602fc008898721be239c7638113001f4d3c30a4003800a009c00380090006002ea03800f0ef217440704003800a001c0048015001600340d88987035629b400088270006004c002800705ae21cc00689f50aaa15ac00087bb02ea118400f88d10c2a127482a81130f8e239c21d88dc802b1a4424181b308a614e40854003800a00043dd88270e2a00344fa8175201e000a009c62f1d2d00360428007001a001404280111286000479787ba802306c4003400d835626f2004c005001200043dd80851476001c0d58628801300140048873000e00043dd89f516d205d42b4871b0362261c006800b035629b419a90851ed61f543ed84cd116251fc33493a70366000c1f48018801b00140df85028017001419f8a1c801300140048007207a007c16b80030f06126475188c710d618541758b9700b22d2a004c009000a24ec0028827000e021451d800b001226f4006805910e5003600280010f76021451d8007001a000c0d8848f07b638d45e786a10041003600280010f76021400388a90071002e002801a801306ac003c00d010a001c4de81a30015001e0028009104e00043dd800d0016001c00287d1064e05ec38a854705be0b8c55d911b067a18543ea812910163d4c181873504f61b74802400d800a002c00087bb0012209c38a80070a8e27d447c8a6d086e003488d8f551fe63dec3ea8ec715c61b7430a8f351ea62174812818f0e6e4fd42ae840500050036002800111f218ba005c005000e002441380010f76002c47c8a6d130e18bc98f400b800a0024413800700021eec04290f712850026002800700021eec00489f5001619ec00689bd002a21cc0088023143a118c014828080230014008800913ea002c0094015800a0044004800d137a27d400590750027005c51d4011800a002400689bd0016250c4fa800704ea21cc83a894d1475003600280350017001400489f50002001c3dd800b0c2a068c55d89bc801700144fa80010f763fa445b8677000a3fa445b89f500021eec018887307aa0c941aa881103463b1c4f84009800a000400387bb010a15240438a6d22ca2da4005800d1cfe002430a803110e50036002808500021eec00380871ff229b2005c005010a0004003808714da261c317904a8013001401385451cfe2fc4001861526b2007a003c00510d9000e002872480030014001800d000e0004536400783560042000c0050022001c0008003001a002c43989f502e6004c5b4833721e607d446c882f0cd21a8434f869b0eb600545a0800908ea4e2c9768e48802b14742898342802700444a78000802300140008003001a002c43989f511f22d6c536813f00222da49ef84ed0026115c8184013800a4f7c27686910a9215f4649885f017e20a4460845513322d02008c1f50d420f72003c005000600344fa834514da0d1c5b48001000e2d040fa8669274d001e0028003001a27d41a28a6d02e60d1c5b4800b10e6154c87981f511b220bc350851d068500060028003001a002c43989f5169600b45368001068e1f245b44001800a000c00689f5005a29b40b98b4b001621cc0008b410aa611741f5883706850006002800b10e6000c1398015001a00445b489f5004e00040178041017603541ff4001800a002c439800304e6005400689f500222da40168a6d02e62d2c0138b5b0a92118c2be885f1e6a424408480010daa158457181190222261c0c7898d098202c40034001800a1e4c00081b680230014001800d005a29b45a5800b10e61f244fa400b800a000c00689f5001623e4536801122ee2da44468005002245dc001800d001623e4536801316b500460028003001a002c47c8a6d16b600448208013800a2da44fa802707ba36ac0fa845709ee13f43348615003e00dc1c18b4080230014001800d13ea002c47c8a6d02e62d6c01388270f1e36a4343882b09da1c2409f912f169600ac5a08491033e09fc484867f16a6154403a84f7087a436a005c0050006003416b8b410022002c391855b207a1d44012801f014a336c0098b5280170014001800d035629b44fa800b104d00460028003001a27d43c188270a06002e97f801c800700140058085000600cc01d8011005a12645368dd90f06222a008c005000621cc01d80330022002c0428b69007a2d049d3848f169619bc718403d800a002c2a98085005a29b40018873007600cc0088b69016a191c47581b10b0e261c01e8b4b07d6406441a8342807b037423d8453003e0e74280403b800a002c04288f914da2d6c019800307ba2da2019c0050016021401988f9036e00140018033001602140088b5b006e2d049d38b4b08be007c47c8a6d16d2009c9ac916f16a500de002845708b6119401d4033800a00440058085006600dc5a0803d10e640f43c1801f08b221ac5a5403d800a115c22e846700772d2c898801e806f001400880030016021416b8873005a29b4002808516d24e9c3e48b4a8067001400580850006209c0d5861c803b001404285e680230014001800b010a19a45b4802d03ea29b2001c005001602140138011035600cc97f894f14da209c4398b4b02e6) (ReplayFast.packedGroup 0 0x14006800900060c8c00381ab14da27d400087bb0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34163 : (runProg 6 (evenMask 217) (s34163,get4 s34163 0) p34163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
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
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h60 h64 h72 h78 h80 h87 h88 h91 h94 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34163 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1000,(R Z5160 u78 78),Z1000,Z1000⟩,⟨Z1955,(R Z6400 u64 64),Z1955,Z1955⟩,⟨(R Z2649 u60 60),(R (R Z7737 u30 30) u94 94),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z176,Z3823,Z176,Z176⟩,⟨Z1279,Z5306,Z1279,Z1279⟩,⟨Z2083,(R (R Z6853 u30 30) u94 94),Z2083,Z2083⟩,Z2819⟩,⟨⟨(R u65 Z440 65),Z4573,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1480,(R (R Z5651 u60 60) u124 124),Z1480,Z1480⟩,⟨(R u43 Z2251 43),Z7246,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z2997⟩,⟨⟨(R u109 Z660 109),Z5015,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1756,Z5818,Z1756,Z1756⟩,⟨(R u80 Z2477 80),(R Z7556 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1029,(R Z5177 u78 78),Z1029,Z1029⟩,⟨Z1984,(R (R Z6569 u30 30) u94 94),Z1984,Z1984⟩,⟨(R Z2679 u124 124),(R (R (R Z7775 u30 30) u64 64) u94 94),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z225 65),Z3876,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1321,Z5375,Z1321,Z1321⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6950 u30 30) u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2850⟩,⟨⟨Z489,Z4692,Z489,Z489⟩,⟨Z1518,Z5746,Z1518,Z1518⟩,⟨(R u45 Z2311 45),(R Z7399 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z776,Z5046,Z776,Z776⟩,⟨Z1807,(R (R Z5861 u60 60) u124 124),Z1807,Z1807⟩,⟨(R u113 Z2513 113),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3696,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1098 22),Z5198,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2015,(R (R Z6592 u30 30) u94 94),Z2015,Z2015⟩,⟨Z2746,(R (R (R Z7793 u30 30) u64 64) u94 94),Z2746,Z2746⟩⟩,⟨⟨Z315,(R Z4165 u78 78),Z315,Z315⟩,⟨(R Z1355 u94 94),Z5398,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2204,(R (R Z7007 u30 30) u94 94),Z2204,Z2204⟩,(R Z2888 u88 88)⟩,⟨⟨(R u107 Z542 107),(R Z4916 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u87 Z1607 87),(R (R Z5765 u60 60) u124 124),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2329,Z7442,Z2329,Z2329⟩,Z3189⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5077 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1854,(R Z6028 u64 64),Z1854,Z1854⟩,⟨(R u49 Z2529 49),(R Z7662 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1191 87),Z5267,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2055,(R Z6792 u64 64),Z2055,Z2055⟩,⟨(R Z2783 u86 86),Z7835,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u87 Z343 87),Z4270,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u27 Z1416 27),Z5612,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u107 Z2232 107),Z7198,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2965⟩,⟨⟨(R u80 Z602 80),Z4980,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1658,(R (R Z5783 u60 60) u124 124),Z1658,Z1658⟩,⟨(R u109 Z2363 109),(R (R Z7492 u30 30) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3237⟩,⟨⟨(R u87 Z968 87),(R Z5141 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1886,(R (R Z6200 u30 30) u94 94),Z1886,Z1886⟩,⟨(R u49 Z2576 49),(R (R Z7681 u64 64) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1004,(R Z5164 u78 78),Z1004,Z1004⟩,⟨Z1964,(R Z6456 u88 88),Z1964,Z1964⟩,⟨(R Z2654 u60 60),(R Z7747 u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u72 Z180 72),Z3831,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1301 u91 91),Z5344,(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2087,(R Z6883 u64 64),Z2087,Z2087⟩,(R u87 Z2823 87)⟩,⟨⟨Z459,(R (R Z4580 u60 60) u124 124),Z459,Z459⟩,⟨Z1503,Z5712,Z1503,Z1503⟩,⟨(R u107 Z2273 107),(R Z7256 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5019,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1771,(R (R Z5829 u60 60) u124 124),Z1771,Z1771⟩,⟨Z2482,Z7586,Z2482,Z2482⟩,Z3310⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1036 u88 88),(R Z5181 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1988,(R (R Z6574 u30 30) u94 94),Z1988,Z1988⟩,⟨(R u49 Z2694 49),(R (R Z7779 u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1330 u30 30),(R (R Z5379 u60 60) u124 124),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6981 u64 64) u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2859⟩,⟨⟨Z501,(R (R Z4722 u60 60) u124 124),Z501,Z501⟩,⟨Z1576,(R (R Z5751 u60 60) u124 124),Z1576,Z1576⟩,⟨(R u109 Z2315 109),Z7407,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5055 u60 60) u124 124),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u107 Z1827 107),(R (R Z5866 u60 60) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2517 113),(R Z7647 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1105 22),(R (R Z5205 u60 60) u124 124),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2021,(R (R (R Z6598 u30 30) u64 64) u94 94),Z2021,Z2021⟩,⟨(R u22 Z2752 22),Z7804,(R u22 Z2752 22),(R u22 Z2752 22)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),(R (R (R Z4177 u60 60) u78 78) u124 124),(R (R Z324 u8 8) u23 23),(R (R Z324 u8 8) u23 23)⟩,⟨(R Z1359 u94 94),(R (R Z5405 u60 60) u124 124),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2213 43),(R (R Z7098 u30 30) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2892 u88 88)⟩,⟨⟨(R u107 Z556 107),Z4924,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1614,Z5770,Z1614,Z1614⟩,⟨(R u45 Z2333 45),Z7451,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3201⟩,⟨⟨Z883,(R Z5083 u78 78),Z883,Z883⟩,⟨Z1866,Z6044,Z1866,Z1866⟩,⟨(R u113 Z2549 113),(R Z7668 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3452⟩⟩,⟨⟨⟨Z139,Z3764,Z139,Z139⟩,⟨(R (R u87 Z1196 87) u88 88),Z5271,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2063,(R Z6805 u64 64),Z2063,Z2063⟩,⟨Z2787,(R Z7841 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4452,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1425,(R (R Z5622 u60 60) u124 124),Z1425,Z1425⟩,⟨(R u107 Z2236 107),(R (R Z7218 u30 30) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z2972 u60 60)⟩,⟨⟨(R u80 Z608 80),Z4986,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1678,(R (R Z5787 u60 60) u124 124),Z1678,Z1678⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7511 u64 64) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3242⟩,⟨⟨(R Z986 u91 91),(R Z5146 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1890,Z6312,Z1890,Z1890⟩,⟨(R u49 Z2591 49),(R (R Z7687 u64 64) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1008,(R Z5168 u78 78),Z1008,Z1008⟩,⟨Z1972,(R Z6472 u88 88),Z1972,Z1972⟩,⟨Z2666,Z7759,Z2666,Z2666⟩⟩,⟨⟨(R u72 Z185 72),Z3849,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1306 u91 91),Z5363,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u72 Z2091 72),(R (R Z6908 u30 30) u94 94),(R u72 Z2091 72),(R u72 Z2091 72)⟩,(R u87 Z2833 87)⟩,⟨⟨Z471,(R (R Z4612 u60 60) u124 124),Z471,Z471⟩,⟨Z1507,Z5716,Z1507,Z1507⟩,⟨(R u45 Z2299 45),(R (R Z7262 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5031,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1777,(R (R Z5836 u60 60) u124 124),Z1777,Z1777⟩,⟨(R u49 Z2505 49),(R (R Z7598 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3672,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1041 u88 88),(R Z5185 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1992,(R (R Z6580 u30 30) u94 94),Z1992,Z1992⟩,⟨(R u113 Z2714 113),(R (R Z7784 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z247,Z3886,Z247,Z247⟩,⟨Z1341,Z5384,Z1341,Z1341⟩,⟨Z2176,(R (R Z6992 u30 30) u94 94),Z2176,Z2176⟩,Z2868⟩,⟨⟨(R Z508 u78 78),Z4732,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u27 Z1584 27),Z5755,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u109 Z2320 109),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3158⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R Z5064 u78 78),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1840,(R (R Z5872 u60 60) u124 124),Z1840,Z1840⟩,⟨(R u113 Z2521 113),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1114 22),Z5242,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2046,(R Z6688 u64 64),Z2046,Z2046⟩,⟨Z2763,Z7812,Z2763,Z2763⟩⟩,⟨⟨(R u72 Z330 72),(R Z4184 u78 78),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u27 Z1366 27),(R (R Z5412 u60 60) u124 124),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u43 Z2222 43),(R (R Z7139 u30 30) u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z586 u16 16),Z4933,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1630,Z5774,Z1630,Z1630⟩,⟨(R u45 Z2337 45),(R (R Z7455 u30 30) u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3208 u94 94)⟩,⟨⟨Z929,(R Z5087 u78 78),Z929,Z929⟩,⟨Z1875,(R (R Z6066 u30 30) u94 94),Z1875,Z1875⟩,⟨(R u113 Z2553 113),(R Z7673 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3458⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3774,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u22 Z1212 22),(R (R Z5282 u60 60) u124 124),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R Z2074 u8 8),(R (R Z6828 u64 64) u88 88),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨(R Z2809 u23 23),(R Z7852 u64 64),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z4460 u60 60) u124 124),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1453,(R (R Z5635 u60 60) u124 124),Z1453,Z1453⟩,⟨(R u107 Z2240 107),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2989⟩,⟨⟨Z618,Z5003,Z618,Z618⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5797,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7527,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3261⟩,⟨⟨Z992,(R Z5151 u78 78),Z992,Z992⟩,⟨(R u109 Z1925 109),Z6328,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2605 113),(R (R Z7697 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1019,(R Z5173 u78 78),Z1019,Z1019⟩,⟨Z1979,(R (R Z6500 u30 30) u94 94),Z1979,Z1979⟩,⟨(R Z2675 u124 124),(R (R Z7770 u30 30) u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z194,Z3868,Z194,Z194⟩,⟨Z1311,Z5369,Z1311,Z1311⟩,⟨(R u72 Z2095 72),(R (R Z6937 u30 30) u94 94),(R u72 Z2095 72),(R u72 Z2095 72)⟩,Z2843⟩,⟨⟨Z478,Z4672,Z478,Z478⟩,⟨(R Z1514 u94 94),(R (R Z5735 u60 60) u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2307 45),Z7279,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z749 u16 16),Z5042,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1781,(R (R Z5854 u60 60) u124 124),Z1781,Z1781⟩,⟨(R u113 Z2509 113),(R (R Z7602 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1083 87),(R (R (R Z5190 u60 60) u78 78) u124 124),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1996,(R (R Z6586 u30 30) u94 94),Z1996,Z1996⟩,⟨(R u113 Z2725 113),(R (R Z7788 u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u72 Z277 72),(R Z4124 u78 78),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1348,Z5389,Z1348,Z1348⟩,⟨Z2200,(R (R Z7003 u30 30) u94 94),Z2200,Z2200⟩,Z2877⟩,⟨⟨(R u43 Z519 43),(R Z4911 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u87 Z1600 87),Z5759,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2325 109),(R Z7431 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5068 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1849,(R (R Z5994 u30 30) u94 94),Z1849,Z1849⟩,⟨(R u49 Z2525 49),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3741,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1187 87),Z5258,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2050,(R Z6781 u88 88),Z2050,Z2050⟩,⟨Z2774,Z7828,Z2774,Z2774⟩⟩,⟨⟨(R u87 (R u72 Z334 72) 87),(R (R Z4241 u60 60) u124 124),(R u87 (R u72 Z334 72) 87),(R u87 (R u72 Z334 72) 87)⟩,⟨(R u27 Z1385 27),Z5603,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u107 Z2227 107),Z7191,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z591 u16 16),Z4941,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5779,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2357 109),(R (R Z7459 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z933,(R (R (R Z5124 u60 60) u78 78) u124 124),Z933,Z933⟩,⟨Z1880,(R (R Z6134 u30 30) u94 94),Z1880,Z1880⟩,⟨(R u113 Z2557 113),(R (R Z7677 u64 64) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3465⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3799,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1226 u8 8) u23 23),(R (R Z5300 u60 60) u124 124),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u72 Z2079 72),(R (R Z6849 u30 30) u94 94),(R u72 Z2079 72),(R u72 Z2079 72)⟩,Z2815⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z4543 u60 60) u124 124),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R (R Z1463 u91 91) u124 124),Z5645,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u43 Z2244 43),(R (R Z7237 u64 64) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u45 Z633 45),(R (R Z5009 u60 60) u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1743,(R (R Z5808 u60 60) u124 124),Z1743,Z1743⟩,⟨(R Z2457 u16 16),(R (R Z7534 u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3293⟩,⟨⟨Z996,(R Z5156 u78 78),Z996,Z996⟩,⟨Z1943,(R Z6356 u88 88),Z1943,Z1943⟩,⟨Z2626,Z7728,Z2626,Z2626⟩,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3574,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1001,(R Z5161 u78 78),Z1001,Z1001⟩,⟨Z1956,(R Z6404 u88 88),Z1956,Z1956⟩,⟨(R Z2650 u60 60),(R (R Z7739 u30 30) u94 94),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z177,Z3825,Z177,Z177⟩,⟨Z1286,(R (R Z5307 u60 60) u124 124),Z1286,Z1286⟩,⟨(R u72 Z2084 72),(R (R (R Z6855 u30 30) u64 64) u94 94),(R u72 Z2084 72),(R u72 Z2084 72)⟩,(R u87 Z2820 87)⟩,⟨⟨(R u65 Z443 65),Z4575,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1489 u30 30),Z5652,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2269 107),(R (R Z7248 u30 30) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u109 Z663 109),Z5016,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1768,Z5819,Z1768,Z1768⟩,⟨(R u80 Z2479 80),(R (R (R Z7569 u30 30) u88 88) u94 94),(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1030,(R Z5178 u78 78),Z1030,Z1030⟩,⟨Z1985,(R (R Z6570 u30 30) u94 94),Z1985,Z1985⟩,⟨(R Z2680 u124 124),(R (R Z7776 u30 30) u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3878,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1322,Z5376,Z1322,Z1322⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6962 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2852⟩,⟨⟨Z495,(R (R Z4698 u60 60) u124 124),Z495,Z495⟩,⟨Z1572,(R (R Z5747 u60 60) u124 124),Z1572,Z1572⟩,⟨(R u45 Z2312 45),Z7401,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R (R Z5048 u60 60) u124 124),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u107 Z1815 107),Z5862,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2514 113),(R Z7641 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1099 22),Z5199,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2017,(R (R Z6594 u30 30) u94 94),Z2017,Z2017⟩,⟨Z2748,(R (R (R Z7795 u30 30) u64 64) u94 94),Z2748,Z2748⟩⟩,⟨⟨Z318,(R Z4167 u78 78),Z318,Z318⟩,⟨(R Z1356 u94 94),Z5399,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2205,(R (R (R Z7008 u30 30) u64 64) u94 94),Z2205,Z2205⟩,(R Z2889 u88 88)⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4918 u60 60) u78 78) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1608,Z5766,Z1608,Z1608⟩,⟨(R u45 Z2330 45),(R (R Z7444 u30 30) u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3195⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5079 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1856,Z6032,Z1856,Z1856⟩,⟨(R u49 Z2530 49),(R Z7663 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1192 87),Z5268,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2057,(R Z6794 u88 88),Z2057,Z2057⟩,⟨(R Z2784 u86 86),(R Z7836 u64 64),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u87 Z345 87),Z4272,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u27 Z1418 27),(R (R Z5614 u60 60) u124 124),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u107 Z2233 107),Z7200,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z2968 u60 60)⟩,⟨⟨(R u80 Z603 80),Z4981,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u80 Z1661 80),Z5784,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R Z2381 u78 78),(R Z7502 u88 88),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3238⟩,⟨⟨(R u87 Z969 87),(R Z5142 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1887,Z6296,Z1887,Z1887⟩,⟨(R u49 Z2579 49),(R Z7682 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1005,(R Z5165 u78 78),Z1005,Z1005⟩,⟨Z1966,(R (R (R Z6458 u30 30) u88 88) u94 94),Z1966,Z1966⟩,⟨Z2660,(R Z7753 u64 64),Z2660,Z2660⟩⟩,⟨⟨Z181,Z3842,Z181,Z181⟩,⟨(R Z1302 u91 91),Z5346,(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u72 Z2088 72),Z6902,(R u72 Z2088 72),(R u72 Z2088 72)⟩,(R u87 Z2828 87)⟩,⟨⟨Z460,Z4588,Z460,Z460⟩,⟨Z1504,Z5713,Z1504,Z1504⟩,⟨(R u107 Z2275 107),(R (R Z7257 u30 30) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z693 u16 16),Z5020,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1772,Z5830,Z1772,Z1772⟩,⟨(R u49 Z2490 49),(R (R Z7588 u30 30) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3653,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1037 u88 88),(R Z5182 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1989,(R (R Z6576 u30 30) u94 94),Z1989,Z1989⟩,⟨(R u113 Z2708 113),(R (R (R Z7781 u30 30) u64 64) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3882,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1335,Z5381,Z1335,Z1335⟩,⟨Z2155,Z6982,Z2155,Z2155⟩,(R Z2864 u64 64)⟩,⟨⟨Z505,(R (R Z4724 u60 60) u124 124),Z505,Z505⟩,⟨(R u27 Z1578 27),Z5752,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2316 109),(R Z7410 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5057 u78 78),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u107 Z1828 107),(R (R Z5867 u60 60) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2518 113),(R Z7648 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1107 22),Z5236,(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2032,(R (R (R Z6600 u30 30) u64 64) u94 94),Z2032,Z2032⟩,⟨(R u22 Z2754 22),Z7808,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),(R (R (R Z4178 u60 60) u78 78) u124 124),(R (R Z325 u8 8) u23 23),(R (R Z325 u8 8) u23 23)⟩,⟨(R u27 Z1361 27),(R (R Z5409 u60 60) u124 124),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u43 Z2214 43),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2893⟩,⟨⟨(R Z559 u91 91),Z4927,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u87 Z1618 87),(R (R Z5771 u60 60) u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2334 45),(R Z7452 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3205⟩,⟨⟨Z907,(R Z5084 u78 78),Z907,Z907⟩,⟨Z1867,Z6052,Z1867,Z1867⟩,⟨(R u113 Z2550 113),(R Z7669 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3454⟩⟩,⟨⟨⟨Z141,Z3765,Z141,Z141⟩,⟨(R (R u87 Z1197 87) u88 88),Z5272,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2066,(R Z6819 u88 88),Z2066,Z2066⟩,⟨Z2790,Z7843,Z2790,Z2790⟩⟩,⟨⟨(R u72 Z383 72),(R (R Z4457 u60 60) u124 124),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1430,(R (R Z5629 u60 60) u124 124),Z1430,Z1430⟩,⟨(R u107 Z2237 107),Z7225,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2978⟩,⟨⟨(R u80 Z609 80),(R (R Z4988 u60 60) u124 124),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5789,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7513 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3246⟩,⟨⟨Z989,(R Z5147 u78 78),Z989,Z989⟩,⟨(R u45 Z1892 45),(R (R Z6314 u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2602 113),(R (R Z7688 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1009,(R (R (R Z5169 u60 60) u78 78) u124 124),Z1009,Z1009⟩,⟨Z1973,(R Z6476 u88 88),Z1973,Z1973⟩,⟨Z2667,Z7764,Z2667,Z2667⟩⟩,⟨⟨(R u72 Z186 72),Z3854,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1307,Z5365,Z1307,Z1307⟩,⟨Z2092,Z6910,Z2092,Z2092⟩,Z2834⟩,⟨⟨Z472,Z4624,Z472,Z472⟩,⟨Z1509,(R (R Z5722 u60 60) u124 124),Z1509,Z1509⟩,⟨(R u45 Z2300 45),(R (R Z7263 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 Z3111 45)⟩,⟨⟨Z724,(R (R Z5033 u60 60) u124 124),Z724,Z724⟩,⟨Z1778,(R (R Z5840 u60 60) u124 124),Z1778,Z1778⟩,⟨(R u113 Z2506 113),(R (R Z7599 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3675,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,(R Z5186 u78 78),Z1042,Z1042⟩,⟨Z1993,(R (R Z6582 u30 30) u94 94),Z1993,Z1993⟩,⟨(R u113 Z2718 113),(R (R Z7785 u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u22 Z266 22),(R (R Z3962 u60 60) u124 124),(R u22 Z266 22),(R u22 Z266 22)⟩,⟨Z1342,Z5385,Z1342,Z1342⟩,⟨Z2177,Z6999,Z2177,Z2177⟩,Z2869⟩,⟨⟨(R Z510 u78 78),(R Z4905 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1585 27),Z5756,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 Z2321 109),(R Z7427 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u80 Z822 80),(R Z5065 u78 78),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1841,Z5972,Z1841,Z1841⟩,⟨Z2522,(R (R (R Z7653 u30 30) u88 88) u94 94),Z2522,Z2522⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u22 Z1120 22) u30 30),(R (R Z5244 u60 60) u124 124),(R (R u22 Z1120 22) u30 30),(R (R u22 Z1120 22) u30 30)⟩,⟨Z2047,Z6696,Z2047,Z2047⟩,⟨Z2768,(R Z7822 u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u72 Z331 72),(R Z4188 u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u27 Z1367 27),Z5414,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u43 Z2224 43),(R (R Z7140 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z587 u16 16),(R (R Z4934 u60 60) u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5776 u60 60) u124 124),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 Z2338 45),(R (R Z7456 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z930 u86 86),(R Z5117 u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1876,(R (R Z6068 u30 30) u94 94),Z1876,Z1876⟩,⟨(R u113 Z2554 113),(R Z7674 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3460⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3793,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u22 Z1214 22),Z5286,(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2076,(R (R Z6839 u30 30) u94 94),Z2076,Z2076⟩,(R Z2810 u23 23)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4514,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1456,(R (R Z5640 u60 60) u124 124),Z1456,Z1456⟩,⟨(R u107 Z2241 107),(R Z7233 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2990⟩,⟨⟨(R u45 Z622 45),Z5004,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5798,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7530 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3262⟩,⟨⟨Z993,(R Z5152 u78 78),Z993,Z993⟩,⟨(R u109 Z1930 109),Z6332,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2614 113),(R (R Z7701 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3620,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5174 u78 78),Z1023,Z1023⟩,⟨Z1981,(R (R Z6534 u30 30) u94 94),Z1981,Z1981⟩,⟨(R Z2676 u124 124),(R (R Z7772 u30 30) u94 94),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u1 Z195 1),Z3873,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1315,(R (R Z5370 u60 60) u124 124),Z1315,Z1315⟩,⟨Z2096,Z6939,Z2096,Z2096⟩,Z2844⟩,⟨⟨Z480,(R (R Z4682 u60 60) u124 124),Z480,Z480⟩,⟨(R Z1515 u94 94),(R (R Z5740 u60 60) u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2308 45),Z7283,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u80 Z752 80),Z5043,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1782,(R (R Z5857 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u113 Z2510 113),(R (R Z7603 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1084 87),(R (R (R Z5191 u60 60) u78 78) u124 124),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2000,(R (R Z6587 u30 30) u94 94),Z2000,Z2000⟩,⟨(R u113 Z2726 113),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4126 u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1349,Z5390,Z1349,Z1349⟩,⟨Z2201,(R (R Z7004 u30 30) u94 94),Z2201,Z2201⟩,Z2878⟩,⟨⟨(R u43 Z521 43),(R Z4912 u78 78),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1601,Z5761,Z1601,Z1601⟩,⟨(R u109 Z2326 109),(R (R Z7433 u64 64) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5069 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1850,(R (R Z5996 u30 30) u94 94),Z1850,Z1850⟩,⟨(R u49 Z2526 49),(R (R (R Z7657 u30 30) u88 88) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1188 87),Z5263,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2051,(R (R Z6784 u30 30) u94 94),Z2051,Z2051⟩,⟨Z2777,(R Z7831 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z335 72),(R (R Z4242 u60 60) u124 124),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u27 Z1386 27),(R (R Z5605 u60 60) u124 124),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u107 Z2228 107),Z7192,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2942⟩,⟨⟨(R u80 Z592 80),Z4943,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5780 u60 60) u124 124),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2358 109),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z934 u86 86),(R Z5125 u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1883,(R (R Z6136 u30 30) u94 94),Z1883,Z1883⟩,⟨(R u113 Z2558 113),(R Z7678 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3800,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1254,Z5302,Z1254,Z1254⟩,⟨Z2080,(R (R Z6850 u30 30) u94 94),Z2080,Z2080⟩,Z2816⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4544 u60 60) u124 124),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R (R Z1464 u91 91) u124 124),Z5646,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u43 Z2246 43),Z7238,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u45 Z634 45),Z5012,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1744,(R (R Z5811 u60 60) u124 124),Z1744,Z1744⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7535 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3294⟩,⟨⟨Z997,(R Z5157 u78 78),Z997,Z997⟩,⟨Z1946,Z6364,Z1946,Z1946⟩,⟨Z2628,(R (R Z7733 u30 30) u94 94),Z2628,Z2628⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1002,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1002,Z1002⟩,⟨Z1959,(R (R Z6414 u30 30) u94 94),Z1959,Z1959⟩,⟨Z2651,(R (R (R Z7740 u30 30) u64 64) u94 94),Z2651,Z2651⟩⟩,⟨⟨(R u72 Z178 72),Z3829,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1287,(R (R Z5310 u60 60) u124 124),Z1287,Z1287⟩,⟨(R u72 Z2085 72),(R Z6868 u64 64),(R u72 Z2085 72),(R u72 Z2085 72)⟩,Z2821⟩,⟨⟨(R u65 Z449 65),Z4576,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1490 u30 30),Z5708,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2270 107),Z7253,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2999⟩,⟨⟨(R u109 Z664 109),Z5017,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1769,(R (R Z5825 u60 60) u124 124),Z1769,Z1769⟩,⟨(R u80 Z2480 80),Z7578,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3305⟩⟩,⟨⟨⟨Z35,Z3639,Z35,Z35⟩,⟨Z1031,(R Z5179 u78 78),Z1031,Z1031⟩,⟨Z1986,(R (R Z6572 u30 30) u94 94),Z1986,Z1986⟩,⟨Z2681,(R (R Z7777 u30 30) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z227 65),Z3879,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1323,Z5377,Z1323,Z1323⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6972 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2853⟩,⟨⟨Z499,(R (R Z4700 u60 60) u124 124),Z499,Z499⟩,⟨(R u27 Z1573 27),Z5748,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u109 Z2313 109),(R (R Z7402 u30 30) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u80 Z809 80),(R (R Z5051 u60 60) u124 124),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u107 Z1818 107),(R (R Z5863 u60 60) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2515 113),(R (R (R Z7643 u30 30) u88 88) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1101 22),Z5203,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2018,(R (R Z6596 u30 30) u94 94),Z2018,Z2018⟩,⟨(R u22 Z2749 22),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z4170 u78 78),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨Z1357,(R (R Z5400 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2206,(R (R Z7073 u30 30) u94 94),Z2206,Z2206⟩,(R Z2890 u88 88)⟩,⟨⟨(R u107 Z547 107),(R Z4919 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u87 Z1612 87),Z5767,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2331 45),Z7448,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3196⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5080 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1857,Z6034,Z1857,Z1857⟩,⟨(R u49 Z2531 49),(R Z7664 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1193 87),Z5269,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2060,Z6796,Z2060,Z2060⟩,⟨(R Z2785 u86 86),Z7837,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u87 Z346 87),Z4274,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u27 Z1419 27),Z5618,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u107 Z2234 107),Z7216,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z2970 u60 60)⟩,⟨⟨(R u80 Z604 80),Z4982,(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u80 Z1670 80),Z5785,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3239⟩,⟨⟨Z972,(R Z5143 u78 78),Z972,Z972⟩,⟨Z1888,Z6300,Z1888,Z1888⟩,⟨(R u49 Z2587 49),(R Z7683 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1006,(R Z5166 u78 78),Z1006,Z1006⟩,⟨Z1967,(R (R (R Z6460 u30 30) u88 88) u94 94),Z1967,Z1967⟩,⟨Z2661,Z7754,Z2661,Z2661⟩⟩,⟨⟨Z183,Z3847,Z183,Z183⟩,⟨(R Z1304 u91 91),Z5347,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2089,Z6906,Z2089,Z2089⟩,(R u87 Z2831 87)⟩,⟨⟨Z463,Z4592,Z463,Z463⟩,⟨Z1505,(R (R Z5714 u60 60) u124 124),Z1505,Z1505⟩,⟨(R u107 Z2277 107),(R (R Z7259 u30 30) u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5024,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1774,Z5831,Z1774,Z1774⟩,⟨(R u49 Z2491 49),Z7595,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3654,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1038 u88 88),(R Z5183 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1990,(R (R Z6577 u30 30) u94 94),Z1990,Z1990⟩,⟨(R u113 Z2712 113),(R (R Z7782 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3883,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1336,Z5382,Z1336,Z1336⟩,⟨Z2169,(R (R Z6983 u30 30) u94 94),Z2169,Z2169⟩,(R Z2866 u64 64)⟩,⟨⟨(R Z506 u78 78),(R (R Z4726 u60 60) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u27 Z1579 27),Z5753,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 Z2317 109),(R (R Z7414 u30 30) u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u80 Z813 80),(R Z5060 u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1833,(R (R Z5869 u60 60) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2519 113),(R Z7650 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1108 22),Z5239,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2043,Z6629,Z2043,Z2043⟩,⟨Z2755,Z7809,Z2755,Z2755⟩⟩,⟨⟨(R u72 Z328 72),(R (R (R Z4179 u60 60) u78 78) u124 124),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u27 Z1362 27),Z5410,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u43 Z2217 43),(R (R Z7128 u30 30) u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u49 Z2902 49)⟩,⟨⟨Z565,Z4929,Z565,Z565⟩,⟨(R Z1621 u91 91),Z5772,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u45 Z2335 45),(R (R Z7453 u30 30) u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3206 u94 94)⟩,⟨⟨Z923,(R (R (R Z5085 u60 60) u78 78) u124 124),Z923,Z923⟩,⟨Z1869,(R Z6054 u88 88),Z1869,Z1869⟩,⟨(R u113 Z2551 113),(R Z7671 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3455⟩⟩,⟨⟨⟨Z161,Z3769,Z161,Z161⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z5274 u60 60) u124 124),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R Z2072 u8 8),(R (R (R Z6820 u30 30) u88 88) u94 94),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2793,Z7844,Z2793,Z2793⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4458 u60 60) u124 124),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1450,Z5631,Z1450,Z1450⟩,⟨(R u107 Z2238 107),(R Z7227 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2979⟩,⟨⟨(R u80 Z610 80),Z4989,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5791,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7522 u30 30) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3258⟩,⟨⟨Z990,(R Z5148 u78 78),Z990,Z990⟩,⟨(R u109 Z1918 109),(R (R Z6316 u30 30) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2603 113),Z7693,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1017,(R Z5170 u78 78),Z1017,Z1017⟩,⟨Z1975,(R (R Z6492 u64 64) u88 88),Z1975,Z1975⟩,⟨Z2670,(R Z7768 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z187,Z3861,Z187,Z187⟩,⟨Z1309,Z5367,Z1309,Z1309⟩,⟨(R u72 Z2093 72),Z6915,(R u72 Z2093 72),(R u72 Z2093 72)⟩,Z2840⟩,⟨⟨Z474,(R (R Z4640 u60 60) u124 124),Z474,Z474⟩,⟨Z1510,Z5727,Z1510,Z1510⟩,⟨(R u45 Z2301 45),(R (R (R Z7264 u30 30) u64 64) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z746 u16 16),Z5037,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1779,Z5843,Z1779,Z1779⟩,⟨(R u113 Z2507 113),(R (R Z7600 u30 30) u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3677,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1068 u23 23),(R (R (R Z5187 u60 60) u78 78) u124 124),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1994,(R (R Z6584 u30 30) u94 94),Z1994,Z1994⟩,⟨(R u113 Z2719 113),(R (R (R Z7786 u30 30) u64 64) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u22 Z267 22),(R (R Z4110 u60 60) u124 124),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1343,Z5386,Z1343,Z1343⟩,⟨Z2178,(R (R Z7001 u30 30) u94 94),Z2178,Z2178⟩,Z2871⟩,⟨⟨(R Z511 u78 78),(R Z4908 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1588,Z5757,Z1588,Z1588⟩,⟨(R u109 Z2322 109),(R Z7429 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5066 u78 78),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1843,(R Z5984 u88 88),Z1843,Z1843⟩,⟨(R u49 Z2523 49),(R (R (R Z7654 u30 30) u88 88) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1185 87),Z5245,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2048,(R Z6763 u64 64),Z2048,Z2048⟩,⟨Z2771,Z7823,Z2771,Z2771⟩⟩,⟨⟨(R u87 (R u72 Z332 72) 87),Z4216,(R u87 (R u72 Z332 72) 87),(R u87 (R u72 Z332 72) 87)⟩,⟨(R u27 Z1371 27),(R (R Z5415 u60 60) u124 124),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u43 Z2225 43),(R (R Z7141 u30 30) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u113 Z2930 113)⟩,⟨⟨(R Z588 u16 16),Z4935,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5777,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u45 Z2339 45),(R (R Z7457 u30 30) u94 94),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3210 u94 94)⟩,⟨⟨(R Z931 u86 86),(R Z5118 u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1877,Z6112,Z1877,Z1877⟩,⟨(R u113 Z2555 113),(R Z7675 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3462⟩⟩,⟨⟨⟨Z165,Z3794,Z165,Z165⟩,⟨(R u22 Z1216 22),(R (R Z5289 u60 60) u124 124),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2077,Z6843,Z2077,Z2077⟩,(R Z2811 u23 23)⟩,⟨⟨(R u72 Z392 72),(R (R Z4541 u60 60) u124 124),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R (R Z1461 u91 91) u124 124),Z5642,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨Z2242,(R Z7234 u88 88),Z2242,Z2242⟩,Z2991⟩,⟨⟨(R u45 Z628 45),Z5006,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1731,(R (R Z5804 u60 60) u124 124),Z1731,Z1731⟩,⟨Z2435,(R (R Z7531 u30 30) u94 94),Z2435,Z2435⟩,Z3263⟩,⟨⟨Z994,(R (R (R Z5154 u60 60) u78 78) u124 124),Z994,Z994⟩,⟨(R u109 Z1931 109),Z6344,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2616 113),(R (R Z7703 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3632,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1024,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1024,Z1024⟩,⟨Z1982,(R (R Z6536 u30 30) u94 94),Z1982,Z1982⟩,⟨Z2677,(R (R Z7773 u30 30) u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z206 1),Z3874,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1316,Z5373,Z1316,Z1316⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6942,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2846⟩,⟨⟨Z484,(R (R Z4684 u60 60) u124 124),Z484,Z484⟩,⟨(R Z1516 u94 94),(R (R Z5744 u60 60) u124 124),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2309 45),Z7288,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u80 Z753 80),(R (R Z5044 u60 60) u124 124),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1784,Z5859,Z1784,Z1784⟩,⟨(R u113 Z2511 113),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3690,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1093 u86 86),(R Z5192 u78 78),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2006,(R (R Z6588 u30 30) u94 94),Z2006,Z2006⟩,⟨Z2731,(R (R Z7791 u30 30) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4152 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1353,Z5392,Z1353,Z1353⟩,⟨Z2202,(R (R Z7005 u30 30) u94 94),Z2202,Z2202⟩,Z2880⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4913 u78 78),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1602,Z5763,Z1602,Z1602⟩,⟨(R u109 Z2327 109),Z7434,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3185⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5070 u60 60) u78 78) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1852,Z6004,Z1852,Z1852⟩,⟨(R u49 Z2527 49),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1189 87),(R (R Z5265 u60 60) u124 124),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2052,Z6788,Z2052,Z2052⟩,⟨Z2781,Z7833,Z2781,Z2781⟩⟩,⟨⟨(R u87 (R u72 Z336 72) 87),(R (R Z4243 u60 60) u124 124),(R u87 (R u72 Z336 72) 87),(R u87 (R u72 Z336 72) 87)⟩,⟨Z1413,Z5607,Z1413,Z1413⟩,⟨(R u107 Z2229 107),(R (R Z7193 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2946⟩,⟨⟨(R u80 Z596 80),Z4947,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5781,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2360 109),Z7470,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z936,(R Z5126 u78 78),Z936,Z936⟩,⟨Z1884,Z6176,Z1884,Z1884⟩,⟨Z2574,(R Z7679 u88 88),Z2574,Z2574⟩,Z3489⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3811,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u27 Z1255 27),(R (R Z5304 u60 60) u124 124),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2081,(R (R Z6851 u30 30) u94 94),Z2081,Z2081⟩,(R u87 Z2817 87)⟩,⟨⟨(R u1 Z414 1),Z4568,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1466,(R (R Z5647 u60 60) u124 124),Z1466,Z1466⟩,⟨(R u43 Z2247 43),(R (R Z7239 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u109 Z657 109),Z5013,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1754,(R (R Z5814 u60 60) u124 124),Z1754,Z1754⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7538 u30 30) u64 64) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3298⟩,⟨⟨Z998,(R Z5158 u78 78),Z998,Z998⟩,⟨Z1950,(R (R Z6366 u30 30) u94 94),Z1950,Z1950⟩,⟨Z2640,(R (R Z7734 u30 30) u94 94),Z2640,Z2640⟩,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3578,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1003,(R Z5163 u78 78),Z1003,Z1003⟩,⟨Z1962,(R (R Z6416 u30 30) u94 94),Z1962,Z1962⟩,⟨(R Z2653 u60 60),Z7744,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u72 Z179 72),Z3830,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1290,(R (R Z5311 u60 60) u124 124),Z1290,Z1290⟩,⟨Z2086,Z6870,Z2086,Z2086⟩,(R u87 Z2822 87)⟩,⟨⟨Z455,(R (R Z4578 u60 60) u124 124),Z455,Z455⟩,⟨(R Z1491 u30 30),Z5711,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u107 Z2272 107),Z7255,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R Z665 u78 78),(R (R Z5018 u60 60) u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1770,Z5828,Z1770,Z1770⟩,⟨(R u80 Z2481 80),(R (R Z7579 u30 30) u94 94),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3306⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1035,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1035,Z1035⟩,⟨Z1987,(R (R Z6573 u30 30) u94 94),Z1987,Z1987⟩,⟨(R u49 Z2682 49),(R (R Z7778 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3880,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1327,Z5378,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z6973 u30 30) u88 88) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2856⟩,⟨⟨Z500,(R (R Z4712 u60 60) u124 124),Z500,Z500⟩,⟨Z1575,(R (R Z5750 u60 60) u124 124),Z1575,Z1575⟩,⟨(R u109 Z2314 109),Z7406,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u80 Z810 80),(R (R Z5054 u60 60) u124 124),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u107 Z1819 107),Z5864,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2516 113),(R Z7646 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1102 22),Z5204,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2020,(R (R (R Z6597 u30 30) u64 64) u94 94),Z2020,Z2020⟩,⟨(R u22 Z2750 22),Z7803,(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z4172 u78 78),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R Z1358 u94 94),Z5403,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2210 43),Z7078,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z2891 u88 88)⟩,⟨⟨(R u107 Z551 107),(R Z4920 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u87 Z1613 87),Z5769,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2332 45),Z7449,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3198⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5081 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1858,Z6036,Z1858,Z1858⟩,⟨(R u49 Z2532 49),(R (R Z7666 u64 64) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3763,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5270,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2061,Z6801,Z2061,Z2061⟩,⟨(R Z2786 u86 86),Z7838,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4304 u60 60) u124 124),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u27 Z1421 27),Z5620,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u107 Z2235 107),Z7217,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2971⟩,⟨⟨Z605,Z4983,Z605,Z605⟩,⟨(R (R Z1673 u88 88) u94 94),(R (R Z5786 u60 60) u124 124),(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7507 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3241⟩,⟨⟨(R u87 Z981 87),(R (R (R Z5145 u60 60) u78 78) u124 124),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1889,(R Z6304 u88 88),Z1889,Z1889⟩,⟨(R u49 Z2588 49),(R (R Z7686 u64 64) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1007,(R Z5167 u78 78),Z1007,Z1007⟩,⟨Z1969,(R Z6468 u88 88),Z1969,Z1969⟩,⟨Z2664,Z7755,Z2664,Z2664⟩⟩,⟨⟨(R u72 Z184 72),Z3848,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1305,(R (R Z5349 u60 60) u124 124),Z1305,Z1305⟩,⟨(R u72 Z2090 72),Z6907,(R u72 Z2090 72),(R u72 Z2090 72)⟩,(R u87 Z2832 87)⟩,⟨⟨Z470,Z4596,Z470,Z470⟩,⟨Z1506,Z5715,Z1506,Z1506⟩,⟨(R Z2294 u124 124),(R (R Z7261 u30 30) u94 94),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3105⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5026 u60 60) u124 124),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1775,(R (R Z5835 u60 60) u124 124),Z1775,Z1775⟩,⟨(R u49 Z2495 49),(R (R Z7597 u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3671,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1040 u88 88),(R (R (R Z5184 u60 60) u78 78) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1991,(R (R Z6578 u30 30) u94 94),Z1991,Z1991⟩,⟨(R u113 Z2713 113),(R (R Z7783 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z244,Z3885,Z244,Z244⟩,⟨Z1337,Z5383,Z1337,Z1337⟩,⟨Z2175,Z6990,Z2175,Z2175⟩,Z2867⟩,⟨⟨(R Z507 u78 78),(R (R Z4728 u60 60) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1582,Z5754,Z1582,Z1582⟩,⟨(R u109 Z2319 109),(R Z7424 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3153⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z5063 u78 78),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1837,(R (R Z5870 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u113 Z2520 113),(R (R Z7651 u64 64) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3373⟩⟩,⟨⟨⟨Z87,Z3716,Z87,Z87⟩,⟨(R u22 Z1111 22),Z5241,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2044,Z6648,Z2044,Z2044⟩,⟨Z2762,(R Z7811 u64 64),Z2762,Z2762⟩⟩,⟨⟨(R u87 (R u72 Z329 72) 87),(R (R (R Z4180 u60 60) u78 78) u124 124),(R u87 (R u72 Z329 72) 87),(R u87 (R u72 Z329 72) 87)⟩,⟨(R u27 Z1365 27),Z5411,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u43 Z2221 43),(R (R Z7137 u30 30) u94 94),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u113 Z2921 113)⟩,⟨⟨Z579,Z4931,Z579,Z579⟩,⟨Z1625,Z5773,Z1625,Z1625⟩,⟨(R u45 Z2336 45),(R (R Z7454 u30 30) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3207 u94 94)⟩,⟨⟨Z924,(R Z5086 u78 78),Z924,Z924⟩,⟨Z1873,(R Z6056 u88 88),Z1873,Z1873⟩,⟨(R u113 Z2552 113),(R (R Z7672 u64 64) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3456⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3773,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5276,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R Z2073 u8 8),(R Z6824 u88 88),(R Z2073 u8 8),(R Z2073 u8 8)⟩,⟨Z2795,(R Z7847 u64 64),Z2795,Z2795⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4459 u60 60) u124 124),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1451,Z5633,Z1451,Z1451⟩,⟨(R u107 Z2239 107),(R Z7228 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2982⟩,⟨⟨Z615,Z4990,Z615,Z615⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5792,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7526,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3260⟩,⟨⟨Z991,(R Z5149 u78 78),Z991,Z991⟩,⟨(R u109 Z1924 109),Z6324,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2604 113),Z7695,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3618,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,(R Z5171 u78 78),Z1018,Z1018⟩,⟨Z1976,(R (R Z6498 u30 30) u94 94),Z1976,Z1976⟩,⟨Z2673,(R (R Z7769 u30 30) u94 94),Z2673,Z2673⟩⟩,⟨⟨Z191,Z3866,Z191,Z191⟩,⟨Z1310,Z5368,Z1310,Z1310⟩,⟨(R u72 Z2094 72),(R Z6934 u88 88),(R u72 Z2094 72),(R u72 Z2094 72)⟩,Z2841⟩,⟨⟨Z475,(R (R Z4664 u60 60) u124 124),Z475,Z475⟩,⟨(R Z1513 u94 94),(R (R Z5729 u60 60) u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2306 45),Z7272,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z747 u16 16),(R (R Z5039 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1780,(R (R Z5851 u60 60) u124 124),Z1780,Z1780⟩,⟨(R u113 Z2508 113),(R (R Z7601 u30 30) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3679,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1082 87),(R Z5188 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1995,(R (R Z6585 u30 30) u94 94),Z1995,Z1995⟩,⟨(R u113 Z2720 113),(R (R Z7787 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4112 u60 60) u124 124),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1347,(R (R Z5387 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2197,(R (R Z7002 u30 30) u94 94),Z2197,Z2197⟩,Z2874⟩,⟨⟨Z512,(R Z4910 u78 78),Z512,Z512⟩,⟨(R u27 Z1591 27),(R (R Z5758 u60 60) u124 124),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 Z2324 109),(R Z7430 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u80 (R Z826 u78 78) 80),(R Z5067 u78 78),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1847,Z5992,Z1847,Z1847⟩,⟨(R u49 Z2524 49),(R (R (R Z7655 u30 30) u88 88) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3739,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1186 87),Z5246,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2049,Z6779,Z2049,Z2049⟩,⟨Z2772,Z7825,Z2772,Z2772⟩⟩,⟨⟨(R u72 Z333 72),Z4228,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u27 Z1383 27),(R (R Z5416 u60 60) u124 124),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u107 Z2226 107),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z590 u16 16),Z4939,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5778,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2356 109),(R (R Z7458 u30 30) u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3211⟩,⟨⟨(R Z932 u86 86),(R Z5122 u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1879,(R Z6124 u88 88),Z1879,Z1879⟩,⟨(R u113 Z2556 113),(R Z7676 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3463⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3795,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1219,(R (R Z5295 u60 60) u124 124),Z1219,Z1219⟩,⟨Z2078,(R Z6847 u64 64),Z2078,Z2078⟩,(R Z2812 u23 23)⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z4542 u60 60) u124 124),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z5644 u60 60) u124 124),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u43 Z2243 43),(R Z7236 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2992⟩,⟨⟨(R u45 Z631 45),Z5007,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1742,Z5807,Z1742,Z1742⟩,⟨(R Z2456 u64 64),(R (R Z7533 u30 30) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3292⟩,⟨⟨Z995,(R Z5155 u78 78),Z995,Z995⟩,⟨Z1939,(R Z6348 u64 64),Z1939,Z1939⟩,⟨(R u113 Z2617 113),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3633,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1025,(R Z5176 u78 78),Z1025,Z1025⟩,⟨Z1983,Z6552,Z1983,Z1983⟩,⟨(R Z2678 u124 124),(R (R Z7774 u30 30) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3875,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1317,Z5374,Z1317,Z1317⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6947 u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2847⟩,⟨⟨Z488,Z4690,Z488,Z488⟩,⟨(R Z1517 u94 94),Z5745,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2310 45),(R Z7291 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u80 Z755 80),Z5045,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u43 Z1789 43),(R (R Z5860 u60 60) u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2512 113),(R Z7633 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3694,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1096 22),Z5195,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2012,(R (R Z6590 u30 30) u94 94),Z2012,Z2012⟩,⟨Z2734,(R (R Z7792 u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z300,(R Z4161 u78 78),Z300,Z300⟩,⟨(R Z1354 u94 94),(R (R Z5394 u60 60) u124 124),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2203,(R (R Z7006 u30 30) u94 94),Z2203,Z2203⟩,Z2883⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4914 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u87 Z1606 87),Z5764,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2328 109),(R (R Z7435 u30 30) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3186⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5071 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1853,Z6012,Z1853,Z1853⟩,⟨(R u49 Z2528 49),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1190 87),Z5266,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2054,Z6789,Z2054,Z2054⟩,⟨(R Z2782 u86 86),Z7834,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4244 u60 60) u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u27 Z1414 27),Z5611,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u107 Z2230 107),Z7195,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2952⟩,⟨⟨(R u80 Z597 80),(R (R Z4949 u60 60) u124 124),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨(R u80 Z1657 80),Z5782,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u109 Z2361 109),Z7475,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z959 u23 23),(R Z5138 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1885,(R (R Z6198 u30 30) u94 94),Z1885,Z1885⟩,⟨Z2575,(R Z7680 u88 88),Z2575,Z2575⟩,Z3491⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3818,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u27 Z1257 27),Z5305,(R u27 Z1257 27),(R u27 Z1257 27)⟩,⟨(R u72 Z2082 72),(R (R Z6852 u30 30) u94 94),(R u72 Z2082 72),(R u72 Z2082 72)⟩,Z2818⟩,⟨⟨(R u65 Z437 65),Z4572,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1477,(R (R Z5650 u60 60) u124 124),Z1477,Z1477⟩,⟨(R u43 Z2249 43),Z7244,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u109 Z659 109),Z5014,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1755,(R (R Z5815 u60 60) u124 124),Z1755,Z1755⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7551 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3299⟩,⟨⟨Z999,(R Z5159 u78 78),Z999,Z999⟩,⟨Z1953,Z6384,Z1953,Z1953⟩,⟨Z2647,(R (R Z7736 u30 30) u94 94),Z2647,Z2647⟩,Z3566⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34163 ok34163)
