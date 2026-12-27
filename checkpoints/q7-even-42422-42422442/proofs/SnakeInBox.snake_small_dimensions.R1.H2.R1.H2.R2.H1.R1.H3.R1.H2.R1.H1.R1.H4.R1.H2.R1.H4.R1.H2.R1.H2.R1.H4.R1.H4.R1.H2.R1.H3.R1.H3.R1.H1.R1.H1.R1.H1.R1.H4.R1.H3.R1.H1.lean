import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s34570 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277113) (lf 1044926379994775590) (lf 57349)) (node (lf 7315365931) (lf 918844280247222300) (lf 7315365931) (lf 7315365931)) (node (lf 114912724082829) (lf 14227865684) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057823949) (lf 7674512142180183867400) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13490004101) (lf 3408241) (lf 9003083058147849257002) (lf 13490004101)) (node (lf 16241819827) (lf 116558836432926) (lf 16241819827) (lf 16241819827)) (node (lf 64327135043605) (lf 9372081002112122585152) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577896691) (lf 738667307924226060) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182836931262867980292) (lf 900827139535339566) (lf 882808885621522488) (lf 10182836931262867980292)) (node (lf 4094124061) (lf 864783491727310888) (lf 4094124061) (lf 4094124061)) (node (lf 2056347) (lf 140751649472524) (lf 2056347) (lf 2056347)) (node (lf 2056315) (lf 9003074034455920082956) (lf 2056315) (lf 2056315))) (node (node (lf 125356406538405) (lf 1080950779503951900) (lf 125356406538405) (lf 125356406538405)) (node (lf 97926681115943859833552900) (lf 116560312827956) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 1071972721200316458) (lf 16577798375) (lf 16577798375)) (node (lf 141304358904001) (lf 747687701318516772) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1089541) (lf 3227973) (lf 9002857875967457067046) (lf 1089541)) (node (lf 26941189349391) (lf 1080977167783411740) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898132620) (lf 954868679756480570) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735787) (lf 6936741458422261956616) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13624270987) (lf 3506553) (lf 17180327984) (lf 13624270987)) (node (lf 33538930286613) (lf 7527136360068471586846) (lf 33538930286613) (lf 33538930286613)) (node (lf 680007) (lf 8855365009061525962828) (lf 680007) (lf 680007)) (node (lf 136905641320661) (lf 6567806579146423091212) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10671546515) (lf 1597536) (lf 7231979464182001549372) (lf 10671546515)) (node (lf 138551351550132) (lf 918826689403387944) (lf 138551351550132) (lf 138551351550132)) (node (lf 138553297895628) (lf 950362885400789012) (lf 138553297895628) (lf 138553297895628)) (node (lf 114852565098911132447113276) (lf 8707709957593427836942) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 126455112851590) (lf 900815587817930780) (lf 126455112851590) (lf 126455112851590)) (node (lf 15503843527) (lf 7822284277342989189172) (lf 15503843527) (lf 15503843527)) (node (lf 108807751456828358694338600) (lf 129757338239024) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3350935) (lf 1153014974101405732) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3490127) (lf 140748897255466) (lf 13221601413)) (node (lf 91277957943850287122169870) (lf 1135043453861691420) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092566125265038) (lf 1144052852273938490) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372022478413690945710) (lf 1044909887320424456) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 11745222795) (lf 107214061027356) (lf 1062957271447273520) (lf 11745222795)) (node (lf 103915996881045) (lf 8855364983772758523934) (lf 103915996881045) (lf 103915996881045)) (node (lf 9076798002143725928598) (lf 9372062998708729348180) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 9298276040563618513076) (lf 936825693676109836) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 86871821664394) (lf 1117002671837872200) (lf 8707908141265799938108) (lf 86871821664394)) (node (lf 106115691307167) (lf 116559910174766) (lf 106115691307167) (lf 106115691307167)) (node (lf 1925351) (lf 950367284521107492) (lf 1925351) (lf 1925351)) (node (lf 139104664395965) (lf 6936741465019331723284) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 31338833158153) (lf 1135006070465789980) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147913) (lf 9298276004821570879540) (lf 128106595147913) (lf 128106595147913)) (node (lf 136905372803241) (lf 129757338239032) (lf 136905372803241) (lf 136905372803241)) (node (lf 3277077) (lf 1153019372147982372) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 1153024870108856362) (lf 13356032135)) (node (lf 3288719401) (lf 8855220868584682405918) (lf 3288719401) (lf 3288719401)) (node (lf 132505178595533) (lf 8855365002464456196160) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192107241) (lf 1153051256106614792) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14026907785) (lf 107212987383838) (lf 846774590507515954) (lf 14026907785)) (node (lf 1405189058262892584) (lf 95668786282536) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1007691) (lf 1044951121154342920) (lf 1007691) (lf 1007691)) (node (lf 13872496543863466164280) (lf 7231970430594467725324) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8191210140077751713934) (lf 139651063988320) (lf 1153055658179723332) (lf 8191210140077751713934)) (node (lf 4362575921) (lf 9150449847353957941294) (lf 4362575921) (lf 4362575921)) (node (lf 6778560549) (lf 950367284655325222) (lf 6778560549) (lf 6778560549)) (node (lf 141304358953199) (lf 1153019371074240532) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1400875) (lf 113254932627484) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 136352327729216) (lf 15772262603) (lf 15772262603)) (node (lf 16846282987) (lf 1062965523690389572) (lf 16846282987) (lf 16846282987)) (node (lf 3211559) (lf 8707745998485074772004) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 846767993437749286) (lf 77978150488493595035746308)) (node (lf 7315267621) (lf 1080973869248479260) (lf 7315267621) (lf 7315267621)) (node (lf 130306155323589) (lf 139652204838996) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135039063399416036) (lf 738665109437841416) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1646729) (lf 3506545) (lf 1044932977064558640) (lf 1646729)) (node (lf 1482805) (lf 138549069316126) (lf 1482805) (lf 1482805)) (node (lf 134704738771141) (lf 7822347338732888768584) (lf 134704738771141) (lf 134704738771141)) (node (lf 16846315699) (lf 7010501415318493364236) (lf 16846315699) (lf 16846315699))) (node (node (lf 12147925139) (lf 1144021519413788718) (lf 1071960072789655608) (lf 12147925139)) (node (lf 35738221977629) (lf 1116985074618155048) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510321741) (lf 116008006647822) (lf 6510321741) (lf 6510321741)) (node (lf 17114833147) (lf 738668407435853838) (lf 17114833147) (lf 17114833147))) (node (node (lf 1368103) (lf 11274616860) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 138550545711156) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911047) (lf 122607492284464) (lf 16040911047) (lf 16040911047)) (node (lf 141303956250817) (lf 8560036937906308562980) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 4630585349) (lf 3375433) (lf 8707908129171172032550) (lf 4630585349)) (node (lf 61026184060967) (lf 116554675683356) (lf 61026184060967) (lf 61026184060967)) (node (lf 61028331806735) (lf 1144019866924613690) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735759) (lf 8707628889501600137224) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1155085) (lf 3391869) (lf 1044938474622779440) (lf 1155085)) (node (lf 64325255864341) (lf 8855301933377975222302) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827033) (lf 9372062994310682837068) (lf 1827033) (lf 1827033)) (node (lf 134706483601589) (lf 7231889365801174908940) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10067542152) (lf 17047249022) (lf 9002866895261339729980) (lf 10067542152)) (node (lf 138551351550132) (lf 8855392010868080934952) (lf 138551351550132) (lf 138551351550132)) (node (lf 778271) (lf 1004393987374891044) (lf 778271) (lf 778271)) (node (lf 141304224768189) (lf 6272631656766815633428) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 31338833174565) (lf 95663954444316) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 9298023803242437673012) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 17181597744) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227913) (lf 855774093315014692) (lf 3227913) (lf 3227913)))) (node (node (node (lf 7231862348606289805445) (lf 3391829) (lf 846770192461004842) (lf 7231862348606289805445)) (node (lf 105015105904783) (lf 756691602709479454) (lf 105015105904783) (lf 105015105904783)) (node (lf 53331750412365) (lf 900825485033406528) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946225) (lf 7674692286165279014920) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 13892706439) (lf 107215269134364) (lf 1071971067906097200) (lf 13892706439)) (node (lf 846776247694688404) (lf 9150539910550412492830) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 8120901717) (lf 1144046255204073568) (lf 8120901717) (lf 8120901717)) (node (lf 9298276040562678857908) (lf 1098955282677366796) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 33537050976269) (lf 1080976073842098252) (lf 9003074060844199149628) (lf 33537050976269)) (node (lf 105565935485086) (lf 138550143057966) (lf 105565935485086) (lf 105565935485086)) (node (lf 1925315) (lf 1062965521542905892) (lf 1925315) (lf 1925315)) (node (lf 9445872513900345000124) (lf 801722100888240148) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 57728186064937) (lf 13422362652) (lf 57728186064937) (lf 57728186064937)) (node (lf 128106595131529) (lf 14227767354) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063144) (lf 1044951124644003900) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440925) (lf 1062939679261130788) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1188989884648439812) (lf 3260771) (lf 7674728333653995716650) (lf 1188989884648439812)) (node (lf 62125695688745) (lf 7379508364282998194206) (lf 62125695688745) (lf 62125695688745)) (node (lf 16174948559) (lf 954868680561950784) (lf 16174948559) (lf 16174948559)) (node (lf 132507192074449) (lf 6051198665889813790732) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13959807116) (lf 954870333990141982) (lf 8707709977384637136946) (lf 13959807116)) (node (lf 67624059232307) (lf 810740295796162600) (lf 67624059232307) (lf 67624059232307)) (node (lf 1810643) (lf 1004392886252634124) (lf 1810643) (lf 1810643)) (node (lf 141303956300021) (lf 8781496932788888633356) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 6510092317) (lf 1144052856904466556) (lf 8781713142954398154832) (lf 6510092317)) (node (lf 12953567420) (lf 927837187193028654) (lf 12953567420) (lf 12953567420)) (node (lf 15638241445) (lf 140751649685542) (lf 15638241445) (lf 15638241445)) (node (lf 140204578824383) (lf 140747420925972) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 15704899755) (lf 136347495383068) (lf 15704899755) (lf 15704899755)) (node (lf 1679437) (lf 13422559304) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 140753059438696) (lf 15772246187) (lf 15772246187)) (node (lf 3326247) (lf 1153035864822644772) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3326269) (lf 1098969576328593446) (lf 1597573)) (node (lf 4093943821) (lf 927853678659469340) (lf 4093943821) (lf 4093943821)) (node (lf 130306155323533) (lf 17046683744) (lf 130306155323533) (lf 130306155323533)) (node (lf 1135039063399366860) (lf 8560027915313891016712) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1006739467) (lf 3309941) (lf 140749434142768) (lf 1006739467)) (node (lf 64325255864371) (lf 918821190502924318) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406084) (lf 9371900862525073948744) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727597867093) (lf 8707601870102859120652) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295408773) (lf 1116999922052169780) (lf 140750642249784) (lf 14295408773)) (node (lf 68723839311901) (lf 8855301938875533361192) (lf 68723839311901) (lf 68723839311901)) (node (lf 8389369941) (lf 1062965520066510862) (lf 8389369941) (lf 8389369941)) (node (lf 17114816747) (lf 846754799298150414) (lf 17114816747) (lf 17114816747))) (node (node (lf 10847144904496058220550) (lf 927833887449874460) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412634141899923931268) (lf 918833285130829876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266164902) (lf 116011093688368) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 1157564758855909568) (lf 765702100364902436) (lf 1157564758855909568) (lf 1157564758855909568)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 846770192460939306) (lf 4630683653)) (node (lf 34637770743847) (lf 1144030862041055260) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644900102929432590) (lf 113256140750906) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 131407411798191) (lf 882780298319101960) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 13758472325) (lf 3539325) (lf 140750105313328) (lf 13758472325)) (node (lf 64324987297813) (lf 7527172388865490616350) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728711) (lf 1080977167783559246) (lf 1728711) (lf 1728711)) (node (lf 136905641205973) (lf 8781415867995595816972) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14496743560) (lf 138551552344122) (lf 8707746011679214305340) (lf 14496743560)) (node (lf 69823350956091) (lf 810743594331045934) (lf 69823350956091) (lf 69823350956091)) (node (lf 12986944728738600517712) (lf 122606552743972) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304224719085) (lf 6936714443421567451156) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 26940786663433) (lf 1144009971319816220) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 9150485879449511854132) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608430249) (lf 1062965522482430002) (lf 128108608430249) (lf 128108608430249)) (node (lf 3178765) (lf 1062939679261065252) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 140748897321002) (lf 9597689991)) (node (lf 131404458746023) (lf 8855193846986918133790) (lf 131404458746023) (lf 131404458746023)) (node (lf 62128917192783) (lf 9371846814931498893376) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 1153024867827154952) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 96217938911371) (lf 116561319460892) (lf 1099005860212703280) (lf 96217938911371)) (node (lf 9002857884217955877012) (lf 1134993975838244894) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564368585) (lf 1004392885984198664) (lf 14564368585) (lf 14564368585)) (node (lf 17114800375) (lf 9002812825677532119052) (lf 17114800375) (lf 17114800375))) (node (node (lf 86441664369572064459407374) (lf 113262784675918) (lf 1153035866567475262) (lf 86441664369572064459407374)) (node (lf 139650795946142) (lf 1135002771930955822) (lf 139650795946142) (lf 139650795946142)) (node (lf 7315726437) (lf 140751649669156) (lf 7315726437) (lf 7315726437)) (node (lf 2089087) (lf 1062930883168043028) (lf 2089087) (lf 2089087))) (node (node (lf 128104447402149) (lf 786460) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 16912449594) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052578913616040) (lf 1098994320172548156) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3359007) (lf 7674692301558441803812) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1188989886728839172) (lf 3228009) (lf 8707800044979138199594) (lf 1188989886728839172)) (node (lf 7583834161) (lf 8855247890182446678046) (lf 7583834161) (lf 7583834161)) (node (lf 16174948553) (lf 1080969471202164800) (lf 16174948553) (lf 16174948553)) (node (lf 141303419347153) (lf 6567707499954620760076) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10403094675) (lf 1135014319085289502) (lf 8707908135768241799218) (lf 10403094675)) (node (lf 1548349) (lf 11274764328) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 122604942131212) (lf 1827019) (lf 1827019)) (node (lf 141303956283609) (lf 9002866868873060663308) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 352291) (lf 10603446300) (lf 9003074085033454960744) (lf 352291)) (node (lf 565315) (lf 1116988373153349678) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 116009885696042) (lf 16443547845) (lf 16443547845)) (node (lf 9445881521099197104318) (lf 8560226080294565445652) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3288686629) (lf 918839882200645660) (lf 3288686629) (lf 3288686629)) (node (lf 59928820162573) (lf 113263388508236) (lf 59928820162573) (lf 59928820162573)) (node (lf 8389533805) (lf 140753864646772) (lf 8389533805) (lf 8389533805)) (node (lf 3244337) (lf 1153052357497307172) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204363) (lf 3473729) (lf 7674692302657953431590) (lf 1204363)) (node (lf 11068316686594471133196) (lf 1135019264605519900) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 130306960629901) (lf 138555109113976) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856700463) (lf 747672308692598792) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 11476770955) (lf 3408249) (lf 127550328602672) (lf 11476770955)) (node (lf 29140480991253) (lf 1116979577060016158) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 1144024264971386952) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 112434676557187077582389300) (lf 6936723446222775697420) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1237015) (lf 13423370312) (lf 1071986461069115448) (lf 1237015)) (node (lf 8389107741) (lf 8855337967672552390696) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 950350790772703252) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675347548) (lf 7010609502809062080526) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 127005338427527) (lf 810743593928343580) (lf 127005338427527) (lf 127005338427527)) (node (lf 5302198343) (lf 1080962874132086836) (lf 5302198343) (lf 5302198343)) (node (lf 62129453998121) (lf 127558314950704) (lf 62129453998121) (lf 62129453998121)) (node (lf 3252619) (lf 8560054952304818077732) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074084997) (lf 3490125) (lf 1044928579018031146) (lf 11074084997)) (node (lf 61027123585067) (lf 139646433230876) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405532684431) (lf 138546787385402) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762366017710) (lf 140746615554056) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9961448981879698046982) (lf 3473791) (lf 1071961172301299760) (lf 9961448981879698046982)) (node (lf 134702859460787) (lf 9371846796239801221150) (lf 134702859460787) (lf 134702859460787)) (node (lf 1826967) (lf 1080980466318442580) (lf 1826967) (lf 1826967)) (node (lf 139104664461493) (lf 76969572433932) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3959660571) (lf 107215269396544) (lf 8707800054874742849596) (lf 3959660571)) (node (lf 34638576082975) (lf 105564793733166) (lf 34638576082975) (lf 34638576082975)) (node (lf 1892581) (lf 950362886474530852) (lf 1892581) (lf 1892581)) (node (lf 141304224653501) (lf 6936723450620822208532) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 57727112241161) (lf 918833285130780700) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 1080962874132398132) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136904835899593) (lf 122608297689144) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244303) (lf 801730897383931940) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 8560136020396645777450) (lf 10134610055)) (node (lf 1071961176664260774) (lf 95668115193886) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192777) (lf 9150503900445091135552) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 8707800026287440527368) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7600842271574514024582) (lf 138551552344092) (lf 140753326932016) (lf 7600842271574514024582)) (node (lf 66524279119913) (lf 9372026940224896368670) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777865) (lf 122604673761288) (lf 1777865) (lf 1777865)) (node (lf 1144050661371822310) (lf 1062926485121597452) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 999886538786652302) (lf 1144030866671910996) (lf 1153049061109858372) (lf 999886538786652302)) (node (lf 4362592313) (lf 7600923345159537033262) (lf 4362592313) (lf 4362592313)) (node (lf 7852630117) (lf 950357389050527782) (lf 7852630117) (lf 7852630117)) (node (lf 14093884494345342271550) (lf 801722101290909716) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 127554691580068) (lf 17046683676) (lf 127554691580068) (lf 127554691580068)) (node (lf 8560262142083443753096) (lf 113262583201856) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960235) (lf 1044957721847988286) (lf 16040960235) (lf 16040960235)) (node (lf 3260709) (lf 1153024869706203172) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11342520455) (lf 3195245) (lf 9003056036550084984874) (lf 11342520455)) (node (lf 11289920815357093109794) (lf 105563719991326) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 1728707) (lf 9150666030031676768320) (lf 1728707) (lf 1728707)) (node (lf 1153054011731837136) (lf 8707529812508821061644) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12013756563) (lf 107213658783784) (lf 9003074055346641010738) (lf 12013756563)) (node (lf 68723839311931) (lf 131952670539816) (lf 68723839311931) (lf 68723839311931)) (node (lf 2056403) (lf 1004406080392364044) (lf 2056403) (lf 2056403)) (node (lf 1153058410315284696) (lf 1153035863212032012) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 88255274414891845003001860) (lf 918821190502694940) (lf 1153052362329145452) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 9372080992216517935150) (lf 1613893) (lf 1613893)) (node (lf 7449944167) (lf 950367284923760682) (lf 7449944167) (lf 7449944167)) (node (lf 141304359002353) (lf 8781713109969049321492) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 4093992997) (lf 1080969471201902620) (lf 4093992997) (lf 4093992997)) (node (lf 100344827885064449117683724) (lf 116562057658446) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104396091627) (lf 6936606350433440595976) (lf 139104396091627) (lf 139104396091627)) (node (lf 3277107) (lf 91263223595046) (lf 3277107) (lf 3277107)))))) (node (node (node (node (node (lf 155653) (lf 3309881) (lf 1062940778772693030) (lf 155653)) (node (lf 7315218445) (lf 927851479636181020) (lf 7315218445) (lf 7315218445)) (node (lf 130305886871749) (lf 131955623329876) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091597) (lf 6125057697579801018376) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11342520453) (lf 3441009) (lf 1153055656434892842) (lf 11342520453)) (node (lf 133052988022930) (lf 10603986974) (lf 133052988022930) (lf 133052988022930)) (node (lf 102762974726248130400632900) (lf 7600977402648716738632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846332147) (lf 6567779557548658819084) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182981059645083369476) (lf 927848737299611694) (lf 936852081955274808) (lf 10182981059645083369476)) (node (lf 8389107771) (lf 900812289283145768) (lf 8389107771) (lf 8389107771)) (node (lf 9224371956932425629850) (lf 950349690858405902) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523849851) (lf 1153051256375050252) (lf 8523849851) (lf 8523849851))) (node (node (lf 125355601207428) (lf 1134993975837704220) (lf 125355601207428) (lf 125355601207428)) (node (lf 117111747322053) (lf 12080382004) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638257863) (lf 1098994318964588586) (lf 15638257863) (lf 15638257863)) (node (lf 141304224751857) (lf 747687701855387684) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 872488965) (lf 3260741) (lf 1153024869840420902) (lf 872488965)) (node (lf 61026184060971) (lf 1117005965339246620) (lf 61026184060971) (lf 61026184060971)) (node (lf 8707854107422429315212) (lf 105559559241786) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090799) (lf 7231889363602151653384) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11476885643) (lf 3187075) (lf 855787287454646320) (lf 11476885643)) (node (lf 64325524332597) (lf 7600923336363444011038) (lf 64325524332597) (lf 64325524332597)) (node (lf 974931) (lf 1080976068271931468) (lf 974931) (lf 974931)) (node (lf 136905641320629) (lf 765688906225369100) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10671546503) (lf 16107724912) (lf 7674701321951836094524) (lf 10671546503)) (node (lf 138551351550132) (lf 8855355982071061905448) (lf 138551351550132) (lf 138551351550132)) (node (lf 794719) (lf 1062965520469164052) (lf 794719) (lf 794719)) (node (lf 14020088509751603462204) (lf 8781496933888400261134) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 126455515504774) (lf 918829986595848220) (lf 126455515504774) (lf 126455515504774)) (node (lf 13893165191) (lf 864790090944610356) (lf 13893165191) (lf 13893165191)) (node (lf 108807751488355205487591464) (lf 130856044576816) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3514795) (lf 801730896981262372) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074183301) (lf 3293521) (lf 801734195918815274) (lf 11074183301)) (node (lf 105015105904807) (lf 1144050653250650140) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781650092016033906830) (lf 7527172407557188288576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 140746615619592) (lf 1974385) (lf 1974385))) (node (node (lf 13892706443) (lf 107214463729692) (lf 140750642249776) (lf 13892706443)) (node (lf 134702859460773) (lf 9150512888952648220702) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777753) (lf 9372081013107238862932) (lf 1777753) (lf 1777753)) (node (lf 9298276040563618382004) (lf 1044912086343614476) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1946329101) (lf 1135017070347386952) (lf 8781695117560772362300) (lf 1946329101)) (node (lf 140200686117039) (lf 11677728814) (lf 140200686117039) (lf 140200686117039)) (node (lf 1990887) (lf 950373881590972452) (lf 1990887) (lf 1990887)) (node (lf 139104127525053) (lf 7010528441314304147476) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 57728185999397) (lf 1144013269854748700) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035269) (lf 12885426234) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789159081) (lf 134154579509304) (lf 132506789159081) (lf 132506789159081)) (node (lf 3293461) (lf 846766893926121508) (lf 3293461) (lf 3293461)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 8560145027595900534826) (lf 7305658333200028598407)) (node (lf 4362477615) (lf 98966650126366) (lf 4362477615) (lf 4362477615)) (node (lf 14027448525) (lf 9150512907644345892928) (lf 14027448525) (lf 14027448525)) (node (lf 141303419363565) (lf 1153052355618258952) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9530605704) (lf 878307491057238046) (lf 1062947375842525234) (lf 9530605704)) (node (lf 11511308769138242388008) (lf 7084333443002902364200) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1007643) (lf 1062965519663857672) (lf 1007643) (lf 1007643)) (node (lf 13872496543863466033208) (lf 7674692288364302270476) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4362330141) (lf 1117024662070427760) (lf 8707908152260916215888) (lf 4362330141)) (node (lf 4362543153) (lf 9298023799943902789678) (lf 4362543153) (lf 4362543153)) (node (lf 15906709733) (lf 1044957720237375526) (lf 15906709733) (lf 15906709733)) (node (lf 141304358953151) (lf 846758097833099284) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 3959808043) (lf 116553870163996) (lf 3959808043) (lf 3959808043)) (node (lf 13758980235) (lf 138551351017536) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 1098994320709419076) (lf 16040943819) (lf 16040943819)) (node (lf 3227943) (lf 9002893903664964468772) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 936839987327336486) (lf 1106053)) (node (lf 4094042125) (lf 1117002666804314140) (lf 4094042125) (lf 4094042125)) (node (lf 114912724033677) (lf 16107044960) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080994218402152652) (lf 6936714436824497684488) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 13490266249) (lf 3178869) (lf 1062947375842476080) (lf 13490266249)) (node (lf 33538930286643) (lf 139648580960286) (lf 33538930286643) (lf 33538930286643)) (node (lf 134704738771093) (lf 927851480844189768) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224480056519836713138) (lf 7231862344203410636812) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295408787) (lf 107214463778868) (lf 1098981670956531768) (lf 14295408787)) (node (lf 68723839311925) (lf 7379562412976084877352) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389402717) (lf 846754800841752590) (lf 8389402717) (lf 8389402717)) (node (lf 16980599027) (lf 6936723447322287325198) (lf 16980599027) (lf 16980599027))) (node (node (lf 10846892702916925472774) (lf 92362869375004) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 117111747289221) (lf 139650057355316) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911015) (lf 14160429104) (lf 16040911015) (lf 16040911015)) (node (lf 1157564759124410608) (lf 1153012775078117412) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 1409392645) (lf 3408201) (lf 1153049059096592422) (lf 1409392645)) (node (lf 34637904994319) (lf 1080980466318344220) (lf 34637904994319) (lf 34637904994319)) (node (lf 100949364644900102929465414) (lf 109957605818426) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735727) (lf 1153014972222357512) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5167620109) (lf 3416479) (lf 1062952873400696880) (lf 5167620109)) (node (lf 33538661720085) (lf 9150449838557864919070) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777863) (lf 9372081008709192351820) (lf 1777863) (lf 1777863)) (node (lf 139104933028069) (lf 7674611223571009454092) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 118757323341960) (lf 107215269134394) (lf 1153025970828460092) (lf 118757323341960)) (node (lf 1564735) (lf 9150539916047970631720) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 950352990869733412) (lf 1827023) (lf 1827023)) (node (lf 139105067245805) (lf 738671705970737172) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 22542605918217) (lf 1080959575597105180) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874309) (lf 9371810779537410097204) (lf 57729796874309) (lf 57729796874309)) (node (lf 132506789404841) (lf 17181696048) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260681) (lf 882795691481890852) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1006706695) (lf 3424597) (lf 855777391849963562) (lf 1006706695)) (node (lf 131404458746027) (lf 7084306415907579953182) (lf 131404458746027) (lf 131404458746027)) (node (lf 62127843434573) (lf 8855337980866691924032) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913489) (lf 8560136001704948105224) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11745353871) (lf 109964249595932) (lf 140751447654448) (lf 11745353871)) (node (lf 1098981675319574692) (lf 9298113863140357341214) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510288969) (lf 9298276037806919712880) (lf 6510288969) (lf 6510288969)) (node (lf 2023543) (lf 140746883989516) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663780156267462668) (lf 1117004870861127756) (lf 1153051259596275772) (lf 85837127663780156267462668)) (node (lf 139650863194286) (lf 139649654702126) (lf 139650863194286) (lf 139650863194286)) (node (lf 1990851) (lf 1062972118612672548) (lf 1990851) (lf 1990851)) (node (lf 9445872513899808129212) (lf 81367618945044) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 57727649128457) (lf 13690830876) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107668971721) (lf 786490) (lf 128107668971721) (lf 128107668971721)) (node (lf 8855486620552901755048) (lf 1062965523153518652) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3473693) (lf 1098968476816965668) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740205152082650513412) (lf 3342691) (lf 8560172049193664806954) (lf 9740205152082650513412)) (node (lf 62126769446959) (lf 7600869293167915466782) (lf 62126769446959) (lf 62126769446959)) (node (lf 132505178579145) (lf 9150539929242110165056) (lf 132505178579145) (lf 132505178579145)) (node (lf 141303419363537) (lf 6124985642184786214924) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 13959807112) (lf 107212987695134) (lf 9002857882564526833714) (lf 13959807112)) (node (lf 32439015923739) (lf 7379508369780556333096) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810635) (lf 950352989259120652) (lf 1810635) (lf 1810635)) (node (lf 136905775554793) (lf 9002857861673805905932) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 158336117375004) (lf 756691601501437980) (lf 1153051260938453072) (lf 158336117375004)) (node (lf 140750441922748) (lf 9298086850338686091310) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443613413) (lf 116009885630506) (lf 16443613413) (lf 16443613413)) (node (lf 140204310388927) (lf 8560136008302017871892) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 128654538793098) (lf 138546787074076) (lf 128654538793098) (lf 128654538793098)) (node (lf 42336231399437) (lf 131954818023496) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 1071986467847127148) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391789) (lf 8707908128071660404772) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 140748628885542) (lf 1138823)) (node (lf 7315365925) (lf 954875276826345500) (lf 7315365925) (lf 7315365925)) (node (lf 130306960629957) (lf 136355548954736) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 8707601867903835865096) (lf 1957999) (lf 1957999))) (node (node (lf 2885804043) (lf 3342709) (lf 103358120001584) (lf 2885804043)) (node (lf 33538661834789) (lf 954849988058759198) (lf 33538661834789) (lf 33538661834789)) (node (lf 8117540287063797563540) (lf 1080973869248675912) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 68727597867061) (lf 9002749775282748817420) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14295670933) (lf 1135014320561684532) (lf 1071971067906097208) (lf 14295670933)) (node (lf 4094074909) (lf 9298023796645367906344) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 140751649488910) (lf 6241820701) (lf 6241820701)) (node (lf 1144052860663513322) (lf 1062927584633159694) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 96218610196615) (lf 954855485616750620) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412670170696942895236) (lf 927840484519788596) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1908841) (lf 122608163455024) (lf 1908841) (lf 1908841)) (node (lf 1157563659344281792) (lf 6936741473815424745508) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 855777391849898026) (lf 4630814725)) (node (lf 25841409253391) (lf 131948912312348) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967751) (lf 1135020364117164090) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773452463) (lf 936823494652854280) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112159649513604) (lf 3359103) (lf 936853181466918960) (lf 112159649513604)) (node (lf 93091568025198314593222676) (lf 7600959365160463040542) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2023635) (lf 1117005965339394126) (lf 2023635) (lf 2023635)) (node (lf 136905641205941) (lf 9002776796880513089548) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14496727176) (lf 900827140743299136) (lf 8781532987974186729532) (lf 14496727176)) (node (lf 35738356146207) (lf 7084360467899201519662) (lf 35738356146207) (lf 35738356146207)) (node (lf 843877) (lf 950357388916310052) (lf 843877) (lf 843877)) (node (lf 141304224719069) (lf 8707601874500905631764) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 57727649128487) (lf 12080021532) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874249) (lf 927840485727911988) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803301) (lf 1062972119552196658) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195149) (lf 1071946878650023972) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 7010609518202224869418) (lf 10134560903)) (node (lf 131403384938639) (lf 9150341752166807830558) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395977) (lf 7600977398250670227520) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695729) (lf 7674728314962298044424) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 113810124955787) (lf 13087014940) (lf 140753058463792) (lf 113810124955787)) (node (lf 1098981675319459988) (lf 1144001175227203614) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16711885013) (lf 950352988990685192) (lf 16711885013) (lf 16711885013)) (node (lf 16712130791) (lf 1153019370537369612) (lf 16712130791) (lf 16712130791))) (node (node (lf 87421577519247) (lf 116561319559252) (lf 8707908142365311565886) (lf 87421577519247)) (node (lf 1581121) (lf 1144009971319914542) (lf 1581121) (lf 1581121)) (node (lf 7852597349) (lf 950352991003951142) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544902529118) (lf 1071938082557001748) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 128104447402121) (lf 16107044892) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560226109437932765320) (lf 17046683706) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 140751649865788) (lf 1925227) (lf 1925227)) (node (lf 3244321) (lf 8560136017098110894116) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1122439) (lf 3309929) (lf 1153035865225297962) (lf 1122439)) (node (lf 62126769446953) (lf 9150395795362336374814) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080978823360118984) (lf 1116998268757999680) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419314385) (lf 666609714423037964) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12013707411) (lf 1144021518340046878) (lf 8781695112063214223410) (lf 12013707411)) (node (lf 35738222026805) (lf 105564391079976) (lf 35738222026805) (lf 35738222026805)) (node (lf 2056415) (lf 116007872430092) (lf 2056415) (lf 2056415)) (node (lf 141303956185305) (lf 8707745985290935238668) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 417827) (lf 86865311154204) (lf 1153051262549065832) (lf 417827)) (node (lf 1614019) (lf 1135002771931267118) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 950362886877184042) (lf 16443547813) (lf 16443547813)) (node (lf 9445881518900173848766) (lf 8707908119275567382548) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 4094042155) (lf 927847081589604380) (lf 4094042155) (lf 4094042155)) (node (lf 59928551661581) (lf 116561923440716) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194637) (lf 140753864745076) (lf 7584194637) (lf 7584194637)) (node (lf 3309873) (lf 1153055656032239652) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597579) (lf 3506497) (lf 8560136018197622521894) (lf 1597579)) (node (lf 1433647) (lf 1144026463994478620) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 139654620758136) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438094895) (lf 6936723444023752441864) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 13624254603) (lf 3424633) (lf 129749620293680) (lf 13624254603)) (node (lf 64324987412517) (lf 1134993975837933598) (lf 64324987412517) (lf 64324987412517)) (node (lf 729171) (lf 9372062992111659581512) (lf 729171) (lf 729171)) (node (lf 112434528969722038816768052) (lf 8560036924712169029644) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1237139) (lf 13691805772) (lf 1099008059235991608) (lf 1237139)) (node (lf 95509714830349899919687708) (lf 9371846801737359360040) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 14832804045) (lf 950352989795991572) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050675347516) (lf 7231970431693979353102) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 95668787273862) (lf 11677319196) (lf 95668787273862) (lf 95668787273862)) (node (lf 13893181639) (lf 1116991671687921716) (lf 13893181639) (lf 13893181639)) (node (lf 66527500509225) (lf 129749620514864) (lf 66527500509225) (lf 66527500509225)) (node (lf 3285391) (lf 8707628904894762926116) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 1062942977795948586) (lf 13221568645)) (node (lf 61026049810447) (lf 1117024657037197340) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125297862) (lf 139646433230906) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855513644349823500462) (lf 7674647250169005228040) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9961593105863866925062) (lf 3506559) (lf 1098982770468175920) (lf 9961593105863866925062)) (node (lf 99517816152213) (lf 7600977379558972555294) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023623) (lf 1117009263874277460) (lf 2023623) (lf 2023623)) (node (lf 139104664330421) (lf 846753699786522636) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 3959676955) (lf 1080971125838446656) (lf 8781587031169715273788) (lf 3959676955)) (node (lf 69823216705583) (lf 109962840309806) (lf 69823216705583) (lf 69823216705583)) (node (lf 1925349) (lf 1004406082002976804) (lf 1925349) (lf 1925349)) (node (lf 141304224522429) (lf 765693303735009300) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 31339370061861) (lf 98962489376796) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135754527527676485861384) (lf 1116991671688233012) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835899561) (lf 127557509644344) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293455) (lf 6936777502612443775012) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 8707709972986590625834) (lf 11208351879)) (node (lf 1071952929991475342) (lf 783713200473751582) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12396716465226540220488) (lf 9298077853035035983936) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 13577312605488510795824) (lf 8781587002582412951560) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 9597722761) (lf 139651063988252) (lf 1099009158747635760) (lf 9597722761)) (node (lf 66524816023593) (lf 9298275992726942973982) (lf 66524816023593) (lf 66524816023593)) (node (lf 2040025) (lf 950362884595482632) (lf 2040025) (lf 2040025)) (node (lf 2039929) (lf 1098955282677432332) (lf 2039929) (lf 2039929))) (node (node (lf 999903581552459926) (lf 131954482479200) (lf 9003074065242245660740) (lf 999903581552459926)) (node (lf 4362592305) (lf 7822284274044454305838) (lf 4362592305) (lf 4362592305)) (node (lf 7315693637) (lf 116009617260582) (lf 7315693637) (lf 7315693637)) (node (lf 141304358985975) (lf 6936777493816350752788) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 1044928033423917192) (lf 105557411708956) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663051) (lf 116561118134336) (lf 1663051) (lf 1663051)) (node (lf 16846266603) (lf 1062965523287736382) (lf 16846266603) (lf 16846266603)) (node (lf 3309861) (lf 8707718976887310499876) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13490004103) (lf 3285391) (lf 1153049059365027882) (lf 13490004103)) (node (lf 11289920812058490978322) (lf 109961766567966) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1990867) (lf 9298239982621621616704) (lf 1990867) (lf 1990867)) (node (lf 1153054011731804368) (lf 9002677717688710758412) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 7748434236364146507923) (lf 1135014319756378152) (lf 1153051258925187122) (lf 7748434236364146507923)) (node (lf 4094124085) (lf 136350717116456) (lf 4094124085) (lf 4094124085)) (node (lf 1728667) (lf 950367282910494732) (lf 1728667) (lf 1728667)) (node (lf 1121531563521933528) (lf 8707908114877520871436) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 99517145063557) (lf 927828389891653660) (lf 1153055660864077932) (lf 99517145063557)) (node (lf 46734412161093) (lf 12080070708) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 950373881993625642) (lf 7047274535) (lf 7047274535)) (node (lf 141304359002305) (lf 9003074038853966594068) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 2885984269) (lf 1116998268757737500) (lf 2885984269) (lf 2885984269)) (node (lf 100344827939109294114947084) (lf 13825212494) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873101) (lf 7674476113383164837896) (lf 132507057873101) (lf 132507057873101)) (node (lf 3522869) (lf 846767993437683750) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 286725) (lf 3326265) (lf 140748628820006) (lf 286725)) (node (lf 4094042149) (lf 954873077803057180) (lf 4094042149) (lf 4094042149)) (node (lf 112713566560397) (lf 136353669906516) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590605) (lf 6272631650169745866760) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13490004101) (lf 3457393) (lf 97860293378096) (lf 13490004101)) (node (lf 133052988022930) (lf 131951999451166) (lf 133052988022930) (lf 133052988022930)) (node (lf 102762089264516544363790356) (lf 918844281589432392) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662515) (lf 738667308461096972) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840616371454885892) (lf 107214061436974) (lf 1044938474622779448) (lf 83418980840616371454885892)) (node (lf 68723570860061) (lf 927833887450021928) (lf 68723570860061) (lf 68723570860061)) (node (lf 1810525) (lf 950352989393338382) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 1153052355886694412) (lf 8389615675) (lf 8389615675))) (node (node (lf 1026919682362613892) (lf 1144001175226662940) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 112713432342661) (lf 131953475846196) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257831) (lf 140751649718314) (lf 15638257831) (lf 15638257831)) (node (lf 141304224751809) (lf 6936723459416915230756) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 8781587019075087368230) (lf 1409359877)) (node (lf 34637904994343) (lf 1135020364117164060) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898083468) (lf 1116998268757737530) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735783) (lf 7674611221371986198536) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13624500363) (lf 3219847) (lf 882808885621522480) (lf 13624500363)) (node (lf 31339638464533) (lf 7822284265248361283614) (lf 31339638464533) (lf 31339638464533)) (node (lf 974919) (lf 1117004865827766348) (lf 974919) (lf 974919)) (node (lf 139104664576213) (lf 6936741460621285212172) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10134659209) (lf 16644595832) (lf 8560145037491505184828) (lf 10134659209)) (node (lf 16913006781) (lf 7822347321140702724136) (lf 16913006781) (lf 16913006781)) (node (lf 778319) (lf 1098994317488193556) (lf 778319) (lf 778319)) (node (lf 141304224768245) (lf 9002857862773317533710) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 1384489) (lf 927837185984806940) (lf 1384489) (lf 1384489)) (node (lf 15503777927) (lf 8855301945472603127860) (lf 15503777927) (lf 15503777927)) (node (lf 108807751488355205353373736) (lf 130856849883184) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3178761) (lf 90163711967268) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221666949) (lf 3342673) (lf 8707664936990316838954) (lf 13221666949)) (node (lf 96218744414351) (lf 1144052852273938460) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 7600959383852160712768) (lf 1712209) (lf 1712209)) (node (lf 62129856946281) (lf 7010609499510527197192) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671480967) (lf 1597468) (lf 1044949469739221040) (lf 10671480967)) (node (lf 134702859460757) (lf 9371873817837565493278) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288981) (lf 1117024657037197408) (lf 6510288981) (lf 6510288981)) (node (lf 9150688575524852891828) (lf 1062926485121531916) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 4093878293) (lf 1144024269602144328) (lf 1153049060572987452) (lf 4093878293)) (node (lf 140200686117023) (lf 131953073193006) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892547) (lf 1044951123033391140) (lf 1892547) (lf 1892547)) (node (lf 9445872513900345131228) (lf 8707628896098669903892) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 57727112224777) (lf 475164) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 13422362682) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835670185) (lf 17181696056) (lf 136904835670185) (lf 136904835670185)) (node (lf 3375389) (lf 936838887815708708) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3162467) (lf 8707718980185845383210) (lf 1122313)) (node (lf 7583703087) (lf 810734798238023710) (lf 7583703087) (lf 7583703087)) (node (lf 132505178595529) (lf 9298086860234290741312) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192107217) (lf 1153055654153191432) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 114358739894408) (lf 900827138461597726) (lf 1098976173398360114) (lf 114358739894408)) (node (lf 33539064487979) (lf 783718700582027304) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608356753915930) (lf 950340894631034892) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496543862660726840) (lf 8560136003903971360780) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 6509813789) (lf 1135039060579942512) (lf 8781695128555888640080) (lf 6509813789)) (node (lf 11806208975238779568176) (lf 9371810776238875213870) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443580645) (lf 1062965521677123622) (lf 16443580645) (lf 16443580645)) (node (lf 141304358887615) (lf 1062930883168108564) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 129204361715851) (lf 6442926108) (lf 129204361715851) (lf 129204361715851)) (node (lf 13893197963) (lf 139650862661696) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 1062977069569114216) (lf 16040943787) (lf 16040943787)) (node (lf 3260711) (lf 8560226089090658467876) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 1044926379994841126) (lf 1138821)) (node (lf 7315365937) (lf 1135017065582231580) (lf 7315365937) (lf 7315365937)) (node (lf 130306960662733) (lf 16643981408) (lf 130306960662733) (lf 130306960662733)) (node (lf 1135039063399416012) (lf 7231862342004387381256) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 13490266249) (lf 3195253) (lf 1071954575231434800) (lf 13490266249)) (node (lf 31339638579237) (lf 864777994169171998) (lf 31339638579237) (lf 31339638579237)) (node (lf 134705007206549) (lf 8855365006862502707272) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007157) (lf 7674584201973245181964) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283283) (lf 878307492533633076) (lf 140750105313336) (lf 117110136283283)) (node (lf 4362575901) (lf 7600923341861002149928) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 950362884998135822) (lf 6510321693) (lf 6510321693)) (node (lf 16980599019) (lf 6936741461720796839950) (lf 16980599019) (lf 16980599019))) (node (node (lf 10847144907794660253730) (lf 864783491727163420) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 8412670172896167502018) (lf 864790088797077556) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781927) (lf 14965735472) (lf 16577781927) (lf 16577781927)) (node (lf 1157564759124410560) (lf 765702099828031524) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 2483134469) (lf 3424585) (lf 801734195516145706) (lf 2483134469)) (node (lf 61027123601455) (lf 1117009263874179100) (lf 61027123601455) (lf 61027123601455)) (node (lf 100948774286038799349235726) (lf 1135017065582231610) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507191861423) (lf 74770549178376) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 9887797112474035109892) (lf 3441021) (lf 1071960072789655600) (lf 9887797112474035109892)) (node (lf 64325524299813) (lf 9298023791147809767454) (lf 64325524299813) (lf 64325524299813)) (node (lf 2023641) (lf 954876377143345230) (lf 2023641) (lf 2023641)) (node (lf 139104933028053) (lf 8560054939110678544396) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14496743572) (lf 13087014970) (lf 7674728343549600366652) (lf 14496743572)) (node (lf 35738356244527) (lf 1080956277062631464) (lf 35738356244527) (lf 35738356244527)) (node (lf 2089183) (lf 1004396186398179364) (lf 2089183) (lf 2089183)) (node (lf 139105067245757) (lf 6567779561946705330196) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 57727112241189) (lf 1116988373152940060) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120437257) (lf 7600959377255090946100) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835915977) (lf 116010422566962) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293449) (lf 936838887815643172) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617319431) (lf 3490133) (lf 1062942977796014122) (lf 2617319431)) (node (lf 131403384971407) (lf 7379454321087469649950) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750412361) (lf 9150485886046581620800) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913457) (lf 8707709954294892953608) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 13892837519) (lf 112163272884252) (lf 1062977062656868400) (lf 13892837519)) (node (lf 1098981675319574676) (lf 1080950779504492574) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8120967257) (lf 9372081028500401651824) (lf 8120967257) (lf 8120967257)) (node (lf 8523817079) (lf 801717703244398604) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302559) (lf 1135019269370642508) (lf 1153052359107919932) (lf 1302559)) (node (lf 139650863194270) (lf 864786790262194222) (lf 139650863194270) (lf 139650863194270)) (node (lf 1089999768121016514) (lf 1071972720797663268) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 9335178535360133824700) (lf 846758097833033748) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 57728185999369) (lf 13825064988) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035209) (lf 16107044922) (lf 128107132035209) (lf 128107132035209)) (node (lf 9150634525732254580904) (lf 1062972120223285308) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3490077) (lf 140748494667812) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205152082650513412) (lf 3178857) (lf 1153029268155433002) (lf 9740205152082650513412)) (node (lf 4362477609) (lf 7822230222052832739358) (lf 4362477609) (lf 4362477609)) (node (lf 14027432137) (lf 9298113881832055013440) (lf 14027432137) (lf 14027432137)) (node (lf 141303419347177) (lf 6272559594774731063308) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13959790728) (lf 1080971123556745246) (lf 1153024870645727282) (lf 13959790728)) (node (lf 94905178124558541550665754) (lf 8855247895680004816936) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056413) (lf 1004396184787566604) (lf 2056413) (lf 2056413)) (node (lf 141303956300009) (lf 1153024868095590412) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 303139) (lf 783713199668314140) (lf 1153052360450097232) (lf 303139)) (node (lf 17181450430) (lf 954858784957300782) (lf 17181450430) (lf 17181450430)) (node (lf 15906676933) (lf 122606955397162) (lf 15906676933) (lf 15906676933)) (node (lf 9445881521099734106334) (lf 8707709960891962720276) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15704875146) (lf 139646432919580) (lf 15704875146) (lf 15704875146)) (node (lf 59928820162629) (lf 138551887888456) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 1099008065611399276) (lf 1941613) (lf 1941613)) (node (lf 3457327) (lf 9003074047650059616292) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1204359) (lf 3375425) (lf 7010609516003201613862) (lf 1204359)) (node (lf 7315169293) (lf 112156629106716) (lf 7315169293) (lf 7315169293)) (node (lf 121509793800333) (lf 138554572243056) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574799) (lf 1153011673687425032) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 9597722763) (lf 3252619) (lf 104457765847088) (lf 9597722763)) (node (lf 33538661834773) (lf 86867861520414) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002018649834406036) (lf 1117002666804510792) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 66528305913909) (lf 1153011673955860492) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 117110136283269) (lf 1597498) (lf 1062977062656868408) (lf 117110136283269)) (node (lf 8389107765) (lf 7527172394363048755240) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 950349691261059092) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 846754799298215950) (lf 2072701) (lf 2072701))) (node (node (lf 127005338443943) (lf 92365419511836) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670172895966150788) (lf 954862082686664756) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642313) (lf 122608297689136) (lf 66528037642313) (lf 66528037642313)) (node (lf 3187075) (lf 7010528450110397169700) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3440973) (lf 882798990016774186) (lf 9463472261)) (node (lf 61026049810471) (lf 136347495694364) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967695) (lf 131948912312378) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773255855) (lf 1044909887320358920) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1171471) (lf 3383707) (lf 1044939574134423600) (lf 1171471)) (node (lf 103915996995749) (lf 8855337962174994251806) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728663) (lf 1135020364117311566) (lf 1728663) (lf 1728663)) (node (lf 136905641074869) (lf 1153014972490792972) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1269787) (lf 918841539252813888) (lf 1153029269363392572) (lf 1269787)) (node (lf 69823350956079) (lf 810743596881182766) (lf 69823350956079) (lf 69823350956079)) (node (lf 942183) (lf 116009483042852) (lf 942183) (lf 942183)) (node (lf 141304224719037) (lf 9002749779680795328532) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 31338833174537) (lf 98959939239964) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485877828) (lf 9150512901047276126260) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789388489) (lf 116011093688376) (lf 132506789388489) (lf 132506789388489)) (node (lf 3244301) (lf 1098968476816900132) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208302727) (lf 3490139) (lf 7231970447087142141994) (lf 11208302727)) (node (lf 131404458745999) (lf 9297915704756752678942) (lf 131404458745999) (lf 131404458745999)) (node (lf 62127843418185) (lf 918839883542921280) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722499121) (lf 8707745983091911983112) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 96217938911367) (lf 131954482479132) (lf 1071986461069115440) (lf 96217938911367)) (node (lf 35737953542185) (lf 9150666011339979096094) (lf 35737953542185) (lf 35737953542185)) (node (lf 1777877) (lf 122604673695752) (lf 1777877) (lf 1777877)) (node (lf 17114783987) (lf 846753699786588172) (lf 17114783987) (lf 17114783987))) (node (node (lf 105014032031887) (lf 1117009268907638868) (lf 9003074061943710777406) (lf 105014032031887)) (node (lf 4362592317) (lf 7379562416274619760686) (lf 4362592317) (lf 4362592317)) (node (lf 7047258181) (lf 116009617195046) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544902398014) (lf 1098959680723877908) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 128104447385737) (lf 16643981340) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560262138234951729288) (lf 109964048269376) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 140752455172156) (lf 7449976939) (lf 7449976939)) (node (lf 3178789) (lf 8707709969688055742500) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11342520455) (lf 3342697) (lf 8707908131370195288106) (lf 11342520455)) (node (lf 11216124835161333678120) (lf 9297969747952281223198) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 696403) (lf 1135012667535917120) (lf 696403) (lf 696403)) (node (lf 1153054011731837160) (lf 6936642381429482881036) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10403111059) (lf 13087604776) (lf 1153049059901898802) (lf 10403111059)) (node (lf 4362575931) (lf 113260972589096) (lf 4362575931) (lf 4362575931)) (node (lf 1826971) (lf 122604942196748) (lf 1826971) (lf 1826971)) (node (lf 9445854497302812360920) (lf 1153029266142167052) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1351717) (lf 864777994168942620) (lf 1153052362060709992) (lf 1351717)) (node (lf 1630403) (lf 1144009971320225838) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 1004406082405629994) (lf 15369543845) (lf 15369543845)) (node (lf 9408965512754617893054) (lf 8781695095570539806740) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3288686605) (lf 954868679756480540) (lf 3288686605) (lf 3288686605)) (node (lf 100344827939109294114947140) (lf 13690994764) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389501005) (lf 6272523563778688778248) (lf 8389501005) (lf 8389501005)) (node (lf 3162419) (lf 765703199339659302) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 8707709970787567370278) (lf 1597587)) (node (lf 26941189349415) (lf 954876376337989660) (lf 26941189349415) (lf 26941189349415)) (node (lf 8117504253868195217548) (lf 139654889193596) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110621361578709332567834670) (lf 8560036922513145774088) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10403045515) (lf 3449251) (lf 130849266139184) (lf 10403045515)) (node (lf 64324987412501) (lf 1144001175226892318) (lf 64324987412501) (lf 64324987412501)) (node (lf 729159) (lf 9372081006510169096264) (lf 729159) (lf 729159)) (node (lf 112434676543674628493180980) (lf 8707610877302113878028) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1302679) (lf 13826023502) (lf 140753326932024) (lf 1302679)) (node (lf 139101174472885) (lf 7600977385056530694184) (lf 139101174472885) (lf 139101174472885)) (node (lf 16980353237) (lf 116008409235476) (lf 16980353237) (lf 16980353237)) (node (lf 14020088513050675216444) (lf 7674692289463813898254) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 126455515512999) (lf 95661404307484) (lf 126455515512999) (lf 126455515512999)) (node (lf 15503794375) (lf 1135006070465839156) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487820840) (lf 129756532932656) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3293443) (lf 8781415881189735350308) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3408207) (lf 1071950177184907306) (lf 10000375941)) (node (lf 34637770711055) (lf 1135039055815114780) (lf 34637770711055) (lf 34637770711055)) (node (lf 8191291231262545068174) (lf 1135039055815114810) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372026984762365821102) (lf 846751500763332616) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 9961593105864873598982) (lf 107212987154460) (lf 936856480001851440) (lf 9961593105864873598982)) (node (lf 134702322573477) (lf 8855355976573503766558) (lf 134702322573477) (lf 134702322573477)) (node (lf 1630359) (lf 1144030862041153620) (lf 1630359) (lf 1630359)) (node (lf 134705544077493) (lf 855760899175481356) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671579283) (lf 1135014321366990912) (lf 9002947960054632546364) (lf 10671579283)) (node (lf 69823216705567) (lf 112161863598126) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990885) (lf 950363985986175012) (lf 1990885) (lf 1990885)) (node (lf 139104664527069) (lf 6567806583544469602324) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 26940786647049) (lf 1080962874132037660) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147973) (lf 1135006070466150452) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 127558314950712) (lf 128108474212521) (lf 128108474212521)) (node (lf 3195157) (lf 8707664933691781955620) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13355835527) (lf 3440993) (lf 8781496949281563050026) (lf 13355835527)) (node (lf 1071961176664260750) (lf 7084333437505344225310) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12396716473473078771784) (lf 7822347334334842257472) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 13577312605488242360368) (lf 9002947931467330224136) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 14026924173) (lf 878297595452440606) (lf 140753461166128) (lf 14026924173)) (node (lf 1405158271937314856) (lf 9372062969021915398174) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 761931) (lf 950373879711924232) (lf 761931) (lf 761931)) (node (lf 66528306077753) (lf 140746884055052) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 999903581552459918) (lf 136352529055840) (lf 1153051260133146692) (lf 999903581552459918)) (node (lf 35738222010417) (lf 864786792409727022) (lf 35738222010417) (lf 35738222010417)) (node (lf 7315693605) (lf 122606687027238) (lf 7315693605) (lf 7315693605)) (node (lf 141304358985967) (lf 8707664924895688933396) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 127554691580040) (lf 109955995090972) (lf 127554691580040) (lf 127554691580040)) (node (lf 5302231115) (lf 12885688384) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 1098994320306765886) (lf 15906726091) (lf 15906726091)) (node (lf 3326245) (lf 7674728330355460833316) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1122437) (lf 3342703) (lf 9003074050948594499626) (lf 1122437)) (node (lf 133602810945683) (lf 112160789856286) (lf 133602810945683) (lf 133602810945683)) (node (lf 1728659) (lf 9298276011418640646208) (lf 1728659) (lf 1728659)) (node (lf 1153054011597586640) (lf 1153002877862707212) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1220629) (lf 13087653934) (lf 1153055656971763762) (lf 1220629)) (node (lf 33539064504349) (lf 138549740404776) (lf 33539064504349) (lf 33539064504349)) (node (lf 2056395) (lf 1062965519932293132) (lf 2056395) (lf 2056395)) (node (lf 1153058410315186392) (lf 1153049057351761932) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 125906229469349) (lf 954849988058529820) (lf 1153055660998295662) (lf 125906229469349)) (node (lf 97926681079912863791333380) (lf 105565196386356) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 1044951123436044330) (lf 7449927719) (lf 7449927719)) (node (lf 141304358969585) (lf 1153051256911921172) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 7315218469) (lf 1135012667535654940) (lf 7315218469) (lf 7315218469)) (node (lf 100344827939109294114897932) (lf 131955220676686) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104127639757) (lf 8707493781512778776584) (lf 139104127639757) (lf 139104127639757)) (node (lf 3178809) (lf 855775192826642470) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 155655) (lf 3359035) (lf 801731996895559718) (lf 155655)) (node (lf 3288637453) (lf 109957605818396) (lf 3288637453) (lf 3288637453)) (node (lf 130305886871693) (lf 138552693194836) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167116) (lf 738665108900970504) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1384585) (lf 3482023) (lf 855781789896425520) (lf 1384585)) (node (lf 16241811602) (lf 136350046027806) (lf 16241811602) (lf 16241811602)) (node (lf 102762974726248130400632852) (lf 8855355999663247949896) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880243) (lf 6936714439023520940044) (lf 16577880243) (lf 16577880243))) (node (node (lf 10182981059645553156100) (lf 1135014320159031342) (lf 1062952873400696888) (lf 10182981059645553156100)) (node (lf 4362575925) (lf 92365419659304) (lf 4362575925) (lf 4362575925)) (node (lf 6510321749) (lf 116008006582286) (lf 6510321749) (lf 6510321749)) (node (lf 8523833403) (lf 1153055654421626892) (lf 8523833403) (lf 8523833403))) (node (node (lf 125356406513796) (lf 783718697226534940) (lf 125356406513796) (lf 125356406513796)) (node (lf 117111478853765) (lf 136351522422836) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577847527) (lf 116010422517808) (lf 16577847527) (lf 16577847527)) (node (lf 141304224686273) (lf 7674593222366639472676) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 1153035864956862502) (lf 2483101701)) (node (lf 26941189316623) (lf 1144027563506122780) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 1135012667535654970) (lf 1695823) (lf 1695823)) (node (lf 132507192058031) (lf 8560054936911655288840) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 936852081955274800) (lf 7453250302387237781643)) (node (lf 64325255864357) (lf 864777996316704798) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777875) (lf 1144026463994642508) (lf 1777875) (lf 1777875)) (node (lf 139104664576181) (lf 7010528436916257636364) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14563844233) (lf 16913031292) (lf 8707718990081450033212) (lf 14563844233)) (node (lf 16912982196) (lf 8855364989270316662824) (lf 16912982196) (lf 16912982196)) (node (lf 1040479) (lf 950350791846445092) (lf 1040479) (lf 1040479)) (node (lf 141304224768237) (lf 1153024868229808142) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 26940786663461) (lf 954858784151683100) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486430125394151096454) (lf 9150449850652492824628) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803303) (lf 134154579509296) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211529) (lf 846766893926055972) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221798021) (lf 3375445) (lf 9002812842170206535722) (lf 13221798021)) (node (lf 131403384971431) (lf 92369580261406) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535523156041) (lf 7822320312737077985344) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946257) (lf 7231970428395444469768) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11745222791) (lf 13086703644) (lf 1062963868517138480) (lf 11745222791)) (node (lf 134702322458773) (lf 954849988864278558) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385289) (lf 1135039055815114848) (lf 5973385289) (lf 5973385289)) (node (lf 9298262528114529304756) (lf 1071933684510490636) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 4093878285) (lf 112163273048140) (lf 8781713131959281877052) (lf 4093878285)) (node (lf 140200551768223) (lf 136351119769646) (lf 140200551768223) (lf 140200551768223)) (node (lf 1990891) (lf 1044957720103157796) (lf 1990891) (lf 1990891)) (node (lf 9445872513900345131196) (lf 9002776801278559600660) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 31339370061833) (lf 12885426204) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107668906181) (lf 13825065018) (lf 128107668906181) (lf 128107668906181)) (node (lf 9150666052579048063176) (lf 950367286131720252) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3391773) (lf 1044925280483213348) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188972292462395396) (lf 3195235) (lf 9002866885365735079978) (lf 1188972292462395396)) (node (lf 35737416622121) (lf 7084360459103108497438) (lf 35737416622121) (lf 35737416622121)) (node (lf 14027448521) (lf 9371873836529263165504) (lf 14027448521) (lf 14027448521)) (node (lf 141303419363561) (lf 639588116121894924) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 114358739894408) (lf 918841536971112478) (lf 140749434191922) (lf 114358739894408)) (node (lf 33539064487963) (lf 8855220874082240544808) (lf 33539064487963) (lf 33539064487963)) (node (lf 1827037) (lf 950349690724188172) (lf 1827037) (lf 1827037)) (node (lf 13872496542763149099064) (lf 8707709956493916209164) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 6510092319) (lf 1135043458626453624) (lf 1153049061915164752) (lf 6510092319)) (node (lf 141300197744829) (lf 918829987938271278) (lf 141300197744829) (lf 141300197744829)) (node (lf 15638241477) (lf 1098994318696153126) (lf 15638241477) (lf 15638241477)) (node (lf 140204578889919) (lf 1098959680723943444) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 11678343306) (lf 131948912001052) (lf 11678343306) (lf 11678343306)) (node (lf 8634004080183119200394) (lf 112163608428616) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 140753059340392) (lf 16846250155) (lf 16846250155)) (node (lf 3309863) (lf 8707800041680603316260) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3522875) (lf 1062940778772758566) (lf 1204357)) (node (lf 7315267597) (lf 1144024264971190300) (lf 7315267597) (lf 7315267597)) (node (lf 121510062301325) (lf 16912449632) (lf 121510062301325) (lf 121510062301325)) (node (lf 1135037413930598604) (lf 7674584199774221926408) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1138699) (lf 3277173) (lf 1098976173398310960) (lf 1138699)) (node (lf 31339638579221) (lf 900806791725006878) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 8855392028460266979400) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329415253) (lf 8560027917512914272268) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12147925125) (lf 107214464090164) (lf 1062953972912341048) (lf 12147925125)) (node (lf 8389140541) (lf 864783493874843688) (lf 8389140541) (lf 8389140541)) (node (lf 6241820749) (lf 950363984509779982) (lf 6241820749) (lf 6241820749)) (node (lf 17114816755) (lf 8707628892800135020558) (lf 17114816755) (lf 17114816755))) (node (node (lf 88859811084653856798556166) (lf 918826688060915740) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7822338331541218279556) (lf 900818886352912436) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 103359663538224) (lf 15503777959) (lf 15503777959)) (node (lf 1157564759124345024) (lf 6567806592340562624548) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 4630618117) (lf 3457353) (lf 93462246850602) (lf 4630618117)) (node (lf 61026184060943) (lf 1135023662652096540) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929465358) (lf 112156629106746) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773485231) (lf 846751500763267080) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13758472331) (lf 3506557) (lf 1098981670956531760) (lf 13758472331)) (node (lf 64325524299797) (lf 9371810767442782191646) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777815) (lf 8855392031758801862734) (lf 1777815) (lf 1777815)) (node (lf 139104933028021) (lf 8707628891700623392780) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118757323341960) (lf 136352529055802) (lf 8560172059089269456956) (lf 118757323341960)) (node (lf 35738356244511) (lf 98967723868206) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826975) (lf 116009482977316) (lf 1826975) (lf 1826975)) (node (lf 139105067180221) (lf 738671706507608084) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 31339370061863) (lf 1135002771930857500) (lf 31339370061863) (lf 31339370061863)) (node (lf 48933166948361) (lf 8855337974269622157364) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835915945) (lf 950362887414054962) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326217) (lf 1044925280483147812) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 1098971775351849002) (lf 2617368583)) (node (lf 105015105872015) (lf 756691605259616286) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434569) (lf 9298059838636526469184) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856716849) (lf 8781496930589865377800) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 13892968591) (lf 113262784528412) (lf 1071984262045827120) (lf 13892968591)) (node (lf 1098977826827436180) (lf 1116979577060327454) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901705) (lf 950349690455752712) (lf 8120901705) (lf 8120901705)) (node (lf 16712130803) (lf 8707664920497642422284) (lf 16712130803) (lf 16712130803))) (node (node (lf 4228112399) (lf 1144026468625399884) (lf 1153055657642852412) (lf 4228112399)) (node (lf 1144019871287591070) (lf 95663954542638) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1876069) (lf 1098994318561935396) (lf 1876069) (lf 1876069)) (node (lf 9445872510601273245884) (lf 1044916484390125588) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 92919941079177) (lf 14227767324) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 16643981370) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579047833768) (lf 1071972722408276028) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3522845) (lf 7231970443788607258660) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1188989886728839174) (lf 3211625) (lf 8560226092389193351210) (lf 1188989886728839174)) (node (lf 7583703081) (lf 810734800788160542) (lf 7583703081) (lf 7583703081)) (node (lf 16174948557) (lf 9371900858127027437632) (lf 16174948557) (lf 16174948557)) (node (lf 132507057856721) (lf 666609713886167052) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3422724115) (lf 1116999920575774750) (lf 8707718984583891894322) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 9150395800859894513704) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810587) (lf 116007872364556) (lf 1810587) (lf 1810587)) (node (lf 141303956283625) (lf 8707718963693170966540) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 319523) (lf 810734797835190300) (lf 8781713156148537688168) (lf 319523)) (node (lf 17181450428) (lf 1080959575597514798) (lf 17181450428) (lf 17181450428)) (node (lf 15906676901) (lf 950357389318963242) (lf 15906676901) (lf 15906676901)) (node (lf 9445881521099733975230) (lf 9002857866071852417044) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 128654538793098) (lf 900825483422728220) (lf 128654538793098) (lf 128654538793098)) (node (lf 44535388872717) (lf 139651399532616) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 140753327874156) (lf 68727060930637) (lf 68727060930637)) (node (lf 3178801) (lf 1153051257985663012) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 7231970444888118886438) (lf 1597575)) (node (lf 7315365901) (lf 1117004865827602460) (lf 7315365901) (lf 7315365901)) (node (lf 130305886822541) (lf 139654083887216) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574767) (lf 747672308155727880) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10403029131) (lf 3375481) (lf 114354578456624) (lf 10403029131)) (node (lf 64325524299827) (lf 1080950779504181278) (lf 64325524299827) (lf 64325524299827)) (node (lf 9002984002601856041108) (lf 1135017065582428232) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329169461) (lf 747674507178983436) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087049461892) (lf 13087801408) (lf 1071984262045827128) (lf 954862087049461892)) (node (lf 68723570810909) (lf 900812290893873192) (lf 68723570810909) (lf 68723570810909)) (node (lf 6241755165) (lf 1004392886789505044) (lf 6241755165) (lf 6241755165)) (node (lf 68727329366077) (lf 936826793187803150) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 127004935774343) (lf 1080956277062172700) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630279) (lf 98962489425972) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 116011630624816) (lf 66528037642281) (lf 66528037642281)) (node (lf 3219847) (lf 7674611236765148987428) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3457357) (lf 936842186350526506) (lf 10000343173)) (node (lf 34637770743823) (lf 138546787385372) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405532717199) (lf 136347495694394) (lf 131405532717199) (lf 131405532717199)) (node (lf 9372026984762366017742) (lf 1062924286098276360) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 43433863667727) (lf 3408255) (lf 1062953972912341040) (lf 43433863667727)) (node (lf 103915996995733) (lf 9150485867354883948574) (lf 103915996995733) (lf 103915996995733)) (node (lf 2023647) (lf 1144027563506270286) (lf 2023647) (lf 2023647)) (node (lf 139104664461525) (lf 801717702841729036) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 2080612379) (lf 954870336271843392) (lf 8560226102284798001212) (lf 2080612379)) (node (lf 69823350956063) (lf 11677417518) (lf 69823350956063) (lf 69823350956063)) (node (lf 106994141370981130044981282) (lf 122606552809508) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224653533) (lf 1153011674492731412) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 57728185999399) (lf 864790088797028380) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135164195684672269221896) (lf 9150539922645040398388) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388457) (lf 122608163455032) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162383) (lf 140748494602276) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 7674692304856976687146) (lf 13355786375)) (node (lf 855780147877691534) (lf 6641611579735509680158) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62128917192781) (lf 8855355995265201438784) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 8560226073697495678984) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 113811198828687) (lf 136352529055772) (lf 1099008059235991600) (lf 113811198828687)) (node (lf 66524816023605) (lf 9298239963929923944478) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711885001) (lf 116007603994632) (lf 16711885001) (lf 16711885001)) (node (lf 17114783975) (lf 855760899175546892) (lf 17114783975) (lf 17114783975))) (node (node (lf 105014031999119) (lf 1135023667417153620) (lf 9003083069142965534782) (lf 105014031999119)) (node (lf 35738356228145) (lf 7527136368864564609070) (lf 35738356228145) (lf 35738356228145)) (node (lf 7047258149) (lf 122606686961702) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544365527102) (lf 140747420860436) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 92919873962120) (lf 16912449564) (lf 92919873962120) (lf 92919873962120)) (node (lf 8560262142083443769480) (lf 112163071557696) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960491) (lf 1044951124778221630) (lf 7449960491) (lf 7449960491)) (node (lf 3195173) (lf 9002857874867945439268) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13490004103) (lf 3178861) (lf 8781695107665167712298) (lf 13490004103)) (node (lf 1466419) (lf 10603675678) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 1144019866924875840) (lf 1745107) (lf 1745107)) (node (lf 1085498367919587536) (lf 8559955859918876213260) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013723795) (lf 878307491728326696) (lf 8781713126461723738162) (lf 12013723795)) (node (lf 35738222026781) (lf 11275075624) (lf 35738222026781) (lf 35738222026781)) (node (lf 1728715) (lf 950362884863918092) (lf 1728715) (lf 1728715)) (node (lf 1153058410315284712) (lf 8707800028486463782924) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 3557105701) (lf 900806791724777500) (lf 1153055660595642472) (lf 3557105701)) (node (lf 1663171) (lf 9298239972726016966702) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 950363986388828202) (lf 1892455) (lf 1892455)) (node (lf 141304359002361) (lf 1153049057888632852) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 7315267627) (lf 105559559241756) (lf 7315267627) (lf 7315267627)) (node (lf 100344237589254090412032012) (lf 138552156323916) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016824881924623630630988) (lf 630578717843881992) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3195187) (lf 6936741474914936373286) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 873778601320824964) (lf 3195205) (lf 8781496947082539794470) (lf 873778601320824964)) (node (lf 34637904994347) (lf 113256140750876) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707800064226900869260) (lf 900825483422728250) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110620845065368920025317422) (lf 765686706665242632) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11476787339) (lf 3473785) (lf 134148203675696) (lf 11476787339)) (node (lf 33538930286629) (lf 7379562407478526738462) (lf 33538930286629) (lf 33538930286629)) (node (lf 974937) (lf 927853679867445324) (lf 974937) (lf 974937)) (node (lf 139104933028083) (lf 765688905688498188) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1237127) (lf 14228676692) (lf 140753863868472) (lf 1237127)) (node (lf 12886450356) (lf 7822338313941447966760) (lf 12886450356) (lf 12886450356)) (node (lf 16980353229) (lf 116008409301012) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050138345532) (lf 8560136005003482988558) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1035923583082487942) (lf 864786790262095900) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13490512007) (lf 1144013269854797876) (lf 13490512007) (lf 13490512007)) (node (lf 108807456308923179341512744) (lf 129749620613168) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3318163) (lf 9002776810074652622884) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3457359) (lf 1098971775351783466) (lf 11074117765)) (node (lf 61026049777679) (lf 1144046255204073500) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125297806) (lf 1135043453861691450) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9372026984762097385646) (lf 936823494652919816) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 10671480971) (lf 107213658325020) (lf 1044942872669356080) (lf 10671480971)) (node (lf 134702322573461) (lf 9371864810638310735902) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023575) (lf 9150666041026793046100) (lf 2023575) (lf 2023575)) (node (lf 9298276040563618513108) (lf 882782497342357516) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10671579275) (lf 109964249792584) (lf 1153035866433257532) (lf 10671579275)) (node (lf 69823216607263) (lf 113261375242286) (lf 69823216607263) (lf 69823216607263)) (node (lf 1876163) (lf 1004407181514620964) (lf 1876163) (lf 1876163)) (node (lf 139104664527037) (lf 765693304271880212) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 57727649128485) (lf 1116991671687872540) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455614601) (lf 9150666023434607001652) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803273) (lf 129756532932664) (lf 136905372803273) (lf 136905372803273)) (node (lf 3227925) (lf 9002812838871671652388) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11208417415) (lf 3473761) (lf 9002857878166480322602) (lf 11208417415)) (node (lf 1071961176664227982) (lf 783713203023888414) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912858317001) (lf 927847082797678656) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312604388730732592) (lf 1153035862943596552) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14026924169) (lf 13087522846) (lf 140753863868464) (lf 14026924169)) (node (lf 11511308769138242388008) (lf 9372080983420424912926) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1007709) (lf 1004417075240370184) (lf 1007709) (lf 1007709)) (node (lf 13872496543863466164312) (lf 7010609501709550452748) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 999903581552427150) (lf 138551552344160) (lf 1153052359644790852) (lf 999903581552427150)) (node (lf 4362575929) (lf 8855301942174068244526) (lf 4362575929) (lf 4362575929)) (node (lf 7852564549) (lf 950362886608748582) (lf 7852564549) (lf 7852564549)) (node (lf 141304358985919) (lf 9002812830075578630164) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 127554691563656) (lf 112155286781980) (lf 127554691563656) (lf 127554691563656)) (node (lf 13893214411) (lf 131954281152576) (lf 13893214411) (lf 13893214411)) (node (lf 15906726059) (lf 140751649882174) (lf 15906726059) (lf 15906726059)) (node (lf 3162407) (lf 8560172045895129923620) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11342520453) (lf 3375473) (lf 1153051258388316202) (lf 11342520453)) (node (lf 12081062034) (lf 113260301500446) (lf 12081062034) (lf 12081062034)) (node (lf 1744981) (lf 9372062987713613070400) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 6272631652368769122316) (lf 7852679219) (lf 7852679219))) (node (node (lf 46732801187861) (lf 878307492130979886) (lf 855787287454646328) (lf 46732801187861)) (node (lf 68723570860085) (lf 139649252048936) (lf 68723570860085) (lf 68723570860085)) (node (lf 1663131) (lf 1098994316951322636) (lf 1663131) (lf 1663131)) (node (lf 1153058410180968664) (lf 8781713105571002810380) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 98967322140804) (lf 86867861291036) (lf 98967322140804) (lf 98967322140804)) (node (lf 97926681115941660810297348) (lf 113261777895476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 1062965521945559082) (lf 16040927463) (lf 16040927463)) (node (lf 141304358969537) (lf 1153055654958497812) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 4093992973) (lf 1144019866924613660) (lf 4093992973) (lf 4093992973)) (node (lf 130306155323595) (lf 138552290541646) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104396091621) (lf 6936615357632695353352) (lf 139104396091621) (lf 139104396091621)) (node (lf 3211577) (lf 936839987327270950) (lf 3211577) (lf 3211577)))))))
set_option maxRecDepth 524288 in
private def p34570 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x135c2df86fc90934874424522f90b248b645a88b2a457147c301874aa4530e6c1eb5227915622a2912c8ad2446121a415c84b0e3a227445643bb87762124455882aa437136c90d5223913a212a910c5270e0648343aa921f9152487645588b6a437047409652198afe1db28ced19d1151485e368852d0b4e153438886210ed9485623b86b1234e1532909c69f0d5615323e3c8ab0f8d484643088631141483e45a8814a41b1c0c38e520b916a1f12904c6d1240f1ad426986f8a40b04fc0ad52038a360e0c249520181321f7e123863e8b1f01ac3ef88a30f4916362c7858d098138062c78e00a3ff01540cf51fd807a02ca8f2c5630b91476e2b285c8a3b3158c3054003800638ca8c3c585230d46fe39f856b0c1d46e60518502a31f136c097518780b6068a72fc4bf025d39762b886c080b3016426042bf81e60afc8e04e5b89ae171437d4e598a06461420280b2904b215c4124e578166383e20384190a050e7e1ce83d686ff0e7c00f410386e212041bf40038006383c10381f10412040a729c4d1098138fe2b285ca9c7719842e54e0180c206826fdc6850501224e12881a28f432e5c0b289b48dff1e8444946f78dee12b437f4871912a21c266fc5d90c1133762c5805b231d1ece45287b29123151c14248778a3e1d223fac5e503d11efe122805b03d615040d146118bbe1e6a13cc16f04f115662b78608800738cc001856f1cb207dc712853b041e37ec082c09903d9000e71980031c92082c0f9820d020737ec7128e59004302643e140058c9a1672001ce330f2e38040818003000a00840158031030e37ec72985591cb207dc0828e248ab3105c30841058586397415a8e3b0cfe22440d291bf1c66026405983e9082e041472c41038f2e380471981031cb2083c0fb8dfb1c4a00fc04c81870ab202ca3cac5e70a0515661f482b51c7603bc1618e5d0cfe05cc72c8099112206948df8e33020b07b42e985e5230e079c10d810504ea1e543f741058cfe05cc2ac8353064a1c542fb879510ed040e3cb8e01237e04146fd803f030e0b0c15a8e5d1c761fd430883e9082e394c08187be8c231e5c700803f030e0b0c72e87f519ba337c05986110e861cbc8c246118586397415a8e3b0cfe38fc44881a5237e38cc308860f0bb2396c72f8e5703ba154c36e869b23722234452886e9cbf19b472f51d1a3b609d23fac47f0902394c1cac373082e0e523dfc3710abe12041c041058f2e380471981f51c4a177c0828e5d058647940f6479780860b040c341058d1a38cc0fa8e250bbe464c44881a5237e337466f80fd23b2061c15a8e3b1c7e03bc34e8e530fea0fa420181ed0e5e023c3048643028602b408287b323a21e5c1d485c310de395c36e85a2820b041405687bf112a1ed23fac373072a183c8ea851d09a21252201c4130806140a3cac7950fea09ea34ec0ef0cfe0dc42af848102060e041f480ab0c1e1c5434e51d99c6607d43cd8e24912338cc4488183001a00fc6fd81f5041e47647124891a38a394c1b891bf1c66153c2b785731cb2397410781f7041a37ec7128e49007e47cc04c82c1056a380471d80b3090200c41f4810307011e7e45187f48e9f1d941a5469d8d3a04143cf88908e8f1d1c276874ea3f70dcc1ca51f980c21302447c57f0b95208e411887b111d47de2b791f58bbe060c3cdc00d03d9040e07788230f361f0408151f3807e05fa8f8c05b033d47be00981a0a3db005408b51eb8a6e1f844528866a3d3228c3ef47e3808e15d40c247998f321f8a435c5370f4221aa8f3c03f030d4796719800d0132061c6fd856f041e39628dfd1bf1c7638fc144828f0522380472e91e3808647862b9818688730dd402e84390b120e9a8efc5db0bba140a8dfd1bf1c020a248eec0f304fd476e3ef88a30fdd46fe14491bea3b31f0c72c47f98f361fe28ebc7f511461ff28eac373008e15d41c851d38eca1e428e8c47f0902394c8e7c373008e15d41c947c38bbe07b23cfc79f0f8547363f087f7914a1fda1ecc173036e0f64003827a884b1094275841ea3970f8c21051c989b20f5a8e3c7b51043225441051c5808e15d40c151c38bd202940f651c18d0a0a128dfce3f051e0aa471d8e5d237b15cc34282852377003c0c351b983a20b0c72b8e5d0c9a154c2bc859c8c1b183429d86108fa322d43e851b78afe171a8dac5670b8d46ce2b687449ccb39941d89160a2fb45f48bb51b1809a15ec0c7517da2f619148be51af83ba075c2b485c6a35b1a142b286be9ccb390c36e8e6494a7027c528c5df03dd29365288a4d156e165c55a482f910e20ba528d1ad14a6165452851ad8b32166c56a45d18ce6173e2e885390b9d46662959198878f091c8d543bd878e0ef426051ab8bca18ea8d4c13f003d0f662bd819087a70f6425583d2a34f178c2f08502a34b136409751a389b204c28d0c85b0b4b22ac42445a38b4a14cc2d1519f827e029a8cec8ab10b521061ee83f68ecf14b426087670a051e8e3d18840a33714ac1cd83df08be10f28ccc39b0881465e1ef841aa32b385c71681b71c6918fe2f281ee8c7b18fc2a0863c8267136c0984129826612bc0945193814607b28c8c121027a05828c7c253034546362b285c6a31717f4302854ca3130c3417a89e4a30f396c72c86491c65461604b809b0a05460e29d91818086061a8bfc0f30505) (ReplayFast.packedGroup 6 0x13fc221531f8696057a8d8c4d70b8a46c41ea46c9873210ba361c6c90a7a1b0a98ec3dd08594c6e2838691263314c48d08486a62f048407d52fd8b16068a174c2e910a14bd62b38390a5df146438283050e394bb604c80b2a5ab17940f652d3808e15d40c352698e121db2919d2fd0ed9485e1ee842aa42b17141eb91b189761bea45ac3df087922ae1ff8502914b17141e948a3806e00ec249489d80ae130244dc389248520c6021849687eb0fd4215883b1061107e291841e8d3b0a4434e48958d424852446c77d25d9221e26a923290fb136c977487ba5a64b5243cc77d242d218e15792f4903b14ac9344757837246c20c5c16f031509ee0b9827a831f05bc0c7418d82de06321bec37106f90e061b88380885b1494216448788ea121a241c475090514c629185308eab149c3aa41518a5205423a9c5270ead10c62938752885f1494218442b8a4a10aa0bcc525085d05b60b68178901f207440747fb903a1fea272c86309c91f3643187cc8f5322543d44855914a215243ac8a51119207e452881e8f7b22943de47d7914a1f5a434c8a510f120de443883690cf227444d48539156214a419c8ab10651fae45587ea90a322d44284807916a201a409c81310f9215e4098874908b204c42248279026209a421c85710851eee42b87ba8f5b215c3d6480190f620023e0c87b0f81219645188648f6f228c3db453790d214da432c8650a6d2156433853689cb2154272485190a21392429c85309c94c562bd819182de0642937c52324dd4c4e0f4854703ce4c4600c82848923134428d8490a61f04740ad47598a4e1d6290cc52d24314b7626c92dca40b14bc90251bd857a46f21e3c58b078d0e361b9838c87270dcc1c9468b88f61a2a07dc47d01f5126623b8498892711dc249449788ee125a1f3c37707cd0e3e1b9838e87230dcc1c8443d8a5610f21d3c375074d10fe295843e887714ac21d44418a561102221c52b08851dd629687748edb14b43b647718a5a1dc20afc52f02bd0566297815882b714bc0ad476f8a5a1dba3b9c52d0ee54a9e38492a6a4a71b5492951918a5e4642954c11b0255499637c86f725521b3c932530d8e221c3c312921724761bda0b0c52f02c14c2e1bd83b6a6130e6c23383d6a60f0f7c2105305a44a007a0aec52f02b94c0e3988424a60311b41e852ff8a86172290cc6d724314bf635b86a524714bee2fc927ca5f316042e652f7897e04b297ac2a905623f0a919c12d0262042c94252258a5e48ca426c4811b4d212e34b92249073022441ac11d2345121626384750a3217bc1bd8839090a21344258863113a22bc41a871f028e0ff241cc519028a050c38f83fd115e218c41c522588ea146418b9224a5e74adc45752f18ad2172a912c71d01fe4892977c6d125db1be437e86a3242d4bae05f80c5003d226644c86dea5d3113496552e788b21972972d20f06c94b8e386870b0a994b86231841aa5bf13bc280874c905b227441647cf903a1f3a96ec11d011204aa957c709068e4aba96dc6a70d7248e2459c8b50a4e22cc3aa521d8d5e1be2404d21d10114b6635786f6a5af047429780cb01d60564039807d027a46a296ac52d0c521db43b884bb0692033c934524d8a5e0e6c233924c892b135424a52d38a5e18a4066876d097649a2414c83b10514b46058801ea59f11d424252cd87ba0fea965c39907714b2637e858309814b1e3bb92c58da21be23cec2cb257a0b32004c00910ae1e7224ac6bb09294b0e2b1854ca583022423880eaa57f11d407e8486a57b010c0c152bb89b2022407680eb012a02cc020803d07a24ae625e812aa56f218c426483b916a20ea95ac5270d9a185c32e8759245a21fa959c6f524a6485a957c52d255d4ac623a84c901fe1a542898486892311dc248520388ee480a957c7790c561dc2442c88711094ab625784bf0df14aae28f86030e894aa636985a70de94a9e29687770da21dba24ac4770a3a1252951c11d0a5e0564098812d017e4a8a8cad001039a4652952c51f0e954a8e084928488cb11948cc52a191721fb644387eca53f11dc24a46e3a50e1b8a08ac115021a007a94ec51d0e994a6e1ef8502a5331a942a652978f9a218c45752958e0a1a4c949c2ff0e394a4693386dea51f1354096528d88ea1a44243528b818e03aa944c08923454a1e2d28898a50b01f4039801ea5071e1c1b752218d9a4882940c8ab101149fe317927d8daa1b5c2a6527b917220fe443883ea4f3180c2378420a4ef1aec28e8748a4eb0c741b752738c2a196224ac113092949c626785950dc948d6293833f246949be26584590a6149b62c285caa4d7461400f526988d21102933c4a5077149962d9854d0bf21c343a252638ad20602905d20b1165107e23a84c50a6212142228379083d4986067919aa4bf042400f525d8112172a92dc5010e91496636986cf0a9922a645588a90e3d483e90788b2a4af14b41a2876f0a02056a92ac7110e1e1532929c47b0e1e1a2a928c5630b95493e11d90aca49b033421e524b88ee146c24a524988ee1252248c3830921491e23183df083949162b18608a48711dc248486190c62182920c5d90cc2476291fc52d068e18ac3b952178b66485a71dc57f0ac638ea91ec62f0c66153291dc6a30d66153291cc6210c4a153291bc4db025948d630b8756a46704fc05f8158a463)) (q (ReplayFast.packedGroup 6 0x380e70b81bf0366072c7014e17a91207140d68e16a913522470354ab9f6e08447654f999f3241647e981f121513e66a5581f3040a3e62a55cfaf03f240e29e6c5e527993a3e7478fd31dca081c8544e8fa9563b0c1028e8ea95708441058faea953147c302874aa94f0b4c0798286a92b529ca4a8ea503fa3a1aa4ac2032929529e7738fd503f6416aa52d4a503fe08447cd54a59d5e07e474854a3835a06cc7d354a18cc24792a4fc01b002202ca49fc95d0b2a24faa4ec039293715bc0c154998ae60602159c1770565525e7e88ee3040e429aa4ac2151f25524e2f28104a367443ca208ed6a123091c3fa4f57a1224284148828f051a437c7ab91e31f6d1fee28e86b72366490a159d2b101fe213c3fd82b2a90f078ca4354919f3e3fb40fb8fb4a91f3a4c7f6820f1f6952367db8e95041e3fbaa45d1930a054f9e13290328dcb4f9c3724b35966a078c5cb548983723e02a43c2611f1952160b289d4a90705944e94f8f9f1e520c84581f11f79520e0fb81fd1f45520600c81169f1f411481682091f1d51fe3bd836ca8fb51f4a3f8fbf05523cb2a3fc2a7054a3d7aa3ed0e51eb20ac47dc50f5a1ce43f436e90f4a8f751ec74181f11d6d51ee0fd81f51f4551e6750902d040e3e3aa3bc56f030151d601e8116a8e7145c055814aa8e3160436c546f808a007aa36c51d0bfe1adc3a2546b8a1214c2a34c345288d519e28484570a61519628484530a61518e0218498a8c3010c0238492a8bf15142a4863aa8bb068c36b858b0ee948ce3a592330e91516e2d586270cf5516623885c307ad515e23891d4824712f4091843d28ab0f9400f520389a2480aa29c5dd07cd514626883d6a89f15042e3544d807a01042495447a856511a919c70925f648caa25c56303b551260c98256a88f4bac8d4d42b02be057409191a8a88b49f43b940c78182031c00f544380fe01d400f5441807e4fa2a1fc7050e3950f620b80eca877495493fc76f24fe1dc2995c37b0a0e2104419932aa8731c1c459543789fa106aa1ac4af097a0f52a19c41b09fa4aaaa18c3a3019210f2a17c2091f2950b62a386c4a807022ca01542b827a04840ad542988e203b2a13c01f262f04f498b54258b3e508e03594218f5a21ca99bc471266d507e09e8502a83b0f740bc532782464c9aa09c0cb02b9121622a84849eef504c7bb541b8d9a2762a0cc341282f032c0af54158682057aa09c1452289504638285ef0e3d503e2a3860aa81b1394457540b8e221dd2a04cec903f640faa03c24d03cd50162fa871ea807170c23883d2a8031b3460e53fba7f6500ca00903104223a7aa01c1f1040e0814752540183f207ec75d53fba7f63e9c74081ff1f194fee9fd8e7f04163e4a9ffc1f10412081482d53fd83f207f485553fb83ea07cc74353f983e2081c75953f7a15e3b240ff903ea7eb4fd419f833b14ed4fd652c833d166d4fce2ca92b4a7e3033c075522fa45e14c29f7c5830b0213029f6c507090d4a1e9438486a7ab15949ea53eb83f2081482048b3916614c29f4c56f030d37ce297852d06a137be6f787171be54836979920ca7cf484429853e58d9a30429f1c00d03d54f8635c8746a32f180c8cb48b3916621629efc7cd10194f7628f860308354f6e9b3842ea61b1b443b7930d0ee54f662c281a2a7af11bc07347bf813e1efa9eac5630e8d4f4e06b8442a7a31c0c42545598bbe15629e7c70706761d529e6c09903d54f2e1bb8502a79315cc35f53c78c5210ea949c69725254f162bf9254a78715fc2b2854ca6b30cec9ac53c1813e07aa9dfc5b10b7a15329dec19303ad4eee2b593b98bb215329dbc3430edd4ed63bf92c4a5271c1494953b38b8a1bf29d8c1bd21414ebe86184811ead4eb692492430e8a04449d5c56d07214ea605a8158a74f0e9c26053a5914e1c629d1d2870dbd4e863828850a73f150c36048b185da203e40788b0a73b12ec1eb539b873610ea9ccd225110d4e5e27083faa35709348d55395811204a297dc5ff25f54e4e1ee88509cbf12b472f53918c0611bc33e538f80820e3a9c6c4ff08414e2e2e092d8a71301049c3c57107254e1626d85c10df94e0e04381dea65b141c262845306f64cb29c0c0c9003d4dfe2e086f6a6fb0e4c2b68420a4cb1e0c93240d181a2035400f519788c2465a3ffc7bd0ffd4a462cd9290a6f71df436886fc911b1b444465379a432172a9bbc08702514dd63bb870926e71b443b65371810e04c295cc4ab25714dbe05a842ea6db16ec2a6536b8aea47ea8d6c2c9235a0b4a9b4c4bf02614d9e41f885ea6cb047409853638bb2182a9b0c3790d1a490a1fbc37907ed0eee1bd850f07764b3a371c6e3090d4d7e0208390a4f710ac93d8430a6bb13f421153578d9a4d5a9add2e30a054afe34692bea6b3185c3a953578c2a10c29aac03b006a10929a9d18b07c2106a9a8c4e108614d3e45b922725dd4d36381934b8d9a10c29a4c5430d7d4d1e38393458d9a1d5221bd1a7086e0f9a9a1c39b08794d069718748a67f0f8c20e533d873210b299dc03b071d4ce62b58608a66f022c2e180ed01d60f4c0209335812a02ca981c49107064c0a999c04101654cc68d08482a65f057425f85010ee94c66283869526314a9e1a392a6a65b4b3c2d2932b90b614c2994c42b0cb21e8e3d18888a64f048400f53258d9a4c8e3818754a643) (q (ReplayFast.packedGroup 6 0x152431b88d312b625844968951128e0c0430a80ab1dd14ad61b98011003a14fc0c3811703ae1474921824f0e6a0da2833d54d2aa214fc47c937703be555c49f95590ef615242a290670656556c31c92b512b624144b0861704ca433a95ac1651182235446b88cb11b6116413292b4927f24fc0b294af11ad24fe49f895aaab723e429f906703be4ddc3cb95590ef6555caa881dd2a9a0ddc1ba8251049e110caaf895b127e556aaafc1651189557628388b2aab7234c4ad8961125a2544180861522855566008853f24ea061aaabc797250523e6aa680110a8a14fc00b88bf11f21e1c93a81852aa617340d08e02aaa711c4a9e48f99242005c2a2954d034214fc2e4955102ca235446b94af2aa522fe47c8165117d554e45f955304de22faaaac707118d554e84c8e35036a4002aa8c37306ea13641ea554fa86a468aaa6c14d0f0a0dbc26d878506e6533c008801d00360504aa6831d022e04b2aa6c37708f212e425f86f90e5a1d04281554b8022006c05993dd88de4f72aa4c175292a084ca525547851a5516aa1904d041240baaa1c1f103fa426aaa0c7cf029554fe26a8492a7bb0dcc1bb93dcaa7b0dcc1ba953b811213641e8553788d254daa9cceb91db207dc751553786ee0dd49e3553582ca23caa99c4d309254ece26b93b2aa631abc26d92c6aa5f099481d552d81860f9421e55018efa4dcaa56c4c50a61380e70194ac891f123c1c9536d8b5e4db2391c57f0bc2153238dc71b09be1c8aa7cc5f10cb54c6e266931aa80f027ca034defaa3636840108db79b6e37bc6ba82051a5937be0f995009b6f364c69881f91ad936866db8def040a084c6d04def9a6208346a54d3b848634a21cac0410ada0e52527ca4f2a3634ec6c98d3103f2084c6b680211b4134ee527951b1bde34ec0f9820d1a5a00846a54def949e546c10281f11b6e00846ba4dab8c4e188c2a64b1388124752527d52d149e12e42548b132a5e060a589c4f309ce15bc2b9856929f21d246f78dab162554be021812c920f241c2a6552d897212a49b84d3f83ce07a40068d3eaa570264528552981c219da3abc16f0ead549e0f68549003d54060f88d3a9b6f37346c982091a75293e5278db69abb00fca4d4d3f8a76060a527d5011aba0b04a938d3f097212a40988087149d549e1a9852d0a5e0d326cac09903cd34fe69f8d94aa4b15a4a91c03f030554866c6820f1b81547e2c2819caa3b177c12481e8aa37546c6788cf9040a33a2a8dd51b1a62082c69d551b840e08446c94dbd858a1be26d5cdbd1b552bb605584cf15d954662b481d52a1953e627984b70a5a139c254874d29f1543601c818283a7074ca8655178fb654563d68066aa27150430555118b0a37626f4c58b0341376633691e49b8b059454c4dbd9b8a07246f44d5d897212a40964cd59aba33526dcc93911c7238c0b288c89a7f36e40dd8d3e9ac737646ca4d5d9ac635740d98dbc9ac706bc0e48d629bb336e40e48dd8aa1f15140cc801ea9d716140d04db79b6e0d84a754db79b260d8c6db4d57954a0dec54f4d37867a2f0a694cd291b1a34c40d48d569a5334dc69481bb1ab934de0d781a71a6d54362c2950b80aa0682a83cb5d02ca29726ccc58b0339336602d819a99ab355c6cc81b71b1930a619f8c2899a308b46688cd919aa3632668c22d034a34c469b81af038e34a4a838cd099b306940d381bb037a3574a838cd899ab06a40e081a5045a355ca838cd4aa1301540cd550780aa54162c2819e9bdf37bc6ea42e98096019a173c2e705d153f62658c46949f14bca7e8a4eaa0314bca809503866e0cc453b55018a5a14bc5e9832f151553fe0b28a4a949f25ac0b48a4ea9fb058c0b38994a9f72aac0b28c72a9cf0134a7354f98df61e32a7bc58b033d53d60268190a9e71934a78c5790b3d53be02d824f01b153b6027823f29cd53ae1af8d8ca9d30cf452354e78afa063aa72ca4b02ca2c3aa71c6fd0df2169c91d51578f521fc286dc8570fd129265248165131542062c591f0845b08b46de8d8d037e34da833c08703be4ddc3cb83689a8f136c37e423985420a947eb422d845a36640e18d30845b06ec0e48d46843f087c85d903f0472436a10fc21f22ae088c833421f843e08b484054e1837e071471654df813e09140f551c7805e0df48e380aca9bb0f148ea54db904e1eba7acd4db1eb20aac7dc54db852a0a4c79754138682504aa6cc61b0ea5517e1cc844d08594ede25f876d0ede224e2c5889299431524a2f93b70c6d32366468c87089a3282a6bc2a5051e3e8aa6ad4d5054a0a3c7de54d59f920a648714c8388ae320aa69c44b089e3212641c45108b2320a646c44908a63232a68c5d90c0d533e269851d0d5a490a069c0d3233d4d6e28f935aa99b0f242b3803b0725532e265844d0a615326078809d003d531e26594c58a1614c29acc70726b1517602d945ca987114430a94c10862127c252853126ce10aaa60c8b9117620fc430842b093a14c2a5fc4d500fa044409554bd8996116445954bb9d763e9c10a90aaa97319fc13c54b78076159c1e48390a96b177ca59c56f0c152c5e2cb8595162d52c601f80b2a95f23542ca88caa95b52b47e38f89036a3842a56d4ad0352070470e54ad9c8206ac8065489910a217a995c51d0a3e47ea70bc56d0ae21d1a576c45326552bae576859515d5) (ReplayFast.packedGroup 6 0x1a9c91e400980121f9aafac3a50b2146662339198a42f57d43d2485187ba20ec42884a1242d5896076843501c54e7e29c939eac47442c1558fca9eb33d647e190e105323d8ab10c1a30742162c221561f8b160772b0ec58d0341586e2a2854b0db25672b0cc53f0a8a171ab0bd3ef0b8d461e0eb918703bd22862a283750a920ddc45046e389921b8aa14c089285158561e283c303be4dae023936a871b0e3c1c691d50076159c0ef56138cca1db270bce170719584629d85410b91583e0218184ac1b119c9f8560b80864fa2a53d4a70595582629d853d0e25581e143853d072158161d184c0ac07066c0ce805f0b19580605281eea81f14f4a0755ffa386140a9dec2051fdd0ff603a93bc87f30fe426e83fcabfb48b49a255fb97960cf460855f983be075c2c2918cabef190c2cb8aeaa5eb0f0c97a528d89924a32afad1e9031557ce2b78184abe31a0c38955ef8a76151c36047198e061c62af6c53b0a8e1afa88cd09b222a193488c45718ae201048fd53a5851a3d72294c7050a524e9238cc719264957ae2548502abd314b48e180990a061c440f655bb8d0a56ea9d0c56b0ada1262294c5292741579e2ef81e8abcb1124a35538181864e02af1c78106d957862b98184abbf577c19e833f169d577e61d833916e95776234843eabb715ac35f55d9a0c241041028fa0abaf1c243a555d58c5a033c21f55d3813e097aae8c1e32081573e1309040ab9b133428486952661572e0f19060ab931a443498b80ab8f0cec45955c38e0a570aad0d5a120e9571619e9346ab870c0ca0255c188923182adfc6cd182d56f61cd952ca663114c1bd93310a6156ee2b986c0a8175344a058606ab73114c459542d8a7650b2adbc34328fd56d617d95b383c60bbaad8c5730e9956be451812a903309ac196861906ca19744428818aadb0cbc5e95503aa0655b454e55ad8c3250743d1865aa83b1864a0e55ab90fe220491688330eaa4e5e26f9396ab5316ac2db9254ab4f3ec49fe903aab4b1b345f255a3ab461a4c3488ba0ab472ea434a8c6cab43413436e907cab3f07b429d8186ab3b0dd423c84c0ab2f565c2248a02ab3714b423b851d0e124612accc8bd02ce234a954c4d502164aa2acbc44708a6287aa48c4a7096a04aa8b8d49122e208240f8907ca2e3435c0fe903ea0f343448b881f720f13b2676484811cdd565629d85410b9903ee08d80faab2742947d582132181564625384b502594bde25692f6ab1f047c031558d88d24fc2ac5d477030215cc3a25589a14a42bc2408f4caaa355441af836321615546850836122190d561aa835f06b20d8c851435586aa42541b090fe86ab0d6c1aa9092a223447c7b4848122214ad604492b52aa155b6197956cab0f0f5c1e8856723f55616384862b0ef21db2ac1c8d1003d5606462801e8a6f044c9bb40718ff214da037c06f000201c2370c6e1093e1b9a9d0c13b274155fe16982c90d0a0a1aabec8df003d55ee478801eaaf303840945577819e4d0e2339342a4f71b34383861524f555d617a827106c955ce19889d8aae3033c31a8440aadf13fc0ac556d86622a2aa08c51528214c6626693188777131c1dd487d8efa21f2646cc831919534e22894d2a9c3070ca7054b9852252e2ab5c12102b108e61548238a7fb07c49fe538b8f064e2aaafc52d2abd553618e954ca95b141ca56448f8ae2123aa50c57f29414ede02f93b681a70f9406954b1813252c28f1c2c723c555a6383833126895156220843f07465152ab3d26f08b2559642f88850cbd1dc636b86d524aa48e43b84e5388ee394a21bc44d073210aa050c503014210da1fac3dd07e9558e16982c90d0a1afaab0c11d02624894942555f88f20dd426d86d10981556e38394c2aab30be4a085557a2460d5c8815555888611caaa6c7850d5e1d1a838d071218e07cc89c54af8f120dba7f6cfed295e0a8c1568fc8a95f441c8a482a71fa925264a4894d0be625927f6d11b1fda0a7c8a452b58a8a14fc2e695530b9148d604385ca9057131428886911056121a4a4c5f50be2252238cc8b7244e1c628b1c32b06d9419e368877f1a8d3f8e3bf8f1786860db2650c46d2a7925461b9854b0a7e1354249924302261b0244fc5450da21dfc44f493f89b64ed247cc08d2aa1233e8b190c50c924592461c6cd287122fea3e8f67051a3cd2450c6390885227e650876c912f186430a890885672484aa688f901120acc3c3893f0ef6021c45f806502ca235446b88cb11b61b3444b82d911860c7424a836911a20cac28395552979225e3668459099a05949388897113e2284916882f10c24b2c29888cf09be14243aa9235119a053c4608463019e3c5a159c36f002223e4043853f24ea061445f954d0a8a02242e6801d00360534178814112a23f8c49f906702ca257448789530d2a0b6415950678a9614fc36288d71186234434a91769fc755342a5853f24ea23e404385450112173445f8011030a006c00e814d028225443628373272224840b288d71196230c46888cd0d2a05dc1bd8fe292a30dcc1bb84790a3a1354921872d045a140a47cc37300220ddc23c801d0036053447c937712a249d41b781170a3a1354921814102621cb425c850292a3419c47c93772a9a006c2a2853f002e05343bd87870b8e1364a9e846708da527c07180d9256a0c74aaf949f0a8a)))) (q (q (ReplayFast.packedGroup 6 0x1144b85c8af10c252b25dac11d068a056c280877509f613bc902942b0a5e1354ad784c106fe10e2489c11d0efe1b4492b4911823a24441a2815b12261e0492b84ad2e2d244e08e834502b65c2c5db8bbb28fe244c5df80cd176a5c7622894ad2e37216c5e0d2272ad92446aaf891092272f04489971989b65c5e098812d00a200dca64571580725c4e2b4818486d70c9c1b55711813e079ab87d377010e1e5c0eb55f788fa11dc08b4baf8a42140a575d5f715d6166c5d7570da1a61b7486f570b92225c2608e9398ab5f135408895aea8db0474912815901d604f494252998a3a51b494c8744ac1f0b1cb07570780965c16011806aadcf15543ab837d103e1f82a5dd4bb2dcd574e0f495d303d94a7e26a929eae0706bc0c6510b8bce07b2872d10b1f7e43ac14f90e4a2175c0c7eb828d22155c0e14582931f9505e641d922d02f15b5636986cf0a9a484cb6a57018c521c24a80553389b61be2360c6c72a661b02b7fc2b511220a1400c959eadfb013c113818eadf73e947e381b31f053cbe797829d1f9552eeb7d94bb040a081c77354bbadf63b1410894baadf7084c10a82091d755b9eb7d96e71d02085ca5d56e7841a5b9ab7dcfb11d22082c7ea56f98bce07a2b7bcdab0ce94e4e292850927253dfe7bf911f054a3fca0bcc42f02f212949a856f5897a0562b79c11d02bd5bc64db8ba302ca299a448c00f001a22440f64f6787620df27b1cf631ece0ab479752a3a54604f4ab056ef8da21df49c253c9a7920b322dcc5b90b5a4952ab6c50b2535226e35884d311355076225941caa0755b4a8153ed898a4fb2241c4c5090555ae09e956aac0317a4b00441f8a0e107a34ec02f0d394eb628e93ac9eaf0a247ab41238242048a986c77d2619556628a9558addb0f842f556eb857a1a1436356e98ce619b421256e7841e3a1a8c0c56923015b962ef8608adc7478cb05874cadc31c0c38f56df88fa11ec141526d8ad2074493656ab8e061d4a1d0c3a108795a66b55969918955aae22c96aaadbb4db40ef56db8be21c7ab6cc4d324955b5e2df83d2adab16cc37b4fe9840a3fa2b69d5950ced4a76233929cab7b119cade51ada35a077ab65c6132d955b4619c8bc2ad9f142c94a40a787c6029a9e5c47927955b360ff9040a7934f2416456cb8b2a1962b64d14920be07dc85756138ce2584ab63c60308d6106ab62c6290f255b0e06796c188c65afe1ef843ead7b11345ac56bba33a1c7aae4d5c9180e1a545c444838a0e120ab32c47d08f60a1a94dc7050be259920c9c1932b1d124e295929a87170e2c24956b9903e21ba9e3c1e304ca410222fc3df08be4e6a230c3df08c24f1ab5bc469278d5ad61cd967ead6716a41e952798a3e49e2b4cc4592d3102de22780b6ad630c0461156af84de1972b56c0c701c5559e2ca9566ad375a6c45b53a3a746121ab55c451188949ae25a811f24d55aa6067825cad4f0c4ca395287899a141c34a92872c6d5a9622b95c0ad47046c084812aad4318544f9522b8e121de491552db8e121de4b4092db0ed921ee384887aa6a7461405945b18a3e11b4045849107061a941e985b126a64efa3b8c7710edd02de13280b6ad3f0f7ca18569d88b2115c621569ba5020bbab4cc44d18c15a5e0798043022d0ee603283b8ad2b4864b17918d0e89123e022848ead2707740eb85b7030d4da62569368ad23204c3f452e78b2a4b9ab20c10f2c815a3e021817ead1b462c3a6568b81824614071558585ae26ca024c4d902220122938d2712b0955b619b956cad13522432e56878b861e42b42c30713755a0e0d894e6aae3165c139865ca53b0e6cab846bb8d764a72b40c7790e124aaab3fc0cf0c5a2072417c82f10bd0ede1cc8447076d59f602d81a0acf705944e35679ac9a59e40b28bdcacf359344e347a38ada15ac92140b7873202dc30c87a2916b118c45a567786722d921fbc3dd07ed59d62ca859b162159ce0b289ee995f0b6457b4c8f8a821822644cc8908b211346574c89991e11446445671810e03b2370c2d90dc159be2ef9192988f114c6234849a64a2124946566d8be24522b35d19d299559a643094caaccf17b4a9c8203041e40bab32c3030e3d016602e8058acc722bcb30c86124dd597e028801eacbb01f4094565b85f2279250cca2f141a0dec50c537da6fa1072b2cc083021e04a2b2bc40b271d595623784248d7b0ccc59b43898d7a0e2424c565387be118c21048a3897a04c21c3c08b01d901261c388a3289a5184024565184ce265a946c51125191b862cd86e0ac9f113c32e564d82ce058c4e8564b915a219cb1b5649812a03b2b23c30913d51e8e32e87a3085d39762498e5d24915916238867ca4e312fc94446e78b2a133c43386e7094a49c298ec449263958de16c96369617165c2ca8b0aac870b6c57b487b8ef221eaac2c7090ef256141a4876ea5cb09b497255878736119cac35575aad2483caba5641a50a04a2b1fc08d234958f635c86a70a994a869508240ac7748642e356398f321ed2b1bc5970dc10f9e2f483e6ac6b37446d3820d1bd90dfe1ba837ea6c31ecc3d346e790ce20b43739361076912862508852ac67170c33b563183e23f62b17c5630b8d570e28a95c2ac5b1d5c026858e965b09c41318b6e95cb2cb45b7827315c92cb6133826b165958ae348871cac53098c57256278d72) (ReplayFast.packedGroup 6 0x135c2dc86fcaf5f40340df8ff8af5b3d8c70d57ab81fa4e52bd4c46d08414f163688f5f278a1dbababc6d12ead47b601e91ecaf4f3fec7888233206136661288d98af4b11c495d57a3833a366436b9268a797006c00e814127955e862b286bf0a861732919c51d0e1248cabcfc5630cc21822bcec04b076201aca1085a2af370a44ba452f588164bd272cc0411cb15e662b3935eaf2f194436e83b3039a168a034c04b0052156c1d680690d355e5626a9242af2701342bd81b903215e462968790af1f00ec9d5578daa321bdabc5c5470c1d5d2e3cb82c32e461b1c360848928c15c8e16191e0ab7f021c09955b3acb2007aa41d1c5092d518e17a95b2a8bf1e241b65415808e518aa02d32709814ed604380e2a6a30d0caf152ddae9652b2959c6d12565137e266844d252e517c41d883f10b222e429884df26894a5e26686cd09c2137445952498a320c64a025113a996186c42c883b245a4d4421b502586765d4a60bc4d30d6a4ed260ac6b52db1304e3688e5a981704549244bcd8a3a140a5c2c4db25450f3609492f7079a351a1ddc6f72a66164c1dd4af99246302a4e9d2970295248e5c28c1713a6248c2868af902ca2a1408e815902be2f3409e832b0e0e2fac60984cd2b7e22cc222946c97fb0474a0a4beb89b655825a2c03902512be64e9850d170a2fac57c8c13099a56fc2988859245a5c8c5c28c1701962f349e78b4495f32fac5c28c171246136ca418a85023a032c066973302622d145fe863d010e542430d902515f243240d7911297d7274c60a8beb089a2ff40669722982b274c04488352e45300e19d8bdf916e4a04ba94b8593a6248cbc6811d2f162f7c1a297371226056c0af8bcd182a302c60984ef0a322e144578861256e51a406695af17fa300ca65928d25ba2faabc5c9d302d2302ab98c11d244a5cc49424b8593a6146497792950d1a1a44bc58b84aaaf555c853578d9816520c542578ba53e300ababc34309b65d5abc4c087025d5306284844929815e1e08d9236af0b13fc277846d070a5e1296ec0fd25b95e16058841caf0710d431e560f8ae6583a8afc2bb23b93d9e2aa8f66a1b7063c86d859c9cc7398c8ba83b122bd41a636687589c4b41a41d88e24af03146c1c1841aaeff4534830823520455df61a380d70eea13f42808443097a0582371c6950dc55dee04691a2aef3046c0849236aeef0344124942a87774bdc9b480fd00ca0eeaa45d1c30bbe522abbac31d2ee71e141b7489d851a43e234bc69711392b2e08e8158959359344764a6d8d2e29ca44ec89d14e91a5e5368adb0d2e2b22536c6930d2a2b2a197c32f14ee0cb452c4069904e1ebc034489d8d2229b235ec11f11390cbe19786bcaee3080c7c64c8f8a72323a5d3d5ed26710efead18c7d18d61a5c5d34057877e015c1d3576f823a0d229fec4110c1949ae08d926a9f273e4c9ff93fd20613e4e7d38fd503ee3e4a979c69125de4bcc946576da21a3f640d49022aed704fc0ac5769801e0a1ab11d14f0dba45127b1c1c1036a3e12431cf6310c6588a156c2ad1f715d9e14b90e4a1c3438414882a71f7543867e1829b21c14f862ff93e0aecb351c2b2893eaec708a430f51ad8d9a2dfa041c083021e05ec8d656db8a320c64b6d52d98f0a4b62bb0d21f28215d7e19d975110124f3abaed71b24dd5d6e26584532b865d668ce946a97834d645e088b6aeaf1dfc3b993b50ede1bf4319856524a95d561a28368aea704e418095b2aea31c1418195b2ae9f1c14182813905d95d3685083672129530630d83dd298253625c0cb812de522c638288b10e395d2e0bc8858a94b1d2437b86f90b024b8a03dc11f00f6468a9d0d27d24d143ae300854c9faf158c37b4fbf889251ac9c9885886431c241904f5f8da21dca24cd3a10932492420b84d126bd3a1e122858523e1208e2b383928d370fb41d6837c8207120408188230d35116e323842908b539ae2c282af9c02068402f84c085570f24ba04295852a0abc0a181451d32069c75d4295852a39a40a38f30852b0a540a38f4d034e3ce214ace6f034e39aa149c295055643ac15682931ebd0abe0a181451d0d0a56a5282951fae0a747dd4295852a0abc7df54a59e5a3cc414b8f34a1d70aac7ad829b1edd0aae15882ab053243aaa4ad495294a085c1008e7eae9319fc13d5747801a060aba2c55702d95d0e0d4816cae83159c2e6573f89b20dfc00f807b07a15cf6022841cae7703f49f65641823a4894a159640ae7304f4b20d641288d5cde1a2947eae6b0334234946ca7bf4f7c0a55733823a04c4ab0973181be5cbe09e8158a67f047c06281588093022426c851b0706480c236804907a2042c1bf80af267d3d867b082a50532439a7b0cf69051a3d82080c0ef02015cb672883b122695cae326865322f15506aa0884eae5309fc8ee80f702555c9e07881409427141c284850d14255c9670081a10b0a0f52b91c16515095c860b28ada948f0594523571faafa0594ac046e5899a1b92b14c35106d957260ef81d900aa068aa6dc26d2c51495e2aa83b1242301bca6d837c922324442568913023a0d140ad84ef285651fcb8b92f70022254408b4bb5868a578a5c0d71702b5244648889b296ff13342ca926f24221b7a488c34528fe2e245c18bb5068a047492b878112262444a3f80cd170257245bf8b8525de)) (q (ReplayFast.packedGroup 6 0x221441d85490a8a18dc21789192a6910be2a4801b03de225c484865d085e088483b489fa726247447e89212afa143426684510a62216491695c702f215242a2953d2c32227c2ca91670ef6059431b88f322ca0474a0c8896913f54f4bfa9737113d571e3839356aafb23f457c49538d22254a44cd7371131554e36695c691fb23f4bf94919823a506247ec92111fa004400e801b002e0594abe48fda7260474a0c89212fc623f4366892891fb2474aa9939312421434bf18919089a23f449495c7899a1c1cae357e3976a5532b8fc345261d586e159939292b3256434889689f3b417481e82051f393e5e82b9037040a3e5aafec6910e395526acc8916a92b245c0b48920a82f0d1ca0b540d8e0a14941ee940ca8fb0474b0d546381962b2a9c9d7ef122d4e1683090b103ee452a998c1e320ad49761969462a4130d1c065825c9f2b146c4a848ef82ce23ba797c4cd0a1634a6b8d853091331c249e5471d8e3a489c44c491b898a4cc247ac2b311d522fe45f947d05220a6c79748e5aa925252294d7e31f523e540fa8e88879b0d441b442ada1ca0f3415690e0879b439415190e087771e249c24179afde247448b8179079a248429488e515f20cacaa98919089a0eec08e954c8777554c48c84cb0a8a005c0d088f50f120dbc26d80110a7e557c91b89290e0e0eec0c28d292b3a1b2c45943bbaaa624641b997c9058a0b0448f83bb1f8a11bc48d48e5a8be2be2294c5291245227e0b288e48a531e2426d9385097e4dc21e6d20911a6146428997e882f324740bc88591242114429494ad079914a69c98179114e2164321891d2fde245c228853124de52b424d889f0112328441a925d2ab65f9c46d88cd117a24fc1ee85ef0d1a14a2aadc16511ce23c41829410aa9b004400e801b002e5c7a44fc89f12894e4e0bc8859123a248422894ad079a49bcaad83dd1232328448d43cd8a161434bf3417992422474bf7891708a205e41e652098a165fc20bcd22d2fd618549ac833d02f202d4008801d0036005c47e8bfd2af90f3632197ef122e0f346508929113f151429f877f127e419c44f85cb0e124ddc1b782c5064d0f36321891d2fde245c92e83cd12921dfc904894f864e0dba4a4c451129e25a4bfb88db02720c149c9941109365d621e6c91d2fde245c321925d08a20f343bf894f12b25fdc46d847502724e4a1e6c53f0a92190cbf7891724ba181c2a5801d003655340f6894920fe45ac23982870112468c1e690fb255a0b94162914aaa9b00442a5853f0d8e57f49569236a4bb0dcc00885490a8a14fca6787850c165534afe937725ee04a492e8d46afef1c1c3828968afdf5fbc49057f5aa7a2512bf9c011003a006c00b9580afe3143428397e6afdf004400e801b002e05a4ac057ed823a557abf5c7070c2a1d4abf4c37312be533c4a957e786e6004400e801b002e560ca6788d8a47f1b443be923eaf931ad47e5c4d52f9122fea3e88bf051e0a647e5571583aa5c52974c4cb25d15f96058808101d95f8ebf1820703f640cabf1cebd03e23a9abf0c5df29bd2b760b28adcafbf2dd41968c3aafbb319c30c8b64ae1713fc0ad56eb8a3a490aaaec56b0a994d3e02182c102fd4a3e2b996ea9d470ad4acf4e998a165c2c9494b4b916e489c94d48299d723a140f88ea2885b0e641bd83dd076e20a42164903a64a1a449a7490182264a3a423c341068a0cac74c8903108e2cdc5a58b470e0e1b34264955d1685211e423834111fa2e12423ce9908fe04741a088472fb2136c91b8903026201f4a848b372bfa5cccbee80cd13362d0c5978ae105fa3f1448097132bc20d9c37b55fd803a045a423c341166e3a641a0834506562d2c5a38b2f0e0e266c95895fd108d3a661a08b41023a48941a088fd110d2cee0b7857d10d5240e481811d06824a2474c8b3b089a2cfa59dc34116753a66222811d019a056427f813d087a12ac1ba956092070d045a14901868233644809103203206bc85349018682336408e928912023a648049093036606c488295191c792406480844d12053a661a08cd9023a489474c8ffb036e06d48548e2f2e2a4a1406d81091d765f7c7a64e998682336408e9225035e071c0e48e1b203601f494280db2e26042474c8f392fbf050c4cd5413a9aa3d92157c52f0196504ca0c97df09f604fc25784bf055e15042c581ed04b95f7e065941304ae097c09f92d4a00b06ec80257ddae6651b29ecc1d727b2077abedc1a3235d39de0a381451ced5f6608e95beafaf147c24953dba9960e649ed57d588b252b2be9c4510c2a4b72be8c5c10cf95a563849694af9f06a484c57cd89fe106abe5c00d030d5f260898496af8f0d1cbe2c0cb2de530560898c149cb7396c23957c3811a04caa06d40d28215f0608e815b02b2032c1a544a1a4f6128445b5461a8c24782bdfc47d283d4be60588822a32f221c1c942ab8a3a4be415586b724850f961f2843ea023147c8cb5007a0223e0c14d9006a777079412d5097823e04c22d3c6d30b4e1bf2805c2c329313ffe36986cf27753f167c390972016069c7e24f879ffe3eb40d78f869fff06a40dd8ffea77719f49dd867aaf7b0d041b648778e1621dca0757bb8a3a134c3569264a8df0224944807b0252046ca3757b9803e03140714f6780523d9abdbc31d25055ed631085eaaf670d141b657b18da2) (q (ReplayFast.packedGroup 6 0xecc6bc96571af50e3e025806a84f709ecac842dd840e33aa13dc477096a129c23e8117006e04c2036c03d2bed001e29a81a908ee0b743ed87ad000e15842ae85571af235fc6be8395299a33ac669802d0b41001e0038ceb05ba01b46bc80330fb61eb43ea91e9035209ec669804d03160e3c68282271ad50e3e6698d7901ba01ac1d68d7a84f735ac1c7818b009e09ea1c7c22704f75144682400785ba01b46bc80330fb21f043ea879f23d209ec0d4838f0422001a0c8c0372bed001e6b980071b060f146b781911a36050c0804191806e0b14afb40079ae615c468d859d1ade5e6c0038191031615f410d8d811b0a0d9c3a7459d88f611f415b82848ae3050c2408106878b11ec23e82b905090e3e16e806d1af200cc3ed87ad03521684669406d8fb61eb42b88ceb071e1f7442b81a908ee01b46bb8cd3299a0f1499d8d7d270e10242bd8d831afe1b742ce86531ad535de01681a90b430134033406d8ae233ac01681a900da0e3e01d804519a6346c02693ae80db35ec3ee88570fb61eb427b847709d201b46be857b0b420ea49be838e8b43167c32b8d6a80db11dca66882319a60ea403645718fba215c3ed87ad035211dc02085711af635dc6be94cd1046334c1d4802700db01340364571808211dc97a840b1afa15c41c7857b1b060ea436e85a09aef11dc1ca8d7f008215ec328859f0b3a0ea436e93871b050b7623b82dd2e8600cc0168d7919d60e546bf82091ad50b7623b85610aba35e46bf839519d6081c6b5427b84f61f9440085351aee06a41ac82dc84f714d40d4847704f61e7c3ea94c3262a06446be85332e8600cc0138d79299a334aa61c1a908ee000402697432e8a334c2b08d7d299a35e2a2cc04f047a062a29ac289051a5b7c6b7427b9aee06a413d9459031909ee6bb81a90a6a59946b7827b000e062ca2cc2251ad5514601a847908fa0254b2f541d894e57aa9d7c1ab004e0a94a8b9742a75b15f4a76861fad22187a9d5c7e70f7602ea9a6c1f31dcd48be10681f71d4a1e5c7365229aa2a1f9a872d0e524523a7c1008ebaa453085c1019030a1cb3b1481d81ff21554386b33953903ea41327b7d66721353a467488207041e07d47cd4e919cfe3a440f88eae9cff07dc1048e7e9d93081c1078d48913b0a9c44e48638a7214ec31c42a389b20234914423990c60a8c11c8f31054e3dba156c2ad21c24392156d76705590a8e4318239053e0a8c79a49059d923afa414c829120a3e940fa8f90920b081c0fd902e91ff142c266922f26992376916934c9183241446e88ff02d2230246ed3ab11ba24140b288c0a75705e406688472de54e8e1978b38a6df00a4b7352578052495a96dd3dd25b50ba601182e8a5ff11b4bf252b58e225ed20c9c07903251a6e2ad869aa5271b44bb2491b8a12246a751c8911d4522862ec979e91230ad444843e7914205e2052c0a507cd226e28d889aa51754dc0bc527b848a47c42a094de90a313249d145258a4a21428fcc44b2b59465626a93ac871b58541c651678a3e5b1a8b2c511252542060459458a0ef01d49454d37866e34da806c65d291252b2800cdf30346017c8fc4ff98da616146a34ff1823a52fca234f89a016520a7c1c4db0f253e061a5884706a13cbe0208395082e51449d5425384a64202789c2b901f247021c5c51b07153bfe9d790de9d3b04749124e2d81965c4270ec1af1c333f241078e849a5334a470c91950392071c70e4e199a5238647fc81cb201934a66948e2d036206cc7204e2d9a5238b40dc90989a5306bc0db81b51c6906b669481ad2df606bc0db8fae9a5334a4bd781bb03864002694cf831f0207247c441ad834e06b4be74ca19a523282739c51f064d39c6006801b013e46a23cdc18102fe14ec3cd415dae22079c09f815c9ccf39cc73d82911ce1021626c8085025534a66948209042a3a5c763823f1ccd34a6694900321aa08fc7894d29840e3a741148efe994332847c582291fe132867c08fb3047e3c22563cac715a21a4456749698a7a4bfa4acc6352ef9254e043918e929318d408e834701ae5df40b084bb2641251626d9364924b2a04531891d898a212a484c117003e047c443490792a6257a47ec5972d5d23c6478835906c642da478d09b06b6443a3acc61b066a1d62468c1c90386381a217c50907ba1c0ca614179922a10bc0bc8924913f2184a3344d188a234a2217c42f124224740bc939311fa235426888d908a23cba268c451099a227c42c8531295a141426e82b311a2225c45e88db0a5e49ec1cc88cb09a251f244fd22d2b8e236cb9b8899856622f2217c91d124255f428684cd08a214c442c922d2b8e216c9138179085e22644b4894925de3e544ac4899885e248448e93932afa226428684cd08a214c442d922710b220ec2a4854b0a8a14fcaad811d12320d140af80b525362534a0e89069133143426684510a62216c9138859107615242a585450a7e32840b2929b128623c41cc811d12320d14483815f0c324dba217c91d27262484abe850d099a11442988859245a571c0bc801b002e10bc26c8ca101124ad4a4f93b526ca03640b295b711e510be44f891d272623f4490957d0a1a1334228853110b248b4ae384730a3e225c2178944912f14b444c442f92422474286939311fa1334abe84510a6216541cc81792c32216491695c710be) (ReplayFast.packedGroup 6 0x373c6e4856f0f82371c015864d0306164401c927b19b65e74686474f800a07d4003874f23ee1a723a7c0050d3a05f436d800508f611dc3a786bf0e62082c6e9474f800a1b1c1058dc91b6a1b746e840058d8e08940fa8007096212cc161820f000a1d3c2ef87c10ff247da3a7c74f1bc9001610784a70d8e0b0c25986fb03ea001c0388477000a471459591f707b3348c6f684811bc1001610782c308f607d400396ff0d8e01c411282890ffa37946f58db11bda36fc33f8553000a21b443991e90f3e1eb41ec8d650f7e073c68882e919c51ff636384b303ea001c11284b10bbe1f043fcc591032a07a23a7cded0dba36fa363d51929211a7610587f680e301c40d7820f1b7e01c40d881a7035e069469a949d19ad01c636381a503ea001c23d8d190e9e05d4105820f238a357c0388d651ac25bfc2ef856f1ab21a746ad474f8d8e349c0dd8d5a8d8f07d4003874f0d8e1614764857788f611e42bb47e587d20fbc1f98d431a9219bc2ef91d88d8f1d3c3f286c71a891f960dd81bf1b751d3e0d2874f2a161f923fbc20f1b951f960fa80070e9e1f043f2820f19c51f960fa80070e9e1f040e3820f1b7d1f0623d84790bbe15bc2a6474f8b0a1d3c0e381cb1b751d3e2c2874f19c2072466b474f8a720694a8645778bbe4b0a16fc1b30b3908963e081f5000e17942bb8225051211ec68f8dbb041636d4b7f82c3280e42446d68dc31a12356c07781b30b3a4734ba4422583ea001c112824b0fe908960fa80070f82083c105847b08f2089416185731b961fd46d5874f1ba508960fa80070bca1f042bb9407041e082c14484b3094e201437d81af05be08922bbc47b08f215fc2b4854c85bf11ec16f85771b9634446918ded2dfe51646d887e101de1fdcba445778aee1b746e887f91be115de16e8dc90ff2379a16fcddd1bb61b7416e8dd6844b0a243f2822504e20d5c57c86631bb508960d7828908f611e457d82df02fa1ff42a691e90aee0894b7e8d0e8fcb06bc6898ddf06ae516416f88010fc920164029665059920168488d691aca1fe633187390ab1089611297028fb7162c123819f002618fa3e0c1f5000e1794a0387db2cca0b3c84887c103b206b41038ec90ff2340c1138d268ff311ec23c873f0ad64ce46d58ae08fb7599416447d5840e082c69c47c188f611e49e1474f8bb215ac3988608805b00b40158d148d8f072469a457987562c52002c57903921b7400243c5849e33620c6c1cf23fd05ce0c9801e820715f40c640719abe359c1618d26800f001c69585a12a32001c69580710b421b1c6c183c51af235f46b584770966129c6b886fb03921b74081874f0582346c24080871655040e0038d2b1ad6040c675856f02e51d3e0038d2b0b4200e40c346c788f611dc25984a70ae60b0c36386c50e6a1bf2081c103000e34ac2d0803900e25c8c6c183c51af235f423b84b3094e01b468d8d710df6120415486dd176d040e0038d2b0b4200e403897231b0635f41e28d790aaa0a2416082b51ae2346c6b786dd006219fc08180e1075635ea1e2c477000e34ac1aed1cf04f316842ba81918072022c0c14173841e35fa038c0071a560644ac882c71b060aec6b7867f1ae21f041448d731ad611dc3ed81a500e209e41ca8d790abe0c0c0b994512a32073c6828d7d1aa6167436e87e110ea1a620b9c35d0fb601c46b98301000e34ac0c895911ae20b1c6c187c119a605cc6be87d50dba0f14505417389f213a40038d2b03225644163874f0e92360c3e0847704f20e546bc855f06e21f6c15d8d6f0cfe05cc6b581d105ba19b46a98d810afa157457c87e10c9e21546bd85d30fbb1044a59474f800e34ac0c89591058e360c3e0847704f20e546bc855f06e21f6c0be82bb1ade19fc0b98d711ad61d3c36e8d7d1b0a074416e866d1aa63604304857d0aba174c8f5474f86ba1f6c0388d7306020c0c520435d9ae61f6c0388303000e34ac0c89591058e360c3e0847704f20e546bc855f06e20aec6b7867f02e60a2423d84790966129c36d86fb26da1a640e882dd0ba6222c6a98d810afa219213ccd730e9e35aa038c071000e34ac0c89591058e360c15d8d6f0cfe13e41448d6b09d20d74a8c81d119a6354c13c8bd10ff21d343f282dd0aba36021aec1a51ae635ac0038d2b032256446b8835d058e360c15d8d6f0cfe0a246be85530dba1a6437f880505c501c60038d2b032256446b882c71b0635cc25984a7063201c46be86fb0dba27a2038c0071a560644ac882c71b061f0423b8d730e2e35fc1ca8d790abe0dc42b78d5d1b0a1c5415d8d6f0cfe05cc14481d105ba19b46a98d810c1209e42be85d300e11f6e0038d2b0f8235cc6b58d5d0e9d04be25a84a7039e04ba3ecd1e90ab91f066b58d73041633aa0c8c1910f8233aa3eac4770962129c1ea83d708164daa3e0cd6b1ae6001c69594410e9f08346bf419188f611f41428d6f1ae61d3c6698d71051635cc0c88d1b029226ca3a7c0650b4312d425381308b3b15ecb7e45718ac619bc2e5455d84525a0a16ec57f05b9001e0038d70878b11dc1e2453587624dba003c0071ae608146b542dd88f611e42b193b884f7176431d40079ad60b7425a84a7026235ac0038d53037609ec29a8477041235fc1ca8d79006615840b687d91002074c6b583631afa564417182c50dba360a1e2c3a90762))))) (q (q (q (ReplayFast.packedGroup 6 0x1d3e296852b0c791c8e34f868a8e23147c210470f804658b2380c4d309811a760bc863b287618da2dcc1d104a50dae2b787968673091407142258e1e1c4491e9444825f1c3c38892392889046608c805d0f021c244a7411989da01741b5822510f20c1409c85190e1e1c44384812f0b722be408c877f127e419c34689210e464db4bab832b15ee1a745a1951f116209a4bb6974d051a3eda0a8c46308750466112836b10f2017409785b915f213b4280971f0e1e1c2438089210ece1e7c085811101fa303418285190d264a543a788a7115a02a43e888672c6e2a0c09c8af726e2021c9da81192d5a02d45a1833902a11d9e60080ff25e63032380c701098613544258c008b732be4112836b10f2017409781650a025c7c2dc87010ecd237ebae8ab68ecf0c1428c8a87124a133494a86c1115e29f443080490d8f49bc53d45b9844a0dac43c805d02ca1404b8f8519127e419c34692ef115e218493788df0b7229ea1dfcfcd051e3f02097c22506d621e402e812f077e2e0a360c4572eb250421dfc77f0eba1404b8f851909fa05945388a73099a0efc937853114d21114228939b14d50efeb8d8a70825f04bc1b6805c825f08941b5887900ba1404b8f83050e221c243af8343025e059452b832703d2572a097c22506d621e402e875f06860c143888709064e07a459a906080bb01743af836b025e14045ee8165261e29e202ec3bf00ba0dac112812f17ba1b1c48b84db0da21c3c388870109f213b4296811d123a2f6c36092c90a991a76b07869c877f04bc5be405d877e13b4384870f0f3e044408584d512a20dac097805d0d8e59e455346c782ca29e202ec50109fa13e4276811d261e05643b3805d26090efe486870906460dac1128879060a04bc2808701077e1b0c36394fb2cf22a9455380ff105524360978709121a0efc361870906460dac1128879060a04bc28096f10d8f1b1c987490d825e243438787090a0213b43cf810b02225bc44ccc11d267e4c12360c4d30d821ac437a4879825e2f0c1b58bcb0a025c7c248c16514ed0dae4e28999044a140427e870113665c7c2488af510f227444b889d515f204ecb6788a7100e0dac4cd83392b690dae3c0870906860daa43cc70f20ce21e45674af586ea05e4b5b88d490f3419c387887912452b3e4698879146512464cc89b3044a1c4438484fd092224fc3bf868d13a20bfc285943f115e218493788c52f622722248c9d10a16190c4ea8acf099a5b3c457937710c24adc07e926f28ce14c494689c91396111424889ce959f27544c486932c965b3a4e9d6bb0a61266609789c68e471c3c7af906725261c8a112c70913ae1404112971f025e1c245f14225844a1c24445c16515111b062b3856524851246bc09339092116a64e08165177904be384812f0b5227040b48bbc8b5304bc2d48b830d8205a44cc46c18d8214041a3930e8d8304bc4458acf137516a609780710e120d4c19186c111161404987811d13a616a410d87110a022bd2360c70906a60c8c097807113a616a410d87110a0226ec567811d0d822bd63af914d02b24f04830822321611b0609789bb0d822b3e0b3896e93a70cb45bd488b82d2058c537487592de05a453748658b1a40023fcc04f0af6089c86d46c78ebe453a097c6c7025e0c2c384835306461fe416b886521fd1fe63848353064604bc3fc89d502d2303418582d706aa21963af910c90ab05a4402c16315051ff60b18169159d1fe63fe87f913a2059c4b847f98a021ff4363812f06161c241a983230b524c3c38884f90a5a1d7c1a387f913351ff60b1812f0e120d4c19185010faa4c3c0b483470ed21d7c185871109f214b45a187f9afb2136c08e9603244a07bcbbf47e5a50a04aa3eac16915050e9e21983a68f3f135472e474f8a3204e44e992ee8d8f0cac384835306460d52360c501261d1a763f185730d81184602197128b531da43ae912a847708ec177457782d2058c56844798ade512a097c12f02d208963848c0e825f1c244eb410385e6591a038c31105f226d2016c2492e2100ae1148102800b00140168071044a07d400382071d921f546a685df0056158c2bb85a91a8204bc2d584788b5315dc2c28d2708ee533466784f78aba0134914412f8aee158c2ef80a906f21f9409784798c221822097c4f7096213a433785a90876350c20e8b21163a113458a402b83ea001c0028ec90bbe08941038d4d1a2a1f5403880a909ee11ec23c84b1096613a46a2864d005604bc3a7854d0d3a164420e927b0d8e340c117846f15cd1d3e103800503ea001c11280711d9200ac0978d411a9a35143268d1508ee15ac6a784811652180458f80ab13251b1e0978d411a9a351432685df09f213dc23d847908ee12c4259927b0486110c68187750d8e15342b58d4f09022ca459284290e9e350a363c4b524f613ec12181611a7a340c2ef853915ea10a46a1869d0d8e18243a7c6711aa11b1e18e86032a062c4234ec5df0c1e184639c8d50825f177c6a684f708f611e423b84b1096615b42a6859124f6110c6818af50852350c204861123f500ae00281f5000e00ac7644009809e0022015d6650bbe11ec23c802b2aba0b3a015c1d9032a579a002c22503ea001c25884b30d8e0014015869d0f8204bc2c8402b8e9e00143638071044a07d400384b10966082c34e91c51a42) (ReplayFast.packedGroup 6 0x2a5c54c88e114b617cc1328617152202bc058874f043e369434a926b110e2a4a3a7c0b1015e1d3c31e886324d62edc94491969a273a0454b8a5b1a260994431909b21ae479c1538fb09d0305945a78c352bbe099485b4d13952e296c132861721a9057639c83670e6a0c74740815c81a303448d4415daf8a0574a158d13122a511a744c179288d3a061b387390f0e1cd418e97c502ba3a046b88af89d032304a23815d2856344e13f8ddf1a262c92737c03d2cb929be53789d09a8335047d24de582760cf41764ddf807a00fc45f4dc190c6479a537c78506ce1e1c1788a6f1232057408e930f02be37044f48a3b1ae226b26e0c1350d9a37044f38b311355370636681351bbe2cc4460971709aa13644d38dc11341377e463971709aa13644f189dd1b83141c34a8b7e94df1ce43c283670f0e1cd453789c49aff05dc1378fa49643135472b4a6f85e229bc4b8480985b205dc1378b211f490bb638382ed10124d1a537c70702760cf4176880d2502218445b95c50eaa1d4c51d849f0c26185c30a9467135a288cb618a1685db0bbc17682771b8126fe39c878506ce1cd418e82f10f42242c3838a6f137e25bcae2833d1afd29be7408a6e97773a047374a6f8f42242c18e8a6f067a1c1c178873506ce1e1439c8bbb268e35fe45b928105de07846b48e7b19a6354c6b38de50dba377a6b3cd67216935a66b48d7e9d030594485831d14c539ee0bf934f2cb939be18e8b8287f311541bd83f8973f0334aee490bae6e1e8418e82f1023a242c3c2921b128a03f47378b9b0656211c1a081e317222e2c3838fa120822e0c4d98207027214349ef9752964b3a445924b9b8f0a0db2485d7370f420c74178890b108e2e2c4d98b8702722e663668b30972704e45984b9183ce5c445c7c0a302b1242e08e815f15d2242a598c70703c60cecb4d93ce95d303340bc490b823a48140ad84ff09de057ca15831d288e3fc494280cd10725974a3a804506da1e1c39c80ed084611ca3d0c31d136a242c3d08a652e6e2e7c5cb850d123204745988ae917361b345cc815b02be511c7f880b5019a2e545c991130c362e3c96e978508922e425ccc6cd12322cc4485832b10722e3c8898b93019a5cd4a368b99088a09949f94ae9863a1e845328919023a48940f38b3112161e144a297d91cde5cc4574946d04c2036c0fd47a1863a1e82737c0392a32478437b4e5da386108a72bc51d25a65184b754df1841e40b26f6cded1e7e413c14e90429bdb37b47a3828f208d37b615482911e7937ae81f8eb3041e41f26f3cde703ea080c7a84de79cde07dc73c4de5a12a07dc0fa91b29bbf42ec0fa8dde9bb7376c7a18de18f2e14f48bf4ddfa1763bc40fb944122a937760f481e70a765f2a6edcd731122061a6ebd0e11edd2c86a3b91f30f362c826e0cd5b03ee37026e1d46124853706877910f05224552590d0e1164136ee07c81409b6b07c40fb8fee9b6707c41038eb483f73edc82081fb1d952c9659281fd83fa0854bb841fd9d0207f474f4d7f9afe3ea26c6d5451b1936c674981f51f3d36b600780f91cad360e15f8d829b1b3e440fb8fc89b1734f40fb8f329b0745fc079868928ea14743a24d4583e2551410482a71a8a41f26c0cd4f117d33a66c08d8319d1362610494d5274a504a1dfcf61077e3cda6c2c2091d9e0a3476c4d839b0608246d9828d1b81360e6c6828d1b113606a908d811a96083c6984d81851a08546d94d35811a17140ef4d339a6634d214ccd811b063d2c14c90849b070a941468f489b033e94a6b8f2a9a5734ac75e4d7fa16e07f48194d4f801a5202699cd4f2dbe0a446994d7d9d2a3edc0fa8fa09af7083c6c54d79841e3f2268bc2a705523cac68b8e69291607d47944d77854a3d54103820903e239ec7bd80211e8d0ac67bf82b1054e0aa479b42b19ed20ac47e64d738a7614f498881ec9ae3078c19d93e69adf15a43cb4d5b9ab642526b5c69f0d561704b7b4d699ad23f6c0f890649ad307dca174d67a2a607dc8314d658ae6479a6b0d1b903cd356e85d8291210d35667ab905103e207dc0fa8fcd223a510476e4d5383a2498a6a8c03902fd3536140827f0a8e00640f64d4582ea4134152828d1a7a0afc7c74d4383fa3d426a0d543205d34f67a28f3b04123ca2695ceef04123a22693d48d0412081c7814d238a724d2268fc01501ea4e9a68dc5690b913466096811b2afd345608981289a27010c5a24d11ac1e5c5437b48b1827222c2570cae115e20cec57f476f8da204643b74d0f8a36134c9214d099a1207040e38fae9a1342640de8fc69a0b0c14bb04d0384ee4a04ba742cf89aa0b347c482ce99c7338c4ca4ceb948e2bda671c1671319291e523898899c30e4424b4cd789b24c22669c0872e1e075c2b481dc999f0a046fd86872a6500ee27f84ef0162118c066841d00760392642c84728562faa5dbc3df25c12cd604591b09657510c0944b29908e4c3a573c27104da2b9a592ce911f6240ec0fd8ec4964320a4a3b8f6e963f30340b489d4963b412c88782031dad2c5614682911fe52bd68c995fe865f0cbc9d196d114f12b3e4c482db13a929ce8c291fc929f253c539908f051a3ed2539c2a705223e8a4a7d09f1f4a0a6c842426784ce0d92492d36d0ded243626d921c90f30af4af047d18a72544a3cfd673153d1d9e64281691401)) (q (ReplayFast.packedGroup 6 0x106c80883e110ca3e2c4048cd280af19a47bf878724ea242c1b68b9910c6362c7af8f8d123247742e68d711aee092c23486751f223cf4674807d024a049cafb93ef00ae13040f281ed2b2a1bac4a782ab200e33ac0bb8e1c85570aac741820911390aae1468291291d079609381e51a9e21941554f91813247f22e6d1dd164a23847c7954b1a2600f4a3a9335052233acbdd825b22e206b42bf86b70b993e363c392750cd2242c1b68b991f1a2c94aa58d1323fa51d426a959b2ac20d427c6cd8b0f0e49d47bf866912162e641b687f503d2079c6ca86752b2a353c79e94b7299d3d7e7af8f611dae066a7afc251048619d45928ed729d5362e3c392750cd2242c5cc836d010e334c0ef85850b6e3cf4aa58d1323fa51d46c592e30132026c12885eb25313cf6071802d1649362e76b81a297331e1c1b6890b0cd249d46b787971cf6010c8c1867d0cea14e466995f708d2202612888090c812c5658a90e71f820a9c87e490b8cd21e1c93a85f9237e3dfc39791951a9e47f40f6960b10c63d7c41446698cd2180c2fc91bf0f0e49d44858f3d26ee49d4a3b88bf10c5242e33485f90c0646fc3c3937724ea51dc43188bf10c619a43a1872f26ee1e1c93a94770bf2180c8df8d4d121519a63c386690cea362c5cc4e839d063e8c1078fbc97331e1c7c6927526ee39ec09480e1164919a63c3927526ee498c7c6866908d205e47bf88631f222e6445f957910c649d49bb92630e5a1d041b681292b224bdc674973115ea49a41a881e52b2a5e1c9424b998f0e49d49bb926317323e466a68dfb1e7a2c927c6d3771efe1e1c33e8d451ae23e342e6853d24ea498c1408b989f1b49d49318ccf17332e644314f8b8a3e1734ba0856528653dfe044812928525e943c392750162012408b811b25112c5658a8fcd0536447a7afd1dd1ebe3dbea3d94789e6745c47998f8e9ed320a47afcf5f129d3d8666c950901c53cf679e82809ebf0a341488db09e8705e44df852b019a4f2a79ec27f0e16006400792ab01653cce14888e09de34fa48f087469ddf06cc2cec22723a2167276bc00b002602ca76ac04d0af65092759c2510cf53abe71781f91c3d3a9682e822f1e193a7eb8690a09d2b00a4bce49bf86ee26fa749d0391d8607fc8544e91a14a3afc0ff90349d0307d410590589c2b3854830820b1d6938560fa81f31dd9096667c82589bcb38546f281d31d0242840d390129d0306a48024e159f9a3edc0e381af1c2a074c7c54e439bca3f347db81c71c2937966f28e43037638e26f2c1c12761377e7cb81f31f59376e82b81f1214d3706aec8dc12c6242c26e0d3eb03e63eda21dc37506ee10ec0bc4db59f2636d46e081f3041a3e6a6e0cfb104023e326dacf9327fe084cad34dab9b5636d475c820d1db136d610b820b213536ae8498ed5041e441a6bbc37506ee05e42348d769b4b0264010910b0e95363617d831313c9362e3fa824b06d92f3604c8bcc9aff1e1c2378603238619e4a4992789aef10eca03862d2c0210f2352c6a50a9935d604f80e89ae319e4a03949301d135b6af396f90e95356e6ad8fc3209207c48494d5b9ab640bc1028f909ab707e40f98fa49a8b19e42bf867c8d4b147438586a50e9126fe1ba89bf02f100ae8e8802a9a833504a55820504163a526a0ceed1fb2081c8584cf98c5a05e46d54cf1a7ee33c477581f520bd33c610581f31d6533b66768d9319e207fc6b64ced99f235d41058cec99f307d40f98cf89a2f439468b8d4103ea4d326a0cd1720b6082c7574d17841a083c0fb8ea49a27006400780b29943362c7954bcd806a02ca5ddc2271fed242e5928829117e2eecb6f8d1712152eee1538d7697330a644708f8f1a8a0a3c6c54b7f88ee2f32549d1f302fe29be01c80e294c33e846da8fb6937f11a421e490b9b623ed2470cd8d1a81219626d85a724265b54a994863863a2eec4d94809a8fe56dc384852d063a4ddc0438cd326d24edc934886519ba224c26a91ed27691e8600a800b022d1d3eadb947f005a579c3fa8d951bba4ed4bd18ca0867f00e49f4415d82ba1dec4ec833f02ca05743bd8c108e770264a93433f82ba1ce43bd8367067e2a2a394c0ff0a265504958433f925204740af8e2d288e597401e804316490bb68428fb90412438a0aec31d02ba1e8448589bf027604e44b7415d8e721e141b3873514de0574176816518190bb61788de5043f05945e5415d8f0e2be410f815d14de1ce43c283670e6a0c741788a770e0e04e419f8a8705da1ca4541937701fa1cec9ab934b14fe184cb54473b899a143445b88bb0f8e169443096a702964ac4937853114fa02a45408a7b088a4c0a394c80929d10cfe543813905e21b34176872915060cfc3cd8d7f148d1ca654182d90d9a04e4a74833f85e235340438cd30f7e038c07580a90132377c43180b308da29ea10fc15d14de1ca439c877b0f0a0d9c3c387350e760c74178821f0e9e29dc0b28b4f186a0d9c19f82651d7a42dc6ad8143042a080c6ed8fa88e9f0bc447081651bca33143a78b7091c304e41788a6114b21d3e19d8d7104ca185c3fa90b8843f365410f81390e9e2384530ca6117322b52470c74f1ae22962431c50d08b216549378b7f0dca216c15487c702951d3e0b28de5198a35c45b8421f9b2a344c10f8165169e30d4aef82650c2e35a46e090b8843f) (q (ReplayFast.packedGroup 6 0x302e26986b5181542ee3149500a17352dc37d50b588a2432a334d52d0cd12e7e3098b9ea14351d4071509f821603ea84ac43d02f120c69698830979317bc5e450879876078c5ba508589a61ab496344c7a3be1822216c4c7088e10b2831d22d264541469bb8109010e5964ac680eb209f05e4063504bae5e19a2808d0110595411e30986d880bb05a402e8c0c95d3052c05496ac8fab1e0c486405d82c601743ea4309a4b2538a02ec30900ba2ba27edc331179533e667c837727a605e2574cae908fe0d4c08e84db025a4d9403e8117003a3f6a574cae91f635de4569c4db26ca04740659225137e4a1252fd42100dd215619a8331169d0c261848af88eb30d9490787588613215452f830900ba11fc1a9834b28560d4c8234a5f82d2136c184805d02c65de45698ae914be0cd47d88a9495d304741a9834b02be2ba45c2504392b62e12184c05d208605a40b18a8308fe0d4c08e80cb02b204f482342f785ee0c245cb5047823a136c7ed812d0022045a821c16902c62a0c4908b8495a72584ab08ad2900702ec3dd8802a05b047c0398130a04f038c8cf807f28864c9cb9750138a3e491a808d2bf0591401e92c86fa9fb7136c7e3d36500fa511cb9992d7069538fe37c8e3f0df9121e90684869f730e6ca9d4fa38c521192744c51f0e1252a43a587490bfa589c9d0405d80ba05a46064cbf8c3240f2648d12b06ae4432604c0cd1d112e3eba381ea96db0d1c4a4942b02f20342572ce1521611dce3b98b6d0ee923ae788924f206121961a3825c862312d48c2405d80ba0c42194c63f280e2e3a02ec8050efa1b441a9805d2a02188431586292dde351c33085b302f22194194487d802a046c9d3432986520604407cdb5279a52ea402d28b10f91ace2a18c088d5718d40bc923c86232be40b483108aef114453f4311900a0d4c2bb86b30ede0c441a4835300ba203c35597d909b61b4437e883926f1203e3689532862320142bb86b306a60c8c188880f192242c2407c35306460c44bec8ae5101d1ace402857709b61b4437c86b30dfa3e8c1a9816311d60d249e24c9184d632422bbccbf0aee058c541877706a60c8c18897d9101f424c16acb8305aa2bda2bbc8050eee3e8c28981630aee297c54a8139065a203a7d1c4db2fda4a8a65fc80504d62b94bec8c9182c6297a402c1692f8e2012604c5470c75301e06696c084bf1b4435986a3247a1dd412f819524a922d606688b4980b166432e40a18a4202825fcc619086d0c46184831117792f2622b865a9737031403147578eae05a46004b6d8e121e4a3abc51717b5149e8f4875689431c1c29384a096833e8c60045178a2e273a540c0892b0d248e7e09368923f592407545179792145c02b8c010a2e2a045da8fc717e624647dc8c0916820ceca60891f2e6a2fe244fc4692ba9145e28b8cb91246145e5e48c070a2e1d44540811d28323f1c5f98b6d173632fc60288bb099a227a5b6c707023a50645b64c078a2e2a047e38bf30ea20474a0c8fdb180d145e28b8a812e6e302228bca811f8e2fcc28b9007122620e466183051921401e7e38bf3180230146038305099a1b02540ca81180132f6044960c992332f4648966328213f6e1829411243e3f6a802c0cf2386097227ec4eb09fa1d227f9c46301d13fbe88382091f851dc632590a8825f04bc3b84fc787d23f1c600474f8e9e4102601d6f926e52db65b689d398064d6217fc50b0e0a0bfc4e94fdb98124d645a04fc78076273a7c9c15d06d932266e984c080773e8c5e4803b150204741a2815f2e6e244c7c9850d019a30142668c0710723224298885b244e4a6c4914f938f025ecc540403b97e62f247c98fc71502302448c811d0a1a30142668cbf117621842988445007620e4644403ba44a0f7c066943107ce056409e803b003d32fe65f8b4087730ee40944fc797923e4c5408c091232015c09c8c05180e2d04366975e9f2705947e38a8124362514bec8f93123204745c88037064e05fc08b956b1f93036c9fd4fc79f8e2a045cdc78509b6047490d894512325dd441c97d9172200dca848b9b022e211c00e813d2e660564066863d191245b48398235204d3f1e0b294af00ae3e4c1934fc1811248d2540c16515013ef61a8945e997f4d649e786cd197d3ee6383870519852f7e19d870717be4d12407d29b101e5d427d8d3590e0e2f7a35cd6810d4e1ae4384852d27ba180c28f92db0ee248e4259927d06920f84b768503027e079a7d1c16917b53e8608c95009f3f11bc96b4f9b9bca06b27cbc5fb21d53e4e48f8b8515013e3628f86af24c92b9e1318ae69f1715a42b986fa9eff3504a958dc09ebf110c0bc4f4b88b24fca79ec46b2c65387636887749bbf02bc9684ddb821e597266bc08919ad362e04393649b0759a445d4d7f849e47c26bbc33d2fd5351608889088943571c1ee84a0973b01c46a241038616040a038c07113820bdc5ce4d45971a2ea418289b68cd303344df84690cd22e66075803501d1242e4df944301d52276a1883df1dad20767a5909f053a4212404c6290db30334234843f103a13fcb7a4669819a007c091956f28611736689947483cb3e5c0f281f91bb507966ef8fd0824b1a0436c4057a506015c6bf86690f0e4e446b7860324ea2c946c18f8f00da218c2378d450cf24f7428f8f7f06da23841489171091e) (ReplayFast.packedGroup 6 0x27fa6abc36f2aa227da6a1c5152dc11e56b0087949a7b470c20d842100820e4c657c53b0209328629e85470c11179e2f3871297671b3438195fc909f328469e81f11a851f3e6ab8aa089c7144c946884f24461f3c456814b09c658aa5c1c0211b812da63a6910b1b692c5604c959e95d314ec0f648158c2a2da23aac2071af104de09b8b8282c7218c193413782c6472c58a94af18221d54bec9377010e56fc54191fb01fa0dbc08d81372bf61e1457c8c0f0be21464381892117961c7c40a88af0a2e1f340888ae88eab136c57b875502ee52bc8fb8af8962b472c0b184db064e1e148318b1526ee334c04395bf1ff24da41b684b502364004a3a824f27692c560b191cb064e1e1402b8e7b15ee05dc57c826f1f6d1d466a8817f0dc7010c094416382c6472c6088c0d0dc64ddc8ee836906561d446078b1523c6582c59091830a2e353c0f686952d912c561b78369010e4da49bb91f103ae077c15685170b0a122c39884772002090c6da46e38d9a32bc371851709aa2bdc0bb8fc3293220c40bf4163981a472c193815d18223f349bb808706da0cac0b192d31ade2c84aa78bb30a2d058e193815d26ee47747ab836d010e4da4669805723e2077c58a85170b0a122c3a0872d0e7e57e423b90011a4e0124a4f81629f9b0c9c0ae8e7b195e3f340bb8af6a3f7136c8fd9377010e4dc49b4811f27b2010c7c58186a3f7136c8fd8755a93235449318754a3f7136c57b81771a7205dc6688fc31f4e580c0d78f84a3ef09bc7d351f181fe144c366869510a21b8c2c99383195d47b629e978a9b874b4c6e151cb80ba2f728b2c28d1d6d43a67ea828d21d143ae0799474a14342842f885f318b5428663d85f518ad421e0438cd30236093c85050638f0a136c3568e57199e2c526a2c0af110e046c08f8dde995b379467542579bd2095a5d9d3e50a2603fc34a885118222fa40b48595181e015c57c4b419ff608c481844a1889612824a8c9510c2e18545ac495198c2186c5af40d58436486c5948bfd128a035c06a803702f2532216cc2d90dc5212e382884a90ab13544a89716902b4f448b2849f893e418c45347518d2605a628c922080bb05a402e430da862205216bd7270a05058e04384d508ee058c09884b92d150b5694485ce82c7021c9548d4526ed01760b18a8302d20b543a8805d05ae1d64b2182d70eb25f14195830d00ba2f2c57b92e52ad11d66065811d244a021c6c5965901c612ac0b980b3116a05e216bc11d244a0174366835305ae24845c186e3110e2d023a8c2d50ea204741a98855069648941f3942b02be03140668b43061a01743668cad05ae1d645d94cadab661b34b218bfb0eb3098c3ac4bb380ba0b5c5d986e3110e32b21f3c179019a26fc1f342d582d20b5265fc32b2f890b5616a97c7182105cea31813d019604749128d8b2cb212ac0b942d582d20b52596c13f02c10b5684391f123962cb48f8811d17220c3416a91ed165a021c08e8b91244a0d4c18f83252cb24ddcbbd81090582461c0ef815f01c603ac8fb87650166118c5a18af921d632fc5fd51f7ac325a5400f84ef267d472e843811d17220c341a991cb063e43ac8188263168547c602e811d1722536cb2190eb205d47b681890eb9686078c5e5508796ea098c84390eb023a2e441a991eb869640ca8eccddf01d9473636e90a8a3974ddc0848d8b094e021cb2c811d244a14bc945801f267e0314277850101c603ac23793528ed714bc1ba837702f2567406684430ed6057a8dfc51b253d46e633981de85af0b5c5c151b3a49647528d8c7032db5467e3fa9032a32f19ac0734b3b96761fa212cc19504b1099e16d82668dc7144c07f86e294db15f4bb146978d2e29b28aac43b28a91ff667c92d6820702bc3fe4071820601c26f0c2bb1bc107f60fe8e7f841e39fa7c4d34f1f110abe1a082ae90f7015c43d4cf986ea33e215bc2b723b91c8e3678722a2a70af4add469b80521a6a88fc77f252527d628b89f4871713541c5511380824bd216ac6db05a9443e9ba86210c4a5c040bc9212a1fb0dcca3750ef897249aa875c8552fbd439e2b9974a90ef21dc3a346978db61a5a0a1cf6b02863b92872c429047e4eb2870c11d120132ee1a38224902b377c073405d82d201723fec46f2395017616a87fd00ba0b5440a8cba9fb70f7487047e5823a48943f24cf98a7e152c67c4f5f8c564822600d2550ee92b4e3bc9232902b2574b8446b186ea0ddc7af4225844a49fa16ac2d502c605a402e86b115051d569b486fa8d6305a460087550ea21ac408e8353244a52fc1a5930f2856057c2778501018a3d0c00f47558d62047426d816906a652fc87387552fda1df417b92b28eab0d2c4b08ff08d63518c09e8ad285ef1df436886b10d6a1a8491c8fa085ab01740b48c0102d2058c54190e50ea204742978c1508ee136c0b483532b7e52fc91282d505ee3f6c4908af917962bdca23870704e60d2c1b29463102a04f4916801f0eaa5fac365960517f5439608e816921ca25849cc50e7982a136c1408dfb2e52477429e808919c35b6467050e5823a4894bf688869163146445850b98116229260ac4db0d6a044c60a97c902524bdc85c46f582f211a421d46b189a61ac42d986f4a1c3111c99e48a9a50a5ab21c5c1110715196630c964e89c31964994888109c222a286dd23b26fd)))) (q (q (ReplayFast.packedGroup 6 0x44fc2eb85f7007215bc1c091450cae060c0d281cf2046000489a84171c2a501c79382df044e47a43f782751922092caf340018af6195c2aa83ab0b3e21b443791e9103e0b7c1be8f270002501c0c74381870217de05683ae8baf00bc89f83af020242c48a6864f015a00e42b78183034a073c81182290bee418457285d70c3917de2b780390306073c81182292a3245140108eed24523c9c2149238815b2e0c6a0402f875e040485883c107d2102420891351dda00bc2fb80390ade3854a8c8183228a073c811868f229a501c7938091015a0b7a347c1010bee0ebc2b780390306073c81181a5078210447768409226a00bc1f4868f1e4e0244a7680adac7202b2347c3af0782104492190b08bef0ebc1e084111a810ebe858914b075e451432985f70cfa0dbcaa889f88c3b49ec06d8f268bef452c85881010b7303840b743afa5260e06a8c8101a1620f041f48e510d4a04041c0913f08b63bb470a85df075e45140e583b30b723c9ca0394df229a408c114870e8b73008c048970726c202b21d7ce51078242c43528101070244fc22d8e15075e408c2dc914d280e039a2dcc1b10782116c776802307d2193c2ae82290fc247a43d987ef015a09d4047809114a23c9c1248c9088b70fa420b8d5d226a06941d6845b24ae451222dc029034a0744811804d00d61e943d391e9103e0df429994f4870315bc1e083e90812104489a8eed1c2a00a42ef845b229a1994a038f270096024405687b50f6220843db8f67228a0e042bf9023044e02ec213869d049618ea22dc3c108223bb4204913500520fa48e39145075e408c2ae87e10f6602b404787c2875f15bc0e891f4870319842bf85d90ade16e40e88e3b233618ec128869c831f063c10e9060820342c48a5810102df083c7764101a2961a94858938501324b54728816f227e19541e083e9229a175408091c5034a0e048a28551076648f4436887323d2210c2ae845b20461efc7934381834a0744811855d045229b48f484290fde3c9c13a802d192105be04c83c10816040496a914c820344d42ad8e5107820fa4080914503965cb47b396b9247904062ea86490052156c1b883c107d215a4a9291e703a20a24811816f0aba15f411487e10fd221ac43487bd103e204c2fb837d0702187438a868f075e11fc288914f090e4a3c08090ec8d4b39441e092931a8242c47ec81bd004e0fa42088417227e44d42b083ad06fa370441387af071e01ac793804d2fc2408a1e0d2990d4a0f04232c0390ade021c0c143c19a8242c46ea913f1fb21a946ab8035078245140df84650166022cade898e88cb42c489f91450cae1a9406d8f272532355cbc791350756280450495970cf618b4a95921d13410f0635280db1baa44fc7ec90b12532491c1e0846524823c9c89f914d0882193c91044658d4a022c79392990cc211948a68429246a2642923c6a51aae4a646ea913f0ac6036c01a9247191a4d8c6899154a48f1a9406d8f27006a375489f92991aae19848a684291a264554acb8a109bab1a940708d408d4b1a946ea92992162039c921ce152453027c3e14dd58d4a490c94c922908e23752914ce5121621a947769299248615bc8ea913524524514932914d238f19348e35229a53219bc6ead4b515c91a9692190b11ca24a64a58803f28823574830949f266a3c9c9148dd5227e491c1e98f2f26d60e7435285d90bb619ec93b860c8d4b15bc352860ea48f49040e8914d2046193c2eb842914d9375691490b1248652c48309299007e4cd479382210166025c6ae81a5288215bc6e98dd508e24994306860b229a477c995926b228a074493a955104b6267a914d0b1248652c48309299007e4cd479382210166026c7288d57248e44fc9148a011342115cacb889f1411491e8ea8f271aba0694a20856f216249948a6926b228a19bc0e8860d0fa24da448691aea4873504728924b2486491c1e9804125da3702923d243227e42c47ec81bd2532355c2b18dc11a263b5ca4f80992a56177c00f860b0082500cb5a898f931e11244c8524387524a646a090b11fb206f401380dd1e4e0e3c3d287af23d2215c92191450aae0b7ca7992471b81492e6a0924b227e39449148d571402565c94c8dc127e254aa925d2991a8248cc06e8f272486492c8a25299a5323bb48a5820f21614a6694994b127094a4e858914b04123f62941c6570b3949fe10e9022a4f710a49d65279a912519a935ce51226a5cb492752658cca4d8a927c0290aaa0e3ca1094f2a4973f642ab8e51216206f4013972d071e1e943d78dc123d2215c16f94f3248f408c900914ca487158c337860b0bbe3702536c55d2d2229b291ec64529e10fbe04883eea473024416f804f275548d60dd910ca38f072c0fa90610bbe008c1d8855529e63b5443990230f5a5c1ca6f8f2687df0eac1f78555238d48ce2b6935ea4530ecc1d691452f3244d2910c4291441487e0e3910ca43b0884830520f8b0a4bc2906c4352355482662a8c6906f631228ffc99f03c6276a8fdd6a113fd47de4e395731389327e4e38c9f133535e66bc91f1a3e20cb419a89eca3e3267419889b09f9b5cb48a24c9f865a2712645cfcd0c2a185c4d24b75a9a6322c22a8c9e902b2dd430b881496eb32dc30c8b74a397408c11390b0944728ec30a8a229f9b28fc4d88619144d35e64cf89db0676) (q (ReplayFast.packedGroup 6 0x62c858836f000201740b78b11161e193c228914d0f322c32151c18b02de158c11285850b96062c858816f05d211b46ae94b51c2908967288f270096062c858836f000201740b7902303622c44112914505be195c32687e7227e45343d68fd7082235749b18fd90ada009cb96806a844b3944858902303620dbc000805d03163c9c1138ae311ee05bc2b182250bb215fca508e3b1e46092c29984fd0d39062e0c58435227e42c48a2865706de000402e8e510766312c1e98c7102de0a8c6308449287a315a151d13f2162451432b800100ba0ecc1518c4a8317062c0b7847903a25f846e0447982de158c21a913f031606948588e5100020174811845b9f76116c8a6443582de062c858922901ba385212ac5d90afe10d412a863a831742c41b78e51000201740b7818b228a11e489f8657076631c462580e707a6105c7978c570736570223cc18b228a42c47288f27009606941b7800100ba05bc23c914d0c9a08bc9358c7104ea15b420487ef0f6e4084830809302ca02e223cc479212205bc2ec87dc88f3062c8a290b11ca23c9c0d2800100ba05bc8118479044e1674941864d227e4534725936283170694858818b229a08940e882e9227e193c57c42e982de37042ef85631a8210443054225a1623c9c8a6822f02de158c728804b0002017481194ed1d4a1f9c89f87ad0f76320c11285df0c1610441748eec844b05bc8308e150126104480a418b8316408c0e890911b81062e2bf816f0bb2158c793818b1e1a3c8c2a688a1248221dc475918d03d2466c11286369e4715fc0b785d9216238546e08f231141062e858857f02de17642b18e510a66171c45092410a3e1044204818b202605e2810c16f0bbe182a3eed0b102de38543ee8dc0a02b02ec21384729faf39447768d412e0e4714b9644fd9e1a17648cd839b087a13f4a684533875206c40b783c3190644d43d287a7005247a440f96fd0a660df41f492409f7708a4752445ba16205bca0393631b82116c70a4f85849a2b92725c3e90812392a752c64f1d49320e1d483c3071e00a489a42338466320a7b3c5391ecd1ef63de9259246113f690984fc8f3317642b188a10b1652843cc8e3a9ecf1504307479988ce4d0c26b8f0d09d61e626eacdd508a611246224f238ade5104791854c9ec7073c0714f5b80ba539212ac2550d393ce663c805d1475089631a8179044932c66468c931946111c6584a2b8eae28aa798c03901d93c8eb1e8876990744dc72483b122592dd66418b749e3307d47714f0d86ea0ddc84a4ae98ac62ba2775c5630b8247d273acd391b22081c67b461d8c3a3642723ce751dc212047754dd59892111c62f4ae9a4fa391a475c69f10ed1ef62b58fd68f33484ca5245b9a5f649a20c5d213268105be0c5914b270a42c42dc8247279a05ba2dcd293031616e40e89145229619d4858865315f116e69499385229642c41078eed0b5f026457495228447088c47543c1878242a484981cd1c5d156e0e6910683170dbc8a590b102de062c8a2914b2162194c000805d204616e40d2855b01b61674793455b9baa062e8a590b102de452c858818b0caa44fc324914d0b72156c2dd85af0b824a4c9c294b10bca4f3423187bd0c6d062e85885b90ab617048a5886f02de1714000805d0b82312c8589023229606940c592931e4e07547289385280e03748a6913f0452175422681008ab7452c858816f2162452c2dc81a50f32190c3248655229a44fc2bf9113226a4a4c0ea8e51235e0ea42ad8f27241a4e122adc0290ab60e3c3d3881f0be60df23ccd0b100020174811818b1e4e4a4c01f85690f3224ec9c291e7280e45349bb82290212031c4d54799a162062c7939385280e037433c418b800201740d2804f044e09d43f8879903153c2e1148ea5a3a21572723d5a90ed937560ee85b89aaf1c2495249ab935601745af45b9a04616e47239145216206cc000805d2296194c6ab45b9a162452c723867d0b7242c472391450366452c2a8867d0c863944949964508de475489a972d1ba9392e29a91349c8f42c48a5820f04123bb4a928fd88f631ec4bd34dd580523b526abc36f162132460d981af22092eee27797cc94db0134b8241b5836a441a528c18102fe14ec9f149a989a6135c8e7499789da4d724c8c4ef2719263e588805d132d21be638805d146521a65ae805d1351204e80c9057046a44ea0d5c1ab2f5a40220d5c81303563d8c7e148139c1606a471e423d902621a488281a91fa508ce11e912f0766391a118c231046508f61d583ad1c9508c611e8f0b04623c3211ec23d046e3fda436c86b1f760a3c798486b851a0a947ad42339e324054119905290d3528c40941c183823f4c70581cd1f85070643481c10386392a434d105038a38f2421c19d033614e4005818290435be43b6470188ee1c02409d01b1f0a070c8044225849608923f0c9ab2ca227e23dec63502f2092c9e247b58a5e50123d9d32702c11ec63d88f0d043a3c2a3d8c22117751c3e1d8838e8d4b1a24143468f807e011c211461f8a8e07b230ec00519ed17de810901709023ce22ebc5d521c915f66e88dc7090234821e0c3c11c96071c88243c18396072471e42239d4a088c1108f22875f08248a0438187520e420c7c3b1249d04062be861f29cd00be13a87f10f52019a000c3c107d242c408083af005e) (ReplayFast.packedGroup 6 0x13143608a3f118a2e1251fc517098a486c08780fd128a047426d850b236211e426888af108e2ca443092b702be13bc27f926f0a624b3c06d844506f210745f38a8117e124a60298929147e0bc460a8517098a1b046468a1b11b613445138ddb2ef20f7c231938128623c8e6ef80e8991b1314382850b02ca2afcbbc88f32db613446ed88af158a21841ef938124de4d0c55c492980a624a45c24bc197823186b3d8a789783117c2184bb392762e1222fc917170910c6218845f092312444e24b6f93da059454e445f8862014c59e8b4715f21334382850b05e21b04268956d114e22bc91688612b8a4d2c9378a7d14fe184c22f8a7a968f52145434a3f95b2059451f4b3d93b205945454add95ba290a218c053167a0c9457c850b05e22f4c3818bcf0d9a13342f896e1114e22bc9168861086214c43258bb319192cf6029878b15f231845b78b3d17812cfe4a0871c967b1c1417882af168e1b3426686c12ada1344453922d26b210c459f8b3d17df184c6034b4793aa11e45a34bc18a16306c57f88390be209bcab38bee96df2be41788b6f06da2f044234b6f8e0a2dbc60d4c618a160bc44e38be517c2133441c90e118c22ecc3ab4c8da1c2145a5b7c82b26ed2086b2c96ac83530d4c1924053991a2f2c1928053127e32347f182c3058a244c6ed9377272a48dcbbc812919d6047c40290672a3e447c368877f1f82223c2a28c8f10422c9447081a901c2036c6ef8f8716de45545ba4c8d864a014c402832500a624fc161877f1fc60b1488f891320ce1b4426d9377272a48dcbbc81292a3e38fc44784bd023e15146478821164a238407080db1bbe11046468f8719d53c5e7a890c10902435a752c26504de2b8a725c4c529f935c64ed81651519350e2378ed6988f311c01d4d378fea300a641d4ad291253e25d3c4510c32403258bc5f12a5d1086b008420959b19dc3b2867c955b017451b498182ca2ab2268c50b09a114662fa80ab0a3214c442d8833244e4e5c924438982260e224a0c68d0d222b3210fc0fd02264bcc28b405380a6087c4eb42eba6ee021c160918727b203ac071801308de47f210fc053043e376c1758367151204740af80cd02f251a2175c36d068a2a2210fc165181e014e02989d5043e014c6068bb502ca2a1a10fc053043e24bc61b8ddb28d2371210fc053043e376c0b282eb12c651a456a42eb9bb61464ab688af10c249bc5438345023a48940af942b107203144a0801e843f3034029c053043e27143c082f10e0a2744285882b176a578c78b937702520cac67595091f360b0c15a8d3f2a1a5464167856f21ea19f428b80e10d2226041758dea93031c14b1588a7100e5d444cd421f80a60bc410f89e513ce142c2f889810a2e044c29b939513162c5c4ee49818a161a4438d88af10c24adc937928d2f56277210fc05305e21c144e88c8310564e549bb821f0a2e240408e8ceb174e2602415c0fd022620ac28b4c8380a627440a6821f0a2e044c29b939519d62be45d3c50b0be209bcab389c8843f014c4e8850b0e0a0bc4415962b01fa22bc9ca886115f249bc4e44053843e014c5d38bb514ed2e9e0298781043e14642968139176a578c78b832b174e145c23b84d50a6e580c6758f891f352e9e38282f12c56229c403975114b12b368df851680a7376c405821f14ee376c40580530e0a087c28c8acd0a2e044c29b939519d62be453d85f1162f09bcab34acd85e220acb1580fd115e4e5443086c715f1014e6ed805310170d14390c11d1812057a029c21f00a62b3210fc21f02ca2c5c0a6852d26a21c8423b811309aa14dc9ca960319d63e240d6959503d22d0c0d4c1e304c2521c81781a91fe91c8658b95e306564d443c0814d0a2e1a44382851905e22d0c0f197531016201c91188a7251a1c8407e85ed0bea4e549bb8bf519d611bc130867d1ae25e8481f4b17843e05940a68af900a717c45d385170226135429b89011a2a4e547c48ceb0b9e014c58b81ad04de068464790cc974f17c423f869125e603f49ca9377162e33ac2e7826f219a2e9c86845158a2a503263dc0cd116a12f40af43898a360e22630caf917aa16545f043f586f6143c1fa4b6584e2098c4d54b0d8e061c1c4f543f587320fd2520ca4100ba31f2552ca2500ba3192525cc7b00ba28f24e9caad00ba260a27ed50309f925f68fd89f8885b31b46278c65085a316a4bbc7530e061c1c5e849518e0e0bba47bc2151f5123ae2ca89c890ef2a9402e897c8fbb2a7c02e89768f33377c212469dacf2292a31bc33d067629722f7c53b289d16764a897dc8a673e2c8f344fd97ca34dc53c4487867a2712068d42b01a111e638389d288b759e44c0443580ba5612174c5ef1a850a8e198957484ab144424342258a2258aa0c5cb6116ca2d8c5ad851102df13245d94001831642c41b78e5100020174112816f2046094c8a68255228a072c3268b1084ab08940c5816f2046087602d94ea82df08940c590b106de3944000805d02de06c45888255228a195c326913f229a03747c28ae3043a294c830425586de000402e818b1ca242c40d8822502de158c12a845b227d09560b785630002017458790b104aa45340b282291496032c5714225831642c41b78e51000201740b78225054645140e58b110c9a45343ed8dc11aba3852151d0b11ca2487c151913f044a))) (q (ReplayFast.packedGroup 6 0x8940f08a150a2e250426a85371a8a1c6c7c481fc82df01fc1788529181a087c481932502d24ddc28b88b70d1a340c167407f85e201fc41c90e105d6145c28885a702de30dc61582af160d169e28882f1146a281c157899482df1c0c0b78b428a530cf4541416f867605ba28cc11d1701031e06383248613234c02e893885872f7402e89d0818f0354161878909b6376cbbc902d150214a40e985b3018e227c067862d2386096a063c179003e031c184862327750b0e06a878900a60db451e835082df409494088b729b21d4c8238bfa81af014c06b82c302de2dba15ac98500ba2aba0b7c2c301ae05bc02e816712e505be16180d701aa14640b283250e06142c1788ddb056a27a436684cd10564ddc9ca8a4902de277228cc7030a160bc45468973056a2a6436684cd10564ddc9ca8a49151e166c38e89411522114c28c42c38586014c06b8bd2858706a487082c289a3113463142c385860c94178850b01ae145c06a807f10720bac5e78bc5055e2bc2161c0d712520474bbc84db26ca014c48c8914857306840d6416f8b361c740b7868d1282145c16789011f96046cb0342b58f12169a157c59b02dd01fe1a0807e81af035c19240fb9f36542c72140d7855e035c382805305e20ae426882b501f64dda15ac2b919d60abc26880d506da014c1a880d70e0a0bc42e880fb114e23dc16182b5126113462d380d48573014c06a82af12320bac08e891915ba0f9c9128ddb0e0a13442e882c5057201cca134add923228f61f38b84855f035c0298b3d1bb60d9c02997c507ce511a07dc82b15b9035e06a80fb055e28f406b4af5a68e2d1a498d51919d64714a8682cf0ade145c33a8eff222209444984a819a8e1bdc16292f6947b0d9c17885a71496021c0398ceb114e23dc16182c1056a4714a869519059e14e428b81a11dfe4444498c1c9035e40aa47bcf9b048607ea453c0e1114e54646ae867c914f3e6c6f28eb28b4f136c2d38529010e01cc67581a11f360b0cbc6452989b64da46de812881af035407d836d0f120abc02982f101ae292c0438073011233ac51e8a810a520b0c16082b5238a5434a8c9591059e14e429d96090ade358c0d096550a422bd449845298a1614a40f08b1d114e5b842f68d2b041e23da58ec807245a25449a3813b150d2a06382850b067a2a1c53d86cd099a5d6c2cd8b3f14f914a6285852903fa0cf4b708a7b2cd629fa51ec0db01c228f4a49825694971c14094882b168d28fe06380ea947b097401096d30209289640087aa91bb190433b40fb855e014c1a880fa83f707ec6d98d7c8d97162c33d45d185e204a441582c11c862bea07dc0d51bb60abca2f836d27ea0bac67580fb2f4a23743658f6101d2174433881ad1a7e24c2365c0d505d60db46ed80531b2a02cc76b80970136066c36582c305820ad4a9195252b220b3cb048d63175d2376175836d1bb65c4466c933511ba1b2c0c195190ade24c658e8d67036e07247fe40fb81aa014c2378931137e03a40758d9500e6542436582c1056a3574a919525238a377c29c853b0cee03ec32084ef176d1b2e3658d6892635c4466c88dd01b614a48e281830c02595246ec1291a520b043368d68855f246415746cb8cda06b2157c11d01aa014c17583e7055e134416282b902524c5c48a44d1823a2e4487085172c82211c1b381e321064104348826115f50abe08e82f1246e1e24a2f82c52a66211c3658b93055d1216b888b2d03cd0cc61988636855f078c956937f1722573c4c4407faf7a032c1578cf923522e6403f817b2371035e3169005113d035606b8c0f01aa014c06b8c1081ab0354192418b954e01744bf40d595f2035438180d700a6062c3c5848513ca30dc26891b0890b0bc4242897f146a17c4ae288b7244e0ba438d8941142912168d888a7245a2a0cae28c0c8317035406b8bcb13a2305428b87032362229c916818b15060cf46bb875317f6184c06791992d862fa42428bf481ab035c06a886f01ae03540298c351466438465c9043198a1e2c8b1890281ab0354192443193ca017461140d581ae014c870851701aa1e2cbde843113ca2d3c61b91b10c2e237445340d581ae2f2c06a90e10a2e10c62888b4b03174d645a140d79262014c06b84310316320402e8a448317035c2188a4b0862062c51280d70862062c6134a2580ba27aa0c5c0d70862062c51289fd148255a445d886121c220e451797d51419289626d88d92545062e02e850d144a31f4366870700a60bc48708839189e11642ca94bd2aa632fc0c54a2580ba24f45c240d781ae24c621889279116275a06bc43100a60474493878b01ae3334620891916f22e449e340d7924e10c417880d7147a30f466581390d9a2cc448c8b7681af04744808517144a30fc06b8b5104ca24c408e8ddb2512511c616832b1e95035e5fe80d7016a5f4c6194a25823a2a0451f8847135e057c06b80b52fa62892540c11d08f2211c0af80b52fa65f140668b6a924f10c426d8927254528fe23c89d6925711144594915a44a0f9c94244d1914e48b48b19344886306a421844919072282a218c43109a2124448a8b84925324ac5c244d188622f044948af9147e142c1788c150a2e1314360956d09a2229c457922d10c24d649378a811392272c4e6926113352a060b28a7b14fa29fc9308a58947f2be41788c150a2e) (q (ReplayFast.packedGroup 6 0x424a454c05d2b3121de28b8876914f125459046bb80fe1aea44fc07f1ce521f603f828490f701fc9f0432180fe0c82415c07f24ed0b4603f82d0859b01fc16642d380fe0b4a165c07f05950b2603f82c8864f01fc193431f80fe0c7a191c07f0645203620b92328e471c2c391406d80fe01b23fec07f23e51fe603f8dee8fdb01fc52747d58f0635aa3e6c0191b591bae3758ffe8ee701fc808473988fa21f20dcc1b91da91c7603f8a928db301fc73d46b988fa347a31bd22f1cfd188e36992c880a7014c9e4408380a6020a2e8c0532ac516ce18288b08b4f33e47cf4529851234ca288d3f91b6113960d987f889474fec3e194ba89233c345cc9446867b3654bd482ea863b01fc1b4430d86de01fe029831d00fe0b0a175c51f2386579c0f481e71b2a028c211853b001a2dfc1c942c583c626b2151c4452d3203341ef80e500fa4df20b7cb5503c6307a03fc07f02de05ce0b380d482df014c18e8c6100ff014c24a807f02e64abc0b7805d05463ec4162830d05d6216491689c513b255a458f430d819626fc7cf8a1285d7132c1608530858b518c09a80cb137e20e40298495255e124450789dd140a280c26687071f3e11d47df8a00854718b436c417380fe5f1c0b7807f058a0a8c41c817285470b140b7805d059e0a8c4ec42cf80ba2712151c053092a017438382a30a0e273a151c053063a01748fb8af900ba52f436689d482e701745058a0913ba283c46582a302e62b3a162c11d02de5de491b810f023a136c02e9225205a56020b7c053063a271c029807f02de4abc2868fb105825f141958053063a125441c8e4b17c214c442c922d17ca4d1c5e142c1888a1ff2157d7c50656313460f8c512b4a1ff4120c707125505be08e8053092a143403f831d2f8e20e406597c528c64894725832b09fe04f40b78be10eae569415782c104822f0a160d7c717c90906029831d092a20e47258707116652f41209698855f312c6288933183e1c1c4599285088a5a64186969c82df01fca31813d09fe04d4277811d244a20e40298495063a0bc491b80fd021e035c5d9850d24de216c3e3947302962f5c054937d08c605e445440d792662e1203fc0d702ce01fc06ac05d12e101fe06b805d138a014c06b80d500fe1de408e8b9102de098cae8407f80a601748f880d5023a2e4424a831d107228f403f826303c647aa03fc3e7134e26b44d889a1098a141c38386cd1166114c22689a3134a147c30180cd2e5e01fa06ac05d00a6125406a89e7133a278c463826510722e144ee82c113d10356029831d092a0354a98816f00ba2d9458f89cf055e2be4160c50700ba16549379567174e217c2f9888525ce272c5f789cc855f20e40fec05d139105be02e899a81ab014c02e91f1023a2e4424a831d10722d9451e879101aa57444d589a71362268428387070d9a52f206ac05d1e72290c4d681e301a9035e029831d01ae06a40b78053063a035c6b888e3092a059443b81fd155e54c443d877915562a8c35c8aa115da49c43ee41fd80a60c7452e81e302720bc431b8951101a4a043e688b7268e2aac26d87d525ee3e3407e9473154105be029831d01ae05bc0d4d67912e905be02982f1063a035c6b8816f2a62125428681650eae2aa452e8aab04ca078c0d49289097e5dbc197919f0ee506a61328a9f0b2a1164ab38ba70bda17cc5518aa108c60f7c28f8d3d260e106c97c906e82df05bc4cf91ff13f227fc6bc89750e0e4d6409d969a82df05945578aa908f2297206bc053063a271c029831d1786014c08e80d7107206a40b79225063a0bc40b481fd055e0564277813d05824a2c94280530ef21c240949369058a47f493487450cca0392157c053092a047406b8839035205bc178831d02d207f45c882ae8583014c3bc831d0d710abe029877910f60c740f182af05820b3c226907308de2f5a167c0530ef20c7435c8c42858302ac2248eb501ba41ca157c0530ef20c7462e8c450d72314c055837b1d6a4e3c83641fd80a60c745f241a99072035c029831d092a05bc0d489f513f227ec4f7850704ca1654ab38ba70be627cc4f880cd07be07f20d4c0d700a612543ab850d02de0c7408e883917c206a4066815909fe2f540fe8241823a489449d80cd02b204f494292a3025212ac07e88b5265a315a0fec26524de559c42f85f3110a4b9c309843f08c62f5a0d4c053063a20e4b4c94ad10be22140d481fd15f2099430c92e683fb014c18e8bd8835320e4029831d17a905be029831d167105a6286852303c61c1c19d81391726254425186cd101a4a04626886109ca22dca6583db0ea62e7c63140d780a604745c8831d09b648dca98936505820d2c0af80db164a1ce40fd40d58e0e0cb4131861726b222dc45c92810fda49741208135275101fe1ef84632ca650c46ef405380fe303c06a807f00a6307206ac1a900fe275c06a816500fe2a2206ac0d5123201fc5f140d581aa01fc5e8807f00a60bc46ed80d713ae2e4c3668c1881af0f9c7c0944681ab047426d81312ef2014c08e891480ff01fc02980d7182101fe03f8324818f563444f967f019e18b404391c31c02096a03fc0d501ae031c03f870300a60bc40b78c3713ca2a54afd932502d222dc4a09227249230ba0b7c0d501ae031c03f870305e205bc51a88d312fe04ec19e95c5116e4a0491389512b86) (ReplayFast.packedGroup 6 0x1114b4c80cd02be05643b284ff087d051616c86db0eae0a543c9870900ba188c2e797c7099a0474286853110ba219c41683b90d1a215425281451cee3dc407080dd08e64ae40af81590eca4c82252cf6b028612049c7912e87731b7c25283b917a9215628f874d06022e443028f992a46050a3d0d1d318f51e1e16c86db052a1e443b5c07f0db601749bb85cf1eee188e58596751895117e17e8b9c85b30b6414a83a780ba2f8216cc2d908be1c243bb85b281cb047491285890872056409e92850fca51d43d083a701c9179e93784590b325a222d9c11d2b7e1b4426d88390dfa486471f445f852a01745f082d9052a017422f84db023a4d94096807d1f8e00741b994cf022d0b6614a805d064616cc16c811d052a1e3c3c995bf1f061dac5c2811d26ca558428c813d02b2036c0168a908b67017451e830505fa136c5d4893d25450b66000808701120b6463c8c4d15f6173c2cc914485b3136c03980871ba60474297812d0c46068448b8af3170a34447cd4295852a2ed416c44c3a9124b9a16cc11d052a0d140af80cd02f2130c4898af9179e2f1c16c8ff108a22dec28b80ff2631130e14a83452bc60a54261811d068a057c4888295068a244c48c8787023a057c06681792e3e1404a2e8839027e04f4b9b85b3099a179a3c3c11d02be03340bc8087149e4dda2f3c5cf09de215494285171a52212c57e45b3823a0a541a2815f2e3e13bc489973718321c1442a891c8987250414a42d9823a057c6ed8c08852b130c043829481a30d0406842958bce015c08e8919244a0f9c44384c3052a246403e85e709be16cc28b82d9148203fc5bd42d9898a2a7c3c388791712500416c48799096240c5c54787970e212c60c45b387ce0caca2344df864e52ba14ac4c3010e01fc1b48341098654242f3836f0f1204744808787108e0cac28b83e71bb65cd441c891502124c5cab580b501b60a545e38bcf178a137c5e9429584ee2a7c14a91cf10f216cc60c8c1d17da137c5ff45b3ae9e0c142d992812b1217dc34888b7045225dc60d4a9f95f62bf44818afe8987130c5708919023a04a409884d50f424f6402185e7153e068cb494ae1898604a42f3807f02120da41a09659023a48941f386cf803e031407593b508de02ca261c9190bce2b8426180571525130e423832b023a04c426a81290d9e1e840cd851701fa130c4a285e70f0e2bc452080a902722c0c60c8b8905fa1ca2581c84b25e62e1a570c11d0262135409486cf0f42066c28b84c3128a179ca15836d28ea2b841b68af18a1a03b422286731a522bc2570c78716922cbc4258b368d9f01fc1b483410d9e04a408783e715051b3e4a2811d026213542f3807f06de1e1c1b483410d9d29065e78bd110922f4a3b9c043153d179e57c891907ce047491287730bce2904bbd808726ee24249ec80432fb62a7e29c81869213002c00a8908949f057ca238043230d29062f388390b9e24643b98a9f148254246a881ad149e2b844238aff04ca11e45848f4b160529062f388390b9e246408e8b910ee62a7c098812909aa47745278847160a2904b478b1d022e00540cd8e0315fd2c16423811d0262135428b81292d1e477448c8b9114822c7408b80152ad6066c05a80cd1c065f4c23c8b04963b00f49fd4a4186ce29040b14b0784ca2e9a56ed3d9230e077cafc81d7032e0564555d62f25bd1dce6ed891907ce0474912807f153e14343b9808715564a14ab580db15b92bc657d8af12aa62bfa576c64521912b7608e8b91159f060c2b78d16955724641f38aab024e4a8a555c07f126255ac7168fc88ee7376c48c83e7023a48944808517098a01fc09480fd02121dcc00f933f018a4ed407584450a62216c2d293ed0d1a4b7c20880b28ee704a40848ddb12320f9c08e922500fe1dcc1638a83003e3d8499f8d5d25bd1dce09481091bb624641f38a83098a33640ce80eb0a861114143853123421dca54fc5e70f162a4a54cc11d0a5e04f498b8159050203342a186870e712a560a281471cf92a4e193836e95074a8c255811d244a04a45cd925e8d9f210c0ce85431a4624ca2f3cadd0bce136c08e852f2436251401b95f70f0a188c48c95bf244a34440f386cf02b2140409e81170d5a1fec7e086f68d9f036c0fd45e795ba251408e89190bce056409e89148bcf047448c83e7244a221c4a280db01be033448c83e7023a20e4adf921b006e14bc08b94472e321b3c2f38521150610942478393239e208c29d86f727820d9c9fd46cf89b6150c36787388bcf036c01b95f71522179cb00850295230c9c6a893fa950757cc52983271f9114566e08da51a81126e28a849b0d812a063bf876e8cd311a454084bd024219a2540c0cd244a412a249c51f116a12c42494a4f86da05741b44a4184ca3d5a48ec91d0a2d28f602e8c25060a2902504c05d18da0c146104a058c061d34b7c8d16936313bc92d49ab8d5e1c2c386893326da05f480349a180ba0c641808c26930b3b7436e8f0692eb588c886497382f60b4a4a8c195048e30024a0c34506391676321859c92730744a8f45b98ef216e235cc4f50d7118de1078636926701fca53493180fe55fa495c05d2d09048e78681228f3b01fc3ce43f5888e0fd2435cb7519610a7e14f886a925301748f8416380fe058a47bc07f026d063e0e5818e9167154491e48b186ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x145c01d8697079a2b6c53a80ff05fa4a1c394931914aa02a42229670879b131401d850d10964bbc4578861256e14c49378483088a114453483791f7229aa1dfc16f043e046428b877f127e136c88f906715024dcc3469219077e0f341808343023248647e08129000204c43fa8d6f0e7e046ca3a8b24879b05bc08c9219007629d47e082fd064e00021dfd2ef115e3f0495b973b0251087e57c816500fe05bc10f82d98ef60dba10fc2d9043e089601d8a88843f145c1608705060a00ec286821f044a4e5445788610d8d0b660b7877f061905be0b2823b02de145c16c816500762a2c57c82c1077e0f3401d8cbd14c603fc2bb9318879b00ec9fa8af5116e1694958847914ad0efe160803b0a1a29ec8d6869514c50ee61b6834b82ba0c9a16cc16505b200ec54542d982de145c03f84c50076143416083cd0d9a376c383807f06d20caca1c8af9088a1b34a5e8a7b09b20224a9e96a3147d0b0601d8a8682df0594160816f0a2e131401d8a9714ca2a749e88a9b0f0a333cb148f5706da09bc52495bf02364ab41b782d919a6090ca3a873f23c62c9216cd3770db20efa160c16502de00ec54582c10f0a2be4667803b14c611e452c836f06da3d5c1378a4726ee421cadf42c18a2e131401d8a8927a2298a0b7c16f055f059411dc03b14ed05be03f816f0f0a4b6448693d50da6248a0b7c16f09b6376c816977902ca145c262803b15be2b6447983050d822afc6ef971d158a4e047f9416f89b6145cbbc816f0476216c9138af902ca00ec13b423b89b640b46ed977902ca145c262803b0a1a14c4222823b11da4e0400f95bd156a114c7918abc847714342628531088a136c81697790e0e059409c84750076148ca338459047622dc42983db055e033cabb8f0d01d2377c55842af80fe00ec1e64277aada2a2211dd35914fa29649308a7a82df05e438381650272131423a803b0a1a148c6ed902d02de22dc45d85a5244e214c43083db04762b0456b8fbf2996007c1828abd156a02bc38f93950bda03f420f423b8a1a1314298844502f2059401d926f28ce11445598abb011247620b7caf902ca01fc01d8a7f06d20cacbf54169821e25ca072c7770e1203942d9403b80760a5402e8bc2828b114ca6340e589b6443c96240d7a39e123c165403b828a19a40bc9709107200ec0a280e501ae0a5402e8bdb0cd2133414a8623094a117caf2403b828a039433480d70db60a5408e805d08de169c18f8301172200ec91595a30d8644f482f816f03c65af201dc11d028a2e4414a8301063e01741f4803b08de039406b8139047605a439480a92ce209da0b4c0d70db6051414a805d166605a45d542778a3e180c502949911c908ee36d95a30d861e348a740e580fe035c266811d244a051409c82950a1a017416c82af2f8e4a2c404827701fa043c0849447003e0cac062933f05820394623803b18ba2d6c5048c6d0a621c1442c8fbf0a4a201c11d8d0a81cb017497980e4858313bc03f877913620b1c28a4277828a0abc40482d900fe035c266829500ba2f5c6ea946b10b2201c094880925160474912805d00ca01f49429731288e04f498b832b02b209dc05a80db2e9e10b43bc8a95227d0abe16c80d7099a1b6c08e9225028a0a54286805d2f8256942778501027a3d0c942812901fa043ca23832b06960abc1608bd728724cb463742d980fe035c0a28295023a01741f4846f0b4e00ec1808b9105b24a2c404922b077203f49798c4f18ca2d8c2269330877301fc9bb812900fa04749129285027a056406d8acf27f50b662d3811d244a5f041a583e72e71039662d932d189d035e41c814501ae19a40bc970881af0a5402e80d705b22f8417e81450cd205e414a805d09b603941dc8bdb052a0174252932d17a9129602e8bd6877303f454c87e481cb136c3348179052a0474297846f063e486c2d383b90da23e843be80e519110ee6be0834b09de13fc09e944728ea5cf216cc0d7052a0a8e02e8b7c81af0a5402e82d90546035c6268c6b265a316206bc0d707724cb449b8b84877324d45c242a380fe04740a282950546136c1dc97c12abe22321dcc4ef0a023d0c5c242d9852a017408e80fd246e2f82151c29500ba31340a2811d0b4e11bc5b08301172205a40f18c7f20ae202426841459072129414a811d244a051402e8ba505fa24ec16c81390772221c14a805d18961d5cae6872901fe315c05493190a3e0a8a252c83909490c8e19187930001188e02e8bd8894b0b640a2811d244a0a5402e84a50eae245c44344a580ba0a54286845f24de2f5222fc05d10b616949588b7c87731b6c02e832308be1e4c00080870b9e188c8a2414590721dac36f97c7094a021c0d2811d244a0b6436d814502261d5c084810f01fa01fc2668139052a143402e830103ce00041dc853110b61f1c2d2947302964fb496780a90d1a1e1c92b86dd1c791e1e6c584ab010e0474912807f0f0e24d45ab801f1506078c99f8197155641623c3c8b502f25ee236fc4a505b21b6c043807f052a1e4436f476b85b21b6c252808700fe0a543c986df86020002252caf900ba143414a82d900fe051407e86db02261d5c31185cf094a1b7cbe3805d06023a9485446df8db61e44be095a513621a3442844a58f260c048a241458f0e01fc16c86db052a047402e93770ed61e4c24a81450773) (ReplayFast.packedGroup 6 0xa8431c877f152520961ba88b511511fae464803b11c50f9e49087eb06ea05e4b3f928b07ce3ef447147eb86ea05e4b3f928b07ce22a22bcc4cb28c90df61098fb68433004429f8d17164a01fc0c341e19c2a5b347654119823242ea0bac855270a410410090d880d30aec084811300fe01a4852837326d6035c03d8dde80d301fc1be90ab21260b1c8578175021202a44128f11104e01a422280e11c5e233c46f80290096164ca9281d103c252c40338ffb043211bc3d287eb23d22be444094ed0cb901a678890a71e1a01a41f68e2f2a3202240439285215202bc2bc482780fe424c16382bb034a1e74a92853921520f040db807303423fea412c0db01ba38bc853869b075a209441388730f5e5e5c03790a9034a54921bec07f058e42bc089803d072a357485281a5010e157c717802906fa037499a90a707d20eb4908437d80fe044c1ca90a51aba021c7178029058e42bc2af81a51e22012c03387a7103e230c1f4841106fa0eb485348c380fe3c446ae80871c5e06940898395214a424c16390af007a02cca5888c3012e2394321866d21521b7474a48e580fe36446c988e521561834a59873723bd239646f951901c2022485490a7075619441f68c8691bf3c4471780290096233ca9281d1034a3fec3d8921700cd233e717909321520f0436e8e950be6495a461c07f2161228e1f091df08350cce1998a5b16a60cdc5a6433391460ccc61448a3953a0cd4546489b8542038a44ac4cd1185223e229930a911b1e04549488bad8a1e323a9c7530ead21e610681f720b2417c36e904890ab4e140f9820d20fd214e43785f31095214678a8f1f0dba3c92425cc5500ba28523e3c05d14211ed6612805d13d11e560b389b685fb2e8c17e8c2285f70c4c17d830713b51c4605783e30e211e1e571805d130d1dae3b590c5219a191c867476b8ed6194432590d48ed72bb48634757919e193c32a916e8ea7193432b91688e9f07cc73684811d51126610581ff1e76120481a433b84ca185c0f1935906764a8216bc51d08ee4fec6da8db7015e1cc4393840705ae1262394d1c3013200840a0910b1b422dfa38cc2771f32365474746e1842e436236fc1ff20651b1e64785631f811b06a5d8d951b69125e8a984968d2f00fc68b4693862a0c0c4da44a5813e1292343d2d308de595433e85b723cd14367f7909284770af411d44878ad246da0a2c1450e06142c243847f93aa27244e584cd283656e20a2ca451386290c4f68a0f1436142c94a919d02890b0623f82c126361432311c19703ad16ce9379467140115de14f93188a4b132c36045238a365e52286ccab19864cb464e431784d23012112c225062d0a86067904e853f2be422c89c882a30f7c0a8428b9eb20a7c150828b1e59127e46d80c712c10a56608829513b10ba6174849f0d81137e2e297c31a6a02349b5943489a30fb438c44a58f2a07ba24dc2811bf61a1c37c448f8ca242a2241c2ad23ba08e203cc079212d11d616980f30595117e07d8136885f0bc447b442d8956228a20fcad1018e260a1edc4f925c616243da438b828e3b1a1c4c33b13350c5e09b831718720bf45de4317862e0c145cb430d922226d2160cc9b19824cb465442af85060ab213bcaeb15de2efc2cc8bb082870b4c0a182cc84770aec8d9849682870aeca4140fb81f600ec44540fb8286059415780fb047609dc01d97a52eb629ea11dc4cd060a08ec13bc03b14f903ee07d82c084771b0457c40fb8076222c11282af018e305c08c877f0da2059449f9067223e1a3490c80fb251608ea07dc0c701f60444b2e4225855e059411281650286137c57c8305027200ec13b830d157e126c3608ac5099632f455c430d860a00ec53e842f0d8229fc2658cbd14f509de01d8a8b00760c346828a7c84770bdc49f414382ca08ec0b2803b151209dc0a180c70db63e5401d850d08de012453d8389252a1a4c45688670dc2107c52343898076031c1c48a62828709dc06383050db63e5401d850d0286012453d8a63252a22bcb308af88287135403f8113120214dc8169203023629342e78ddf028509de0b280c707b609dc01d838b150d107e6a2967087171e0460b838b127e419cb7795e119590f6e13b803b07b6371401d972102ca031c01d850d15aa012446f43db818e305c3bf811920ce486449f803b0a3614b49e59373018e226c28d803b1f82012444a8d452552223c0a0809d276903ee01d850d25de2a14457886124de29ec9d98ceb030a03ea060c0c101d109de13b84df05810e261c584d500fe0e240898537030634621e6c20f214d0b060b282c084ef031c13b81650076143456c8a9d15be55b44578861009249bc55c427782ca031c01d850d04ee2a6c54b91b1115e21849378049151d09de063803b0a1a2be40248a7b24de216c9138276877f54cc37b93d524b10c3638193f50ea6185c52c421f8a3e5a32087c10f025200e401b82d2818f031c157416f80ae137a063c16502de015c063851700762a2401d84c51096298a063c16502de5edc0b780c70f020c32063c21f02de145c01d8a89007601fc1b4835106562a2c182803b0a1a2bd44818a4b117602244308ab72996031c561421f82ca05bc28b803b043e015c544421f898a212c0b194ae82df0abc0b28af9043e05bc1df83cd00761decadb8a5903c609943a743cd8272)) (q (ReplayFast.packedGroup 6 0xa66a908cf4851b01b4592421580da0854592821500da01fc7c788e12a8e0a441479171109e17348fe8327012e026c3968b7f1a5a352c0fb8d30842b0ee414d806d06ce0c9c3a0872d042a0a6414682ab179a04a2155ce8305623cda146c21523863e4467482ab05190a668e18d2f1a620a64146c50301465c9c1a081e6842b0bb47c8830d051a08548b28eb8851b422c146909a861b081c6c242ed9b120a62158c28f1c310aae6978ec919cd0a6e45f8f9100da253c15582ed0eaa3b6c14d8e8480db01fc306815d0e5e1d0c39f886300da177ca5a966f23861f0c305941d1ae61fec6c0406d8c1a0c3439f815d281e218c3a1872f00fe0ac443188bf02ba01fc184806d0b9a12e49449194861b01fc1b58b4527d101b645f830900da29ca158d17f05610c267b48f6e85ff00ec0b28abe85b31444a048fb485170a2c43642d7802217642c392e30a9a1a043a442b3977226f401d8a7102ca26f214fc4ed286d09de1d180c92b1d087e10f805d2de1087e3ca896e843351dc34b817e8337066c7b0884300b63b5c6da81a3882203aa024c073043204a201bc1a309aa012401b851d10c6395c9fd944d1b6e36d423b89b30076370439382d726a5068e14f8036809301240928a5110c6068c6ca94bb14a6038a0d1c8632ee601240928a5100ae02242e78718824b4ddc043821902f24f643b981a28093218c10f804926ee021c1b4824302f10126092821f0bbe218cbb98057006e0a7ca3b851d09aa1e8c30580490b9e09dc0108e8e843f049401b8863032a0a7ca3b84770a3a13546e08db727f61c9c398944d26a6105c291419580224ddc043836f2c1647749b481790e6e1c9c3988db727f6065434585a1043e29ca092c8632ee600dc14f812509aa395c6da4125ab6e246401b8863053e135472b94bb1b42135428e8099289a2da405980490566026426a81ed0e521504092873885675b0c31881ec853f031c4d94295852a2e8a01bc295174626ec01b886305b10a5602e89ba84ab27042d48a7500762ef210cc011002624220bcc1dd2302075a01bc13706022e5a00dc9330f3a5da40c140178036275441c80168037006c00ec0111709006e00e883900350076489829480372be400d801d20c627144e4829f13ae132c2f882fe803b004490d8945006e047408b80f1190a056405a833b1389006e0088af9002e27544d9829f190a305413286172eea145c64189d6802f004400b97090a2d005e00e801b0d9a141c00b401d803604746ed94bf0a2e26cc57c85070d2a46b44e4401b80360a546ed8011023a5c7c27795af0a2e0d140af9737064e003c00686db04fe0c34361857701fa0a4c59587508037006c14a86db023a5cdc1a28327240a057ca15830d04fe0074068c4d50022146200ec011022e1b0c1498b2b02fd006e03f97550529005e00889c515f227240688707071252f2008c1790a560f9c008801b0a3a4e4c44b8017003a22f426a947c803b4e4c159801a802f005c00e40ff862604da00ec011003614749c98897125a0c0424a8136803700441f38f950036152429f860f293e257c4698947063217d405583271dcd006e462801780765532008c0ff04aa1fac00888c1002e017446a83e701fe08643c9853f0986152430380111182152c35f817906ee006c86f917b0ca645dcabb961880370174184401782f20dd4b3f4011843203fc00d8017002226fa00dc017098605e400d964d11ce03344df401b802e1bd400b81790c5203fc10c83e71116184c2e8805d04aa127c2a5853f0d7e0dcc18488db22c223fc19a84d0802f09542e884cd00ba130c00b86130036233446a826b24f22f2200dc0170c2609542e884cd098608644b2894d28ce115c135885f110a55c432e92e711f6164c47c8942802f086407f86b1087600460bc8011003a006c00b80cd2cf255ea21dc6b108760f9c07f82190f2614fc26185490c0e17442a586bf02f2151406684670b8e2b24b3c917d0d2223a22e8c4c304aa0f9c10c895512ce252c26285d112c6519c42d92272ab224ba2e8c25507ce05e44df80cd11dd130e12a80ff0fd620940bc449f8432141c2858956861308641f38011003a006c00b88d911ae1a44ac1425581fe0c22120c6dd21ad03fe4628219018e257c18c83e712ba241c28b854b0a7e1afc008801d048201fc08b890f030e4ac407f92231e6a138c45682150e3509061208219018e257c18c83e712ba241c2a5853f0d7e15248a7878112b61824b3642418432031c4af831907ce257428b84c9120e14fc0088137093e095407e85d126ee060a10cc24100ba08646dc82410432209a120c2192c3622f210cc24102f200442a4801d06ea006c29f8017116a015c10c42418612130c1f381790022007400d80170076236c46b95830d9a133428380cd1e1a47dc12088c68987004400e801b002e2154439958311a62324283888107ce235c266817906ee0dd44a488c1116a0334945924d088623542d988cb0c2609ac261488190aa21ccaa441e183c22b92439d73711322156a4a9737104f031c47a46398c720d841b191068c7342ac1af909a8433182ca4f821887cf18e4a4f83e70a9214fc3058011003a006c00b8219aa4e086231cd39307ce05e40088549003a15142318f0d08760a8431c88270a3e225a413d39302f2118c21d83e70a921514008801d1e1a) (q (ReplayFast.packedGroup 6 0x4dc49bb8087097e478c72d891e825b01b41b4836f0eca1e2a034c60d00da0da40168353050a12ac25e84bb073610e4219842d025a4dc46a8951923c608b457d806910f221446cc914122724a0c80e428580da0da41b787650f1601b41b4860d007e109c01683530db6136c81680b3266a023ca9680e126d214cc44982890f620a6c7909107050a3932140c60d05360d4c14081f31e1e38a482682858096200c1714281a13640ec86b908b20060b8c17291d7297108b67c592bc82ef265cac5416f82de3f4c1d790a882df05bc1028213219905be7f5820d1f5d014e0f98e04805b0694029836f06d200b43a88ddb030614ec2b7856902de08b41408105050a05dc15c9039040242a215cc2b904023fec0db88b0857340bc0db8ff482ef426c0bb90cc850b0a140d78c910366083488a4285850a40a40e4900e850b08340fb8ff685030ae468b422d9a5203846d5822d039206bc74d820f205108b610a81b71ff6400c10b8e96842b433485482171d85080e00887988347080481a419b8402083481b4177836e400a0b7c02d034a210c029802d034a1d446ed818306d214e46bf91c50ae63f2c2b4832b06860684a85902d078203ac26d84450a2e049c063850713b2275444a89c4824f27441808bca805b014c1b4802d034a049c6da94bb013207b429d854102de17240d682430d8105be04c81a509b640b409881ad0b963f0494490fd025210ec8fe41318486067a093c02d034a05bc6478127026206740d641318022183464791e50d8e158c2e584db026211b403d92ff0236247c00f4127805a05bc3068c8f00a60da41b781a506861e2c26d902d034206b492286c70ac622842e585df0262096c97f812682df014c1b7873102de120c01b416f80a605bc1b787370e621c9cbb9802d034a376c3fc8475059624cc15096650a86503c4b4948b035a4feca8581a282df014c1b787370e4e5dcc016816f006e376caf3801100a600b40d293fb21de4a242e781ad2a12066a0b7c01106de1cc414482ad04724c4c8bf93fb281e35148754053805a069436c83b906ce0c9c029873f045a085428f872f10c605dc294816f0c0a01fc02482030a8606840d685c909b6126c39142038022080c1408ddf1c1e03c445f422d834a12e41a282d5045905beaf38d3b2915014e0d286d9005a0854193851f07720d9c02991c302de5be4668833c82df090c7cd4053864e218c0bb83b906ce069436c8a60805b0694142807f063a376c1b78781005a060c2b485390a7615bc25b8053091a09440d08d171a8619da029c28500fe0c741b78781034a00b46ed81830ad214ec2b780572c12153c2b991c51f960cac0b786431a52335404480531a2e59548e181ed013e145c29080a301d2140c22296352b22127c07e89d10583141c1608b0d08fd014e008828500fe0c741b78781034a00b46ed81830ad214e429d856f096e34a407086770496022406d807319aa015cb04816f0a7a153c2b991c51f96190c28b84d1050e377c029852114e658d4261849f8a2e01fc063849f181d13467e5851700fe042426180c7181e0c64ac48c910bed130e4eb89d50d2241e4b64859b0606277225bc011034a0d440f488432e6a345c69486412a51127e18c86911b22372468684e51abd123629c853b23de07b21e2c3190d250a160d28751050a0dbc0168368824f046c150402d891a049c2468367078a36d404c81ed0a8200b433981ad04860672016c02d01d50f163368671035a0f14075448d86ce4feca5d85df0ce20ae66ba81ec824f004404480730f120d9c02b80e10572006423e811b110e049c6da81ed0bca5b4a093c0db0f120d9c40686630cda00847cc81ad045a356c0f281c3039238040d0961d1f563ecc78484410a72150c6918127075610a400d8281117e2eb215cc01100e64a146ef80991b6a19b47b382b8887712f4257930081ff0a2407f4315862a0c1c4fe43e793a617d41d1caa100ba25e2198c3312cee2aba1b9d6991892317c2278c70854f3d6c153430982ce21da16cc05d29fd0a9e671896a8507136c37d420390520b6418482a9054e45fc14182031e550bc617883728713145c063857686eb365c4268d1c86e7031c47b436b9e0e3bd42408e7c850745fc1418f3f1e8e003c15393e91e510d1625484b70df10c36624805d140d07ee9fd836703f50a1602b8326840707d4734406d864e004410a82850f2e14f4021807f2306080c1b5830d02c601b40ae8345124a3784acf80b3114e145c1ba8373018e285c2f98a3a86eb1a541ba8dea86ef1a5483c8e6522fa324a1bac1f71ead0a169bb8203842a01fc0bf800f030214f43fe968f06d60c340b1806d0f360a146eb82031bd90dce65285f319890dae008821523c65c8c006900b001e2caa1a5c20306960a3c31b8f3a869737c475042039bce07dc101828f1d6d0d164538d4e85db375c1a2828f05d90ac6158834b21c60a7488d434b85620aa414790f8868b422c76781f520890c360b1821500da0d2c88e830d22f6478c8de8f7d051e43ea186c2a905223df46f090fa85db379c7a242b19ef63d741488f64855728941714215842a058a14dcaf90be617c45fb428d891a148210ac29b051a0854036807f064e344c0ae828523821a243a2851d0b9a213c8b882a911c10a6e1468215020a151c689887c851b01fc10a8d4d0519) (ReplayFast.packedGroup 6 0x391c1078f6d226212048a443bba2723f4410490a687731794024401180224baa1d7c01107b50e360088998871700441df4389802225421bbc01113550dbe0088ae886db00443de4369802216e21b3c0110f650d4600890da868b004465d434380221f9217bc01105ed0cf6008902686770044605431d80223a2212fc01104bd0bfe0088dde85e300447cb42e980221f5216ac01124b10b060088924825f004409742b980221baa15bc01128850a6e0088ad2850b0044b1e427780225cc212ac011264d093e008977684830044877422580225cfa0fdc0112db906560089626832700442d84179802256a20b5c01126d90576008935a82970044a644145802246a209dc011277d04e6008930c824b0044443411580224b8a07fc011247503ee0089284818f004408a40b7802249f2034c01124a9015e008918a809300442a6401f8022007a01bcca705fe286a016c01104824ddc04380fd26d2012400b8057077622340168069016e376c29b831d0212145c19596ad006e02a46068c0f0632138a05bc25513760c6409b4069802e015c024806901f626ca034c02d0482005c02b888d010e4da41dd937701fa14dc18e9051018e145c195844508e211bc160402d8022090400b8057111a021c9bb802d06d20d44092811d1bb6042491286ce806f28d451b8849147100b6120807f0249005e00880490482021c2d0937701fa058c1b78369002e00dc0168df3024a376c08480690a6e51a43bf87650ebe145c07f813b0152377c057813900f65c9c07d8e0f0d825bb48f1915f02fa494c2a6819704ee07742c9814516e6107c6638cb5016e325a0a2c3192d92138c5638b71192a32cc05b8cc4827703b40718d1708da323cbed805b235d04e60088241010e16840248163002e00dc01683691be604946ed853706de01a43af80ff0a2e1d943bf946926ee04246ef80af2e4e383c36096ed23c6457c0be92530a9a065c13b81dd0b26275c09c89e513ce267458389e082730c0cb648691058a26b458b8a3a81ff183429093531a2d01a61a897d90f1500de00882410092058c1b48343002e0dbc043842d0f16136c0998079023603fc3068037044a376c29b82a12d5a007c26f80eb0e76026c2398db500d2110a01bc04902c60da41b78343002e1e2c07f803713a103fe0088241010e04cc08d84db00f20a146ef8820806f0904024816306d20d0c00b832b006e14dc12a82b3136a270c4dc83c505d100de120801726ee03f428b84df1426131457c85b310b6169491392cf143255b44e2401780220904024816306d20cac1b78087085a4ddc01b97730ef6376c24a81090a2e005c48c82a12d5a03ac0c980a91bbe111407f813915f252b44ea885b1066141c09d89df13da17cc94b83fa827752b442c922d15ea276209cca33146a28e44f2897f142a4d1c09d850f094217cc45b8a1f106632f41fc8a0681ff00441208087009200dc6ed93770212005cb56842d0542064c00f809b092a03ac6ef838d0152145c0b1836f0ef65dcc1b4832b01fa031c60680ff199230d46519347060204e4905947281ff03ac222842d27ca03fc61d8c2f0be656ac0a2847318565b2c2214145aa9e58342c99273186103fe2648513060204e40a587c50f921f2c9169223106e4d1c9678ca706f617cc1fd83dd1932583465b40178092058c1b7877b06d23e040248037092a005c063816306de1decbb980ff199233145ef8c3481ff012401b8495002e031c12093770212376c0b1836f0ef6021c07f80110482021c9bb804902c60da401b836f0ef6376c0a280eb02125dcc1a8811d106a489456e899923fa478c20892de828b004408492eb06a103fe00880ed01c65e0c9c080fe805b3654b8880e2802f0904024816306de1decbb983690656021c01683531f02005c5198a3514722794132833b03c602d49da80eb02d6365422287d31c3e4fcc3d4806e802f005c1a840ff84ca20541c590ac80930904024808726ee0a240bc9369024a246407f83bb26a20c9c1b4824f258203ac23781450626117a0a2c28913a225c40a289d681ff012419382410092021c9bb828902f20dbc1b483430486093c9da878b04820da40248289010e4da426d8533050a18346da40498482021c9bb828902f203f402b81fb00920dbc1b4877b02ba090c0ca8db525a6229c8f18d532a9e0a6c07f80c713a903fe07f8a348537145c1c486951b1a5b220aec1250481012612093770512015c0368f93050a13546a784d90952012444f815d03f6021c0bc85a126d203f444982b7024a49a4b6189190486093cb9393b501d61004208840b0a061cb414d8d531e650a6e28b829b07120dda14dc2f11416290c5118e62850b00441208049010e4ddc0bc9371024a046c1278ddf276907ee120808726ee05e42d0936909b61e14099836d0dfa54cc7fc811b1aa61ab48009475048607ea120c02d04822bda140c91f21f90906120802d018e2622120c0112e1200b4675422d83e65682096d0cd0482426a034c06d06d201a4047c24b279901a6036836f06d21d9404780690f1601b41b4836f0eca18f448c803f045a02ca047c011007e00b409684db205a02cc99a8d13011e026c5f5822d084e0a0404380e12a1a10f425d8f8a8503136c36d806d06d20dbc3b29369025214cc8f1889305120aec140821b06a108b626d802d19d6)))) (q (q (ReplayFast.packedGroup 6 0x345a053c0d30eca029c0058144814f034c3b288692322056c0b082ff014e18fc11d82310b1618ec2ec8d168477268428c40a781a61d948c882ff027e39c4053416181a6056c23180cd07be22d4a1884bd05ae0ddc3ae876502c213bc11d4377802e0334b108192860b0174611830518e9064e4348193146e27dc4f2826b05f242c20c9c05d0a92064c61142d787be118ca1880d30a3e1c24249823b827e14aa0c9c30523963c9a069c0d3005a061601d82c281a7064c0ad8af9085e184c603823b0a16034c23684a124de216c91389cd0c2a55b44f640d38326056c57c8185085e184c603823b005a25f4069883906ee0b5a217c02d138e064c0ad8af9030a00b406983250be20c3c8a6914b075f15bc66f42d7864a0c3c89f4193830a034c0ad802d0a9227f457c8271064a146485840d3805a0c7c0c280d30a9a3bc409bc03f03c1034e0ad8af901a609c409b805d0a9a061403f81930ade078485880b105ae104417a90b513c1064e03f8174826f034c0ad8af9030a04dc03f8271231242c209bc15b030a034c09b8177805a0c7a09bcef1125600e400040d3805a034c4fb813701a600b44fb842f0a3e06140ad8c2302ee1d243a3870b0e1a15bc18080012a325434160897518e505de069802d030a27dc2178c2318ee056c57c857313ee0c0423c800110d21d64a8640d3805a00ec4ff83af01a6147c016818502b64b4c0bb819301620c7c77841938076404c0c997d913f5034e016803b13fe034c1d7c70713b5034e016803b003a27ec2a6851f030a056c2a7817b02fa064c23180cd2d7e0f7c45a9431095612ec16b80d3075d0b5e45a84ab07be4934231943100fe02bc16b82ff0a52473a0c9c4cd13fe2be44be89f32696114445c88bb107e2184a56853113ea13740c9843713dd0b5e28f8463019a5afc1ef88b528622edc16b84ab075f0ebc295454f8a3e47144c6854f202635745db454f93fe2be44be89f32696114445c888511f91536016831f0a9a153c28094628a9f061428f852f0e9617f4082948b1ba634041058da88a9b147c0c28d6d00fe37720c2c02d030a003c021815b0f22136c1a144a1941e185450143e386ee287c2278a0686ef11642288a02847728e430a8a1e830b056c3c7818508da1e4426b823b0d5e0ddc8e2808b24290dde236823b0d5e0f8c59a949a84774b4c85c817e830b056c0c2879104760f8c8f0831f0a3e0dda1f1c51f00fe1abc1bbc74d25be0a7c4cb80dd015e09540ac423b82b61e4400e93e8830b056c29791cf08ee146c3c78791030a0f8c09f85030e4e1284388418582b6473c3c889a90f1e15d42978255030a4b4c8e2823b06ee1c8c35d80570bfa0e942a644a1881226a496991c506ee1aea0c2d1cf02b61e3c3c886ad2db226a428d84770aea14bc19d801f030a04f4079872307c2128217ec76b0ea6194c3ab413780ba00ec17e813687c315041f0815c8a9b0b54380454b8a3e47140c187fd053e56c229bc0af027e029a0adc46f02b614dc05780e88a6f11bc0ad853704aa03a413e81591aba47145dd427d88de03a4057827c8a6f00fc01c80e6870f15a433b427daad6242a0adc15b04fa1064237967104fa056c20c856f08de5434076415b88de0e1c0ad91c5084a0f14a928acc82b7031429b815a870f09f428d846f0a9610548e28387239d152e0ad846f018a0334065842504061514a9195250a7214ec46e454980ba00ec63a415b84fa13bc23792d3084a479c8f9853b0ad2056c33b427d84fa1524007949b027a11f406680cb08de14bc8e28183114614e42b486770cfa1694390454988de031417f80bf1e62007a13ec0bf018a11bc2a6827d003e011c101427d8a9a11bc13e86770ad2152c8dd4537817e152213ec54f0a9a033406580bf018a11bc2bb858700fe05f40bd9407003e345c06d85a90c82012405b8069245609f429b868a8b5316acb0f458788de15dc2a6858709fe056e06680cb018a11bc9698687084a080c8f381210a72056c2d2c7650c81153e2a680cd019611bc2e097d10cee1df42a785770c8214e496991e70849161e237841ba5a6106a2bbc0bf018a178c2f0852a8a9f033406580bf018a14bc03f817b280e007c68b847d027a036c8d3961f0c81146628c89db060627f22a6c46f0a96510479893e88a9702fc062854982f6007c2a2c10926ed14fe8518edf03ea414a29bc2c722a64c5a299c78d03c114ae29797bf003e0bfc023841c8a53031c11d93168a330c3c17a89ea8a2715541d881b88a233b4c73e829d1e0d143e1d1884b09cb05940b389f089c7059455044df98ea00ec4c0414389a61ad40a182cd05a6171411d44c3898627e2268c2a104b513168188d952bce3774a5d44c38076005e00b886e896f5dac00f44a182d6127e16a86fa8937001c24d81f303e234e224dcd9103f234ba24cc16f08223a3a246c46d1a25120e1068efa88ff161468d445f88be082c0f98df488bf37dc0ff8e1e8887441c36e914088670804819440188661004866443383e6083483a43bf877e10cc105820d1de63c042408e78885b33c421695891c8e07d47a0848120a910ce78b8217120910b624c874f1209108e096842304025b248e69092884740fc81786dd2071107e8f185732a1a04a2200c201207105de8e2947723e605da1edc42300d90f16058872086830d047c943bfab12) (ReplayFast.packedGroup 6 0x415c78c90a6853302740a582990281014e217820500a6381a20dd3e90835178610581f31d4d1746089953e8b9b073446841f98cae192c7ce81f92159131e2e391df098e182c3938e0e83f307e47d945c985a608e415145c78e6e106430640c7818e24c207cc0f9050d1466894851921fd006e0f6853b0a8e006a031c4b5096211f4031455ba282156c72645b98e4e131a2d9c56f257916c64c28efc8b5307cc76145a5ac025be46b04597991e58ba2c3c529136d15362a68dc08aef42c43708eca8a9f00ec5d142a38a5200b415189b68a9b05d4a2081e08a6f37048f381e0898b098c17a81e309890fd62f683f48a5721fc444883b10c22fe426e926e8a5301744d945198dba4492289d2252ad60ada1f0c53b07c112f602e95068977134c67044ab8052144a18ac31306291286113923889271a14024447988fa1f3221bcc8b15f10c7603f831c85731ba415c443380b603aa217ceaf1c0d10b6003841d883a07cc1008d9c883b36440fb8dca87c74714a4d842484b3150c29c825887b7017418c831317510bb61768e30878b283402e8c4e8773345cb0593fa80c7018c00f43878fc647cca3b842486ef16143654213842634bc6a4820d1a71084e1bb8205042636721bbcdcb041236421a5c34b218d0c9e1bb8387064e381a1c3c209041a382a1bbce371c260814726434b84263eb2193c2131c5d0c7e1028fde85db081470642e9840a3f7214cc0f905990a5677b820d1d81079e2b7838682d700ec4c6406d809a163c2ae400f864e1d0439a873f001e01b4b91800d00fe4b4c6b2900b026e478c8de831f05da0ba48e183da801f0c9c0369723001a01fc6b2813723c61cfc8de800f05d901b60b5832703ce5c8c0068ea30bda402c09b91e30e6a0ba403681d10fbe0a5457c406d83ce5c8c805803900da07720f3d723001a003cb91800d00fe57bc0f6400f83ce07b410d800e82d717b414c807f1aca04dc8f18573237a0d2a007c7412e460034885800f00fe17a4a168e57283a0c7c0a088471f2501b63a087352e4600342f6900b0d3e0ba40b585e90d1e01b418f436f80ba268a1a0ceb503ee3c0a14cd723001a01fc6b2836f1bae442c14c837706820c9c3a095fe86ef33cc6bd8dbe85d30ba42e0863f0ce90dbe39f8326868301fc9698d6509de13fc78983410e7e59bc87391ed19421074338813700fe35621a0c31f2e46003c006836f03ce05041a0832686df01fc6b28dd686cf15fc1dc42fb899a1b74ab2946682430bec090830105ea26da190c32114e50d165ee803b138d0ccea0380e8866331cc01d89fa865348a40734325a216140a190c51d0b990b5e16b864f0caa45e216bd16b0c9245b214ac29505ae426c845828f1ea10b5e16b8321051e3d4c3228f4e86434264322909c85af42343229088852b0a5432486531eea43cc1479116852b446414a828f1ee619347bc4295a1e2193487b427f837638d212bc6610cda0dba12ac331066508c622a8c48838b342411881c51f4908de20688aa8463072c684421f807605941d141638c86115c22887c702c506561b9805d07c5064e26b86fa82c75a942288c5282c32a9c55184511551042e085801e829b021c44d413780fe04dc0b18294826f058c09b814d032504de09b803b02c201fc0b189b6832701fc10f416186a60c7a09bc02d00fe21d45334121936a01745c640a781a604dc3b2815b02421fd418f837701a604dc09081610fea0c7c053875d0a3e5b8c9bb416182421fd403f80d3026e1d94053817b0e41055e0ab8161216e07cc8324161841a10ca0abd12720a607dc85140a781a604dc3b28121014e08c48e280d30076056c2b783af0e6235740c1851f05ae1ddca0a8043085a264c50e89f5145a278c51589a708a20b6c2cb82f5103104de09080d302b605842b785d9075e147c38482d70c760c7c3fa85890b161d240ab91e3237a4c5c09b82b72a1904de09b82551736007a0b0c12101a6056c0b0819300fe0c94190876f0a3e0b5c3a286b30ae62c84362419381a6355c0b08121014e00ec11d8c9f2255058609080d30ed20c7c3fa92a504764e120abc0bf0a6d054e4f989a504d62882090c15301a618cc1a380cb02b614bc090856f075e1aac03481830a3e11ec005948b04ad04860ab80d30c5e0d1c0658161015e02c4090416181a60d1c68b8e7103d9055e0a980cb0e39054e18f80cb01a60d1c317919102b6054c1d78157020a29bc5b680d2814f034cbe380a682af345ca2482fe82a7034c384851f0c66054c3a68573032a061c6b2868f2386345a0a9c0d3068e032c8c8856f00ae0d1423d873124a609fc06987090a3e0d1c06591910a5e05eca4585372892007a090c36709de13fc069834701960482053c31f014d04863478144814f034c0ad81610d66029c28f870903261d9400b886904ca055c11b80c5017e501c19480570b160484b85852b01ba2d0429f4121817e031429784b5024209540a982ff0072140c1ff80ec846f1fd478890a3046e40c2194d4070461064e0ad801710d209948588157a3125ac44fb40a782c2056c053886902ae15642ec863b060a162c858927f20c1055e053815b03260f140ab8329060a000406d8d16860b0c1451b965b13ed064e0ad80a7002e064c2c5818d047600021e2c0bf0c7e08c2053c0d302b61d9405380bf0c7e0dde1d78231878a)) (q (ReplayFast.packedGroup 6 0x50c8e783bf1b5617040d295190db612ec11a82cd05662e54083802d1741041e0bb805d04e20bd40838e2e81f314b48e180f90a0512eea8c828701ee463a0a1c56909a612ec0a18830801f05dc007434b98d231742248bf2838b07141a545a9a6ce15e2291c523022d157e2af917522e61924869457d8456053c1ad8a5c8aef05ac02e89888abf5cac86c86450ca643722a9d0a70ee242b22a8c4ad2739152e2b596e48a7f501c8cb400f801e15da29ec8eb15f114d63bc87468a4f0414a5d4325a3860c9228bc20b1bf9144610682171bed138e81b8201214d12ce6da8d172a4654942b9822c891f07cc7144481812a031400f4443888619542474443a26e194c8534423a15645043269146845b108c2408879045a110a240d6c9041a07cc83e447fa20e07248a0441da06e07fc76043db8b523a0474943d58c6207d4326820b20b90f3e15d9696878b19b433195f505e10eee29f85e10c2d0dd6328865721550cce199867680f3042c26a807886a300fc390432d88620cb4434434b9c825384704425f807627d2118c457046107ee0438d5083b359e43ee4137897a25b2035c04d076200a4255806b04ca149c3d240a1809a163cbc9407f83b201fc0bd880b014204da0ecc0cb04bd01fea98807f00620d2c4078ca1248a07ec0ec807525f90d2e3be862506a1097e09b807f068e4a9c91f862f04be24cc29e8609068336d4a4994ba826f01fc368817d02f6202ca988341068e48fc31a80a70476097ca058c1308e621ac09b90a122710d063fa953102f6202c053823b0e4201fca98817b0da214bc3b28769240e374c290935303c10286368852f018a02fca038cdd068205ec053801f0e4254c423e813d0eca1da490380a0868301fc7e481d68223024405c410b8222042a16cc0cb2ad50ac607885028553062c22b83a2853b138c4f842918b8a5a1a147c1d108fd08d61588235041e0a3c40e4235853a399a0b5c34b131a05ac16c4107a14a00a48578f4d2b120aa408387ff05c104de239886b2aad003e6938341041e082c0fa914b20fe04dc007917b0522010c44882348523083c105914b00fe003c8bd813703ea41fc0c3853d2dfe43ec148911c86830d04781820d1dda01fc09b800f1e0e0dd40c3853d2dfe3b4c1488edc86eb04dc02188910a210c561ed83150b0d0a3e1ba82a9051e423a1bacf5505223d2214ec29d1da20a3c76d429d85520a747664371801e359468b424f849e55aa16bc2d721b2437432390ca86972c3c02e899485cb073ca8542dd954a113c1e242cb87760d2c10682051fcd0b262fb8ec0858f05c416482a2857b1c9438942af81e60abc151428b80d24ad405b876c84f300fc2a5423f85960a8a11ad0fb053a3df20b5c16b161d05fe2aa85530aa2456a0b8c28b1eb103beb8a86fc8157429471790a90a6a3fea031c6151cea082c1088d2e806317942ec8db4800b09e40024007811a0772002c007000a05fc03f80310b66018c67b8cfd041a33ba018c4a7006212c433a406380c61fdc6c840638416085c6ce4031800a010c25a85692ef6060a003c005008605fc03f84b1094e001c21680990c760374070806307aa00260e89524800f00142d9817f05760b1c03f847b000e371c6e88d911b5e0dc42af867f0012546416e813b03a2336c6e785d31abe2cec2ae40098962129c00440078962129c003800987aa03841e74007800a16cc0bf82bb0cba12c4253951905ba170c0e883d1296a0374003825b03e6361c6d18d551a0e0b9411f8b36800b12d48d2817f01560af400280091b0e01fc6c885730cba12c425984a72a1a54640e783cf1aaa49946d185910f82001c32082e5046a514412d8b36801300140bf807f1b223674216821706ea33ba002c17f01560af403f8685000a001c240841d28a205c46ae81f32a32073c6908dc71b9236bc6868d5f00620dc4077809300120b7a240c17f00fe192c002c68502fe001405585730cba12c425984a706ea12041068cfd0f825464a8683cf039e49942c843d98cde52d2055c0ab06ea05fc03f84b5085a58fc6ae43758cba52c2055c17f00fe197425884a701560f541e883750a2e15f41ec866f296a192a2bec48108ee001468e8149829215f228bccff000a369a1ecc47709d2145c27c874d19fa0f64517805d18d915f64fa82f513c5120603f861c815702ac01c856f096a58fc0c140ab82fe01fc32e80aa87b311dc1ec87170afa2fca1ecc3d907e6378c38b8dc687b333dc38b8cfe86eb05fc1ec848106ea05fa1ecccff06eb00141ba40ab89f213a43a680ab0bea15f41ec8637042e33fa2fac47717e628bc4fa85f5061e372a055c4f909d21d3423b86890c6e145c0558bf28c6f15f41ec8217090333942408cfa815711dc02e80ab18da0c6467b417f8c6e00e4046817e8d13349467f81491ba118de31b8685896a4692139c7e104e609a44cf46818ad2479a33ac08d07a91976236863a8c97001c320c64119ee07cc677464183fe07d46c8463b8962129c1e89519079d18de02195f68c2b185473a45e18bc21b7a319c6331d6116a675685a91dc918ce76381f31dd118c631881f31dca193477446319d62193475646178a7e178475e461599de081467346078c0e082c32b864d2275181e2fb864b215a08447d945f7a14e08447d640f38b9211d407982ad054517a61028e8a8bc7) (q (ReplayFast.packedGroup 6 0xa34a5d408f82ee023c33b81112a3252ea088c08f0cee07ec050c1772a320a9a047c03300aa00946f4403382ee00940fd8643203a00cc72680a1226252dc8a090ab022219dc15c80db1e423bbc8e2835b1b6a023c89342b982ee028489881b5804a4714a5d411182ee0384a6e94ba814305dc80e80a102ee45040198e4d2156044479080db01be0ccc68b411182ee06cc2aa857b00663934321804f044e0b7c77787e70fd20d4c3dd88570b3e0eac89c80e11dce59e408840a182ee40740198e4d03f602846da8bcd297502860bb901d00665464726406d835e441a019c177036a05dc01281fb00da00cc1d480a1226247546da94bb195e4d7a050c1770c8612ac1d69141057644e2036c1770052009c89891c51fa900ce0bb803301424502019c177229605dc333914700da42aa012c177004a18e401942a7979a36d2012c177004a0ae48a0402582ee0a9c72680251a2e3b9c85581a503f6170c0e891d5203a44c415d913901ce0eb4a038a6d228e1f643d242bb82ee19cc8a542b982ee0a9c72680251a2e42ac0fd859303ba1efc79080e708e2452c8ea853f05710a9e0bb80251a2e42ac32181cf03aa40748a082bd1dde3c84a0380df0ced00960bb90ab0c860aec8a080251c9a036c0e78f21203a18e4777402582ee0aec8a08643004a44c425582c9203900960bb82bd057607ec32191d5075211c433b82a702ee450485581a51dde4074900905b0562088401282751eda1fc48f18871045a168a164c1770576450485582c901ba452c790866b031d0b260bb8029057645041d882bd2156069432186772402416c15882a7854e3c82158c22105610aee0bb90ab034a07ec2e1951903a25e64726901d22620134014914b0cce19cc8a391390aba0eb42c7403382ee00cc8a08db52976026485581fb179a02cc1538e4d03b601047909201057344c40c7c18f228d00ce0bb8db529763f5485581a503f6190c2db85c326be44c40198bcd1c9a0a9c79082230cce19cc8a39139045e0eb4158c27522ae0e3a153c17703f60a9c68b8db5007e4cd2153c177215606940fd8643280e451c3df901d1e1639345e680df2976075419941fb82ee372c6e6846f229644e40fd8fd50562393415d82b9005a36d40dc8667054e170c15e967903161f741d6844d22622a8c20a96c30b490af60bb8638854f05dc0fd8fd50562393485581bd005a0a9c15dc1fb05620aea0dcc177004e44e432191410cee0ecc2ab81b92402407215dc17708de36d471680ea856305dc0fd8fd508de44e432182b1057202bc06d90ab1b6a3c8424892d5020a365412191470ba640740d390e4857305dc0fd94ba856305dc04381fb1faa42ac01682a7037614320fdc17707d20ac472681fb238a44c4b2a95252282156c92b41fb82ee0ac4726846f2272452c1f481a521560ae40fd82bb22620eb492b806f22821e9433381d123d2451c2ae901c857702bc06bd3771a2a43f415d80d6857305dc158914b08de372c6e68d172caa264429f93d7008e19dc79e809f1046146c19242b1810e05dca8c9141007200b40ad846f227247141f1913101b60eac96081d883f705dc23783e925a607ec1c391312caa39340d29257059900ae0d7802a851b00e417281cf0a72060a111c177229507e60bb81e304ca40c4af390aa822f05dc08b9496833305dc8f1810d27f6177c0cc93391a8219c40bb93fb1aea128a0d6ca5301d106660bb91e3021a4fec031951b0e561cf4a45411782ee0b24102820b1d1904360bb91e30ad600f408681170e561cf40cc87d10c16044c2ef8db726a506760bb8099012e36dc24d8e0e8333045c2fe873123c604140cbc1771b81045e0bb810d007a478c2b580210c1a4ce466f93fd1b6e126c0f284170832176c451918501e2007c6e08177093636dc01683630dd21bc43778d5b0d7a3e642e681df03f2263a089c17708f6126c2ef8048821b05dc08691e31705043608681770e62478c0108db70936066408b939f0226348a086c1770e6200848f18db70936066408b810d032e1df4af841978a861cc42b581990c1e106401e8e0f230a03c4016801f033a1ba437883c5032e580a0cec3a50a861cc42b58d230f1a122c05b84c100be0f120ccc7310bb617ec1468a72822f00b40bb87310042478c2b5860f080e126c20c8db700921a0c2819185022e1e340cc817701e2198c3368671007a08ecb9384810446242c0ce81ad0f0d06667af9726822f00f402480ff0d061a841588116821b15040cc81771ece10642a185410cc6478c010849b1b6e576c9cf810d057200f4a8784d0857302548c2825d0ebe1c4a0ccc1770a8615ac3078419080e19c48f18021093636dc01e82b90efa066415e91850a0603c400f419983320f122f2c1770a3a2dfca0e87ed1b8636da2f0c603007e02cc04b802d28821fb46ae85ff000a170ca01808b08e24cac7978e59073a04522e4cae71d4a2d7c1308b108b67501c07544d382ee1e346e044bb82ee1e3c6e0436382ee1e4c6e042cd82ee1a048548177007e1a04a2082cc805f0d8c01742cda28207dc58a9058856705dcaa842ad82ee172211fc177055a08fa11ac61f050d0116022882283d305dca5d41078306010c083414382ee345a083c177020e498c2b48183001a006c68b4107820e151c0bb95191a2e07b400c800d113607a2083c1770b8a) (ReplayFast.packedGroup 6 0x5740ce8e0f02d60bfc08485cf2c5e0adc31141098e6202c43938417021105ae3fc80f102d504263fc8225021205ae23c82d082c30b9c18d411187be0e82064c1770192044457c40c982ee065c9fd81771b6a05dc0588643054618143988727082e36dc24d80c9098d05760bb93fb082236d208dc1770223180c6da410782ee4fea064c0c90a4608e2064c17708f203c414940bd9252095205dcb0100ba262a05cc5870a52153a049c177012644fa056c1770159024e7f490ca811f01a403cc06b075a38ac0f98e3880db01a403583ab21a607cc83d406ba18607cc8364069a19607cc8394061822a01a43c6404f830a327a019c20f001100ae0bb823c804f05dc0d5402582ee14d2011c22906ae00aa009c1771b6900260278009002601840eb401382ee013c0d2800900664072004c02d02ee009c00480231e4242ac0129147045e004c31c8b5e804f05dc0118f2100c23934025804f034a42ac01291470c9e108c89c81d11faa36d4a5d9107004e026488991310ac2019c9bb87a700f21f5c0b6828921d643a2030c087009f05dc00490ab0026005e01685c8801305dc0048fd5004a005c21194bb228e42ac3279139222644c42b080e11c9a06f40118f21009605dc7ea8027220e019c3d387d702da3fb487482a5057e3db200bc009002e05dc7ea80871c9a009c0118f21009606948558025228e08bc035401782ee00247ea8025228e42ac0118f210026013c8a081bf00c244e42148b2723325afc58c8b2308a6005a030c1771faa42ac0df8025228e52ec0118f21045e0384036404f809e0182036ce4d0096009c035c02f220d0186009802d131d013e0bb80091faa42ac0d381bd203a074c726400982ee42ac004901d00da00ce0bb80231e42013c8558025228e53b43f387ad0066193c211806b2a4a5464030406b82ee44e40ea8e4d00c2444c898802900cd018601180e2806705dc0118f21004a451ca7691e90fde42ac117863904e900260bb90ab0026002468b8243224e00cc030806b005a0d6c588406b8012008c7b1406182ee0094009842322960a3c0e885690dde041a019c177034a42ac0098033241e11fa019c177215602241468e4c801300240bb8025084600ca012c177004a4074030806b1272074412395251a2d01ae0bb914102ee0184012901d0b160b940bb80610026009480e806b1a2e00fc0118f212156023c1289127028a0d6c0a78091805a29e2047c177215601840098025203a01ac82d8e4d004603ac0478d17007e3c8431e914b005a1d9489381450af9023e0bb81cb00463c8402580930442109c2338463017647543dc91310f5200a4387406b8b16091c1e393cd031a5892030c177004a40746da94bb013200c412381ee804b05dc01290ab00c206c40d38e4d2a323f52030c177004a01847269519068101860bb802500463c84027806501d6038c88991310052019c0bb80231e42013c8558227242d017e2b28492804b05dc8a080251a2e36d402f817701c23934855914103660624035913103ba471202fc1772156004c030402582ee42ac8a08013004a393402f80e100c344e432b8af880bf05dc85580231e420b7c3f387bb044e013c0098ee70122128405c8427029e449c125863d0eca452a012c17700ca42ac01180e301d605dc04c81b300d644c42059332804705dc01280dd1a2e501c0bb802501be393406e8ee70046345ca5d90ab228e00cc211805f008a407202fc245127101160d884f6804b05dc012802d227242ac0098af90c9e0dd48a391410afe159c02f85cb032a030c06493770216011202fc177004a44e40098223005a2be41ba91410ace42ac32791470afe372c6e683c9123e03b4020806100be10143c8879323a61c843b0815d077a03d40a0406182ee009489c801315f20dd48a094b7050100960bb8025227200cc1ba91412156193c8a3857f044600b40098dcb00be1e443c991d30eba449c1ad967900c203348d58d1706a236d2030c16105522eecbeb405f82ee42ac2e28253220e18e480e81af02d500960bb913900660dd48a090ab0c9e451c8988223005a004c6e58dcd0872065406480cd004a1bcc37684c10c72046c11882032d3a3152012c02503b100ce0098af8804b05dc00983ad075639348a080db0b9e0754a5d401382ee42ac0bb808f1c9a004c898806122720eb402f8029006600940888f21031e02f48a5418f82ee3934025913122720eb4014864322820f4c33b81cb29ee0e3c10d8251048e18ac3d2912720b62c6c3db809305620cdc05c40bd82ee012c32186672a0a451c10d8429054e0e3c3d287af0f5a1edc42287f3017a11740b38274822305dc030808f00660094129867702223a1ca928db480c305dc0099131011e393415d914b228219ac1d885552156451c0e58a5f29e5017e0bb80132262023c726803300b63c8415c82bb22964504335818f2155004e0bb808f1c9a071c0da8033004a07ec6e682c90026018402f8353070e3f540dc8db4870f47549b585511ca50d4e0da8471024a595a164c0411bd2068433b853908e20e420e3c177011e393401980250b0a42ac1649505220e071c1a98d7f019600b4478869c86a7023c15d80ea859b05dc00f809909650b2615d82b9811e10cc01942a782ee0a360e39106836b05dc0da411182ee345c74380e6811f05dc019808f01c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ed41628b91044d098e02e826313590c3601682f90f69039602e8b1f01ca275a139c619089a0c5c2f3887f09ba20ec5fc41fd84e607b20c2c1fd005a0c340c2879e861b00b41864323805a0c8a261c80500bd1286336866f01dd115e14a8247075a10a21f8c3b109210fa60168b5d0076267a1eac035007207a21bbc02d0a9227f20c2c02d03090c4e01684c285ef157416341d3831a12841d98053046506660cc8d13020d06668f68287033247b4143823e8333066416340f7820e126c268829d03320b1c14380f71a260bc40e986f10b190a7649982ae83a70ddc178417183d204140094119837204649f4800d0f86153208cc54d001e52c434391f281df10e40e983ad03c9017e26d877d0da214b415181191f421894310923126f61be42e0866105ee1be402f873901de05c4a3a81e881df1844077812883db00b42bb41cd848e0ae40048677071e11c406e91d503f610a4025802907620734a1188b2832707a40c98142835300b41078217039619cc10a81e908e2475421481a9109607b402e8a010762091c0b38277074507b601681a9109607b414e41a983d20fa40d441ed83d2056c0cf81a987e2168ca2b81a6833f00b44f8803b1095064e0769519066506260168307062606a20c0c02d2d3a115c22c8766826300b40c440bb805a0b0a055c02d2cf1002e016854b0ae617240c1950d026207840a187310f261bbc0c0802d0016050c647819f1a520ebc2f691c507d208ec4c780bb03f202aa0c0c143075e323c0c1800b2a1a47141f4821b034234a4055c02d07b608ec4c783d5015504c62a585730b92060c00685ad0a9617248e281310a3e1cc472e4131805a152c2b985c90306003400581812a1a47143c9878f0ab21bbc3518d3f005a442c10d86ab03da08ec70e8541078204c40c9898e8a9714d408381e90e62152a2e4d1e326ed16b63e1800e843f087c4f845a387e6085c10784288abb066411f43538aba05aa0dcc0ad02d7168c0b581b906a505ae0b593bc8b47072c0b590d886ef05741bb459f8dee1bf436980fe839b0f0408d8401039a06c22a9c1ff207905de0bb8552846705dc119444382ee110a293c1770a4d0f560bb83d489c705dc271458f82ee192a2c5c1770c650f6e0bb83da81e705dc07942c782ee0b1a2bec177101d10be0bb842e80a705dc029406382ee018a109c177042515ee0bb86068ad705dc2f140ab82ee02aa157c177055d15960bb8cec806305dc018456182ee575a216c177085913160bb84c48a3305dc28c432782ee0c9a2aec1771efd0ee60bb83b88a6f05dc29b454d82ee15322adc1772dc5126e0bb849a893305dc24c422d82ee08b22abc1771d2115560bb8fcc877705dc1dd42cb82ee0b2a1dfc177077d055e0bb81568a2b05dc28a453382ee14ca0b7c17702dd08660bb8218842b05dc10a417582ee05d2251c177094515460bb88128a9f05dc4ba400182ee00022a1c17719210f060bb83c0838305dc0e0453f82ee4b7a0f0c17703c114e60bb8daa8a6b05dc6a0429b82ee0a6a294c177245505c60bb81708a4705dc70b450d82ee564a1aac17706a913de0bb951a89a305dc6db44c182ee41c2259c1771b4112ae0bb8e8e894305dc7cc449382ee4f52248c1771dc9123e0bb901a891705dc7e9447f82ee449223dc1771dc111e60bb8f1a88bb05dc880445b82ee448221cc177226910ce0bb9054885305dc852442782ee405a211c1772259101e0bb874c879b05dc3a343c582ee1d2a1d2c1771e390e860bb9132872305dc89d438f82ee42b21c5c1771c9d0e1e0bb914286fb05dc8a6437582ee44221b9c177203d0d5e0bb8d3886a705dc7ec435182ee3f3a1a0c1771c150cde0bb8fc2863705dc6c842e782ee428a172c17722450b7e0bb8cda859305dc6c742bf82ee391215dc177226d0ae60bb90a8856305dc88242a782ee3fea152c1771f4d0a560bb90a6852705dc80c428f82ee3b8a146c1771bf10a060bb8e4884eb05dc804425582ee386a129c177220509460bb8eba848f05dc717423d82ee417211cc17720ad08c60bb8ff6845f05dc82c422782ee40c2112c1771c41088e0bb8dfe844305dc849420382ee38f20fdc1771e2107960bb913e83b305dc8a241d382ee39420e5c1772161071e0bb912a8067082c01941b9841200220dac177209207dc84941b18362123c71b41b18402083470f41af8a2238da0c9c177001217cc0c986530155069e0d38177035e0f3477141af842e0a520d3c009218e082c77b419d8be2002208dc11b040207cc84d419382ee3b94107821482d708341be411ba05e0834826410982ee147c08a81090d4e1d22084c177022a015c95240c9805a05dc06481090d5e004c2fe838b01920424357847502ee4fec0bb80c9002604240b5841102362be439386af05a600f40ce801f113a06540f2416b8bfa181416a841708221c9c35787f90a3e064c2d682d300ae00f423d9185044904260098605023603240cb87310e4e04240838411082e02c4057816b034e0f4c03b801e834f05dc064811b002618140cb87310e4e041c0b58411034e07940d5c2ff113a06541b9805d08b505ae3fc847d02d6131a0d3c411031a06243d08c06831f11f409e84c6831b05dc0f24189832a2be20c2cc49007627ba0b6c05d0076317a084c1770026065c3938731023603243fc93fb0936) (ReplayFast.packedGroup 6 0x40c0c984090ada17ec30180070cc619b409781fd011601843c6875f033e096401683bb009e0cba045d2d3135208b435a80ff239e022c1cf419f8ebe1d6caf383892ba504be0c980bd033e041c3e180190d4a0bda003c193000e04bc0fec02d25a607f43f68402825f001c05e819e800f064c05681930ada102408180bd043e473c01685c30c0617ec1b6867b025e14cc848800684bf16c42a7820b1d3d087e96981930826102408180bd09e613e494f86a905e2516c2d281e0832711bc0c9412f8ed204ba0c9c0bd0325040e05e91c5020610240f44103a38a02f4081819f89ee07a403184028207040c8e280bd020e13cc27c84ed094a03a2081c0bd0182471425180bd882a105c0cf8103017a471410f40bd882e02f429d823b8aea05c205ec415082e040c0cf80bd043f442c00940bd805a105c20a8103033e102c969815b047626a410f867d0cee01843ae862722160d3c05e8156847700b427984f90476087c33e867700c2469c313875d03d6039210fd10b043d08ee2e08677234e127c35a80ff27121624840422d8b82127a113d1e30251087e01685ab00c205d210dc22d0039067e20b819f042607f623b835c833f00b420b8405082a140c3f692d3096505b6016819f02da06120fccd8329b1078e016931e83a700b410f8c54838f02ec01d816582ca02420bec089030905ee01684de82f30c3c004416983a604e61e9818481cb00b427e834d02ad0346016867d0cee1e343b2862b065e055a05cc02d0f26078400785590a690236046818481073e8c008407f889a4f6a00ec01d13a901c61ef805fa736061200ec02d074d004601682c3005a01fc0f1805d003a061400881ed014e01c44eb82f92f8e142c027899b04ce206c430880929962732008c02d068a00b400880b9014e017c072818500fe01c402e80bb01065f1c26289ae8107017428596cf115e2184a65866913990046016807f0476020c06880a7010e4ddcb2c8545244a0044071827d23f9034601683472edd031e2aa86710465020e08e802d00fe029c063813901a205a4af68d23030a020c9c38179009e57240e3847f08b605f403083ab03f202dcb0982e482f304e40418b6c82d300b403f80a7018e04e407281690a322db402740c78b6e17040bc812f0cce19b43ba86d502f60a7400981e90d7e026424283fd2856031a0bdc17b16da07e6016804f090a055a091c02d0475039601682270661029e03f8071014e017407282f913ad0396016807f014e007436d879301ca017457c899b04d6072a072c02d00fe029c00e86db064601940c284cf00ba252409882c313ae14f44e694c5105e4ba2053c0a72f8e0fa2053c07f06ee0c4c2f8821b014e01c40fc8312814f01fc1bb830300e101fe0168345005a0b0c091801d01ca01fc1aa83470eca2be40c2805d139e266c283826b014e559c4e685f3180e272a091c18500fe007409181fd04be02ec13b84590a3a11dc07287770e1214b4142835b04c64b9c32f86130bda1dd420386bb095a12fc35b84352c2e0ac2131c45911060d641314285830a00740fe825f017609dc13882e684ef147402e832b068e266c1358277092a10d213bc45906ca205c131c4d50dcd097e17a807083fb01fc57c4123803a01fc0c2859515f10396016807f0e1201c407290851056048c05c81e300ba0074179853d03b1078e016834481cb039403f807103c6017429e86db02460bd40ec41e3805a01fc36d81230e1201c42968185062616540ec81fd02420c741f482eb03c641ea0fec02d030a148c0cf915902db48241bd825e82471c24249963a81cb00b403f871500e203941988313254e0fa469b93c680ff1de4294829b0a460614091807f007610e44e7803b0a520dec4e5407f824600ec038818502da01fc17a89f482db14a403882f5033d01fe17a802d02421de40b686130c4a1884314828500fe0fd41e6416d8ef221ec957836924d2158425f86d709d62e441454123805a061403885290ef20a6c291812313ee48241808438824700b414d852910961de402e8a2906f60bd421c40a78b2a09ac295865880ff00b40b689f280e300b4218803b1389007611384c315f25f1c11380710262039402e818500fe26941cc801d2fb207f200ec02d00ba267417c88690a161c1426594c510b6489c38f85ed02460074053857c803b00b402e899d05f221a428587050996531442d92270e3e50fc346885d105a048c1c78645076a0de468789a71d3200742c3407f80e2039403f830f04d601741c78619139901fe016822700e204c4072818504c6132ca62885f110a142c13587150c26179c32d81ed0bda01fc2be8315052a029c2394263805a039438a830504d60cb402e8071143e1864131838e80e320240384123805a01744ce886913460be42924071844e01c4603830d019a136c08e8277025648948fe80e280e300b409182270da22564072871500ba327c16283170eca42cc03882e4862f01740f290cb00e301c403f81fc858b089c368895901ca1c541628e9d0c7d0b1601684630da2256402e8c9f058a1d9415942c58c1a055a091c02d030a039411382c5088a0334368895900ba327c0758b99061a098c0fe81230a250c360668b992ad64552162c02d0e2a017417c830508b2279a131c2e70eca072a0fec02d03f9089ebe380e504c600b402e830d023a)) (q (ReplayFast.packedGroup 6 0x20e40c3c2d5055d054602c800902860544076847107862be40e4940701c5054602c81e923aa473c28d800725a6002c94f4059841e041c0768151162605440c2820f00b20f6c0e1823f076207d20a8c0e3041e15940768471020e15bc236860b0b1e183411791df09b2052a02cc0ed041e163c2b2866f00b2088c23683cb0c1a08bc8ef80e30297041c094902d0086052a016c0cb02aa00b41dd405981da19bc10781070ade163c2b28275045e038c0a880010e621c9c37686f30eee016411b860b08e6477c0668186846f15bc11b80d3030f1b8c0c3415181da038c05a82750cde083c083856f0b1e15942f7962f090e182c2c0858302a2000405e87270eea08dc0aa809d051a585c07a826e851b06142578125820e2be4094812501e2010c055889b031621dc0cf802b0a0e186403f427581da19bc107858f0aca18344509245191e165c20684630bb6477c00080d10dda1bcc70e86b901c609be04e8155028107d614681f5044908fe23d81f50865061e14c8186845f1cdc000408b847e022c1dd42238ac619bc236860a841f48a407141dd8a3e442c20341cd83ee194c11741c9865a0e3c3298386838352c400481cd03ee070411241c3848e09bc15c41c1845e0ec421941bf848e083c14641b383ba009a09bc25507160a042eb822281e707a4a8e810680f701ec32a8647071d01ee03d8294816f0dbc05b407b8c920e4203bc11d062900ae1428137056a059c051402780f601dc00480272a4a471401580e10112061419781f70b5e0c0a015c1ed004e54941e0402783da06cc03b807b00260264059846f0056009c03b807b03da06cc0098099016611bc01580fb011203cc377959502e100ae009802b0fb619da0dec32702de0ec41a841bb859608241d68350836f150c2474027804e3a1c07541b380ee01ec1ea803f0382009c00986731d0e2e620acd2ed002504c60e481b7054d03561588221036609d203bcaf900ee01ec00481ed07820384221407780ee02ac050c0d5012101de03d80a1003a173c098803501b601dcab582cc8263549405081ed00f604c42578323004e16148ed967d0a7e0562098c1ed037606f425f8131004d06f60f681bb014225a403d8013004e3a1c098815f0ec651c20ddc35705be06f418d41318a5e39aa050c6ed0de614bc03d813101b655aca8c80a104261af417f41318de64d9203dc1c3026203ac0df9113037635740f680272a221614379925100f65c920dfc131037d09be1d88428843b4bb405985c70c1a134424d8727230904c60f681c30376357457c80e101120614406821d0ac63f0471d85830b0a3f142208130843b09bc19741c39aba07b406d81c1043a009a0dfcd5d038207b20ddc66d037e06ec0f641bf9aba0a9415c81ed038608820ddc66d037619b46ae848b03920cda0ddc1ed037606fc158432f852a0ae41d58428818f1284063432d8c92191415c41a38852068c860423387a608cc0c2431d944a019a18bc47103090c56ab584b68627076c2288102861b0e6c0c241798be205e202fc44508aa017a182c24d020d067e0cf805d12f50c0e2198239075a0eac112822f2a3219b400941d581560242027ca2700ba0752016c02d009d0c06016834a835700b40d542f7805a12ea030c02d00c10bce01684d285d700b41b142e7805a1792154c02d05510a460168290826f00b409b42dd805a143a16ac02d09c90b1601682dc858700b42c34121805a048215ac02d09790abe01683a2831700b40c54153805a054a0cac02d0329058e0168162853b00b41f3429b805a212a145c02d10a50a16016886884fb00b415a4277805a25f2133c02d09f9098e016859c84b300b48ff4257805a1f3a11fc02d065d08ee0169790845b00b43f6421f805a2f920fec02d18a5076e01689f283ab00b463341cf805a2d620cfc02d1545064e0168bd882af00b462f413f805a1e4a09ec02d18e904be0168bc2820700b44fb40ff805a271a07cc02d13e10346016878e817b00b43c840b7805a2d5a051c02d133d022e016834880b700b41a64053805a2f72024c42f00a60d040f88224808f380c0ed81ec8037177c0f58a5307c9001e00384ef09f613d42808047082e006ca4581068037011c2fd856d08124b4c8e2801b0b8226a42cf82d5045a198c35a80ff239e0e741cf81cf0b21006e01680470c06105c00d80070a0213d427d84ef291614ca023c02d0036001c2808049132207a423592d30aea011c1c986bb182a1e3400740498092001c277850100820904009805b0b4e2e4202dc0972e4e36ec1634049800e025c8e292d3010e035a00dc529000e140402491c500b607a4009840b012e464c31095010cee56541c195ed0a8e006c157405b8092471400384170bf6464c0834049800e140427f84fb09de012429d85470bf618842f58f3d014603e402d81e900820e4c00881412e4e08fc07a84892f11016e02486210bf6001c28084ff0bd6028c237815b0cee5c9c0ea812880930124300823a8093001c8c9804903c2105c0ba4049800e464c294877d00b6102c20b80490cce18ac3b28157005a013c0684049800e464c02d841700264b4c20584ef0cee3cf42d591cf00921aa494f405b816e001c2808143020e102412b8663008e1dd404381dd011603a402d809d029653bc95c84608117004409e813f06fe4722003c02d017a) (q (ReplayFast.packedGroup 6 0x504451410d8a7615042a380130bb603dc086816f8332004a086c52d020e004c02b81130642043449940f7820e00f400985470a8203dc2fc805702c708740cb40f781ee0bca088c0130bf60bda07bc031020e00f4150825b0a8e004c07b82f68213004c2ed85dd0a8214ec08984d10a0503ee0ef81ed038a1734684827f1c2103bebbc84db205a007a04ccaf901560aa2037c01303d20264084832701c201bc07786770112021c07d81712ef25652037c1e902120c9c00980e115f2044403782fc82b3165400e411183d2042419380130132038416580db179a04440ac816b0dde11d407d415983d2004c084832701c22f345dd81e9002604241938bcd042605640c7851f2bd1044657c94cd079210540ca969f02220cec8da410980ca002c084812282b304fc0b54109802607a404c810923fa344c498410980ca07a400981a502c605c42a0853b2386002c109822d000e04241f08bbb02b2459c3398185076205ba0d2c09922161abc11791fd05a5058e0b1818f817a05aa0b1c1e9002602648858163045e47f4689823505a1058e0b5817103d2004c6ca80992216084c1168733064a058cb0885ef031e03ac24688390281063e12281d682c707a40098d9501324b5402387bf04861dd425f801303d202640af97271cbd0566286820d02b1056e25880052aa9056628682051fc1055e1d983ab1caa08047114151899a1324514413d8392002209bd0bd07624312099c9a500ba073a022c43700ba098a011c0d10001004627c84f30a0216e2005c00b0022008c02084170ada0e5405992ed012e026c0828045123d041630687d1022a0b9a022c00b0022008c238880c8047002c00880450002008c01f856f288208b408085c7004e16842a284c70a02025c9a98241003e1044944813320ee08cc07581ab090e49b45298551005504062e3818f090203ac20893fd1dae02cc39383110629031e01e93768047004400580210022011400080230e4e002c2e38067893613440648a73025101860b1829b089601360ab805d143d008e00580450002009c00893fd027e08cc45285bb030a5b940114049807e247c059402388ae01240c68023075a07c41a840458022002c063818508e25accb6b8067280608cc6ec81b8805313c4116841a80230024005804b0022018457c807b088615fc02680b1015e00a42b38823082a46d4022868101df004c037c0310a4d0116004844300f615fc2f8833b0d6a227408282c5052a07dc96a823880530024025801115f2110c0308185008a00a4077404d80222be4030818500960024005804d005e475432a845680c3004402580090016000401381a5020202c457c807b088615fc2e285bd04760184191851f022a0904148876100de07dc32a82cb04723594353836680df0ea414a831b048e0ef403784290f4e207c34d4105822a08ba030c061045e04fa080c00b00960044000802700122be4145807b08860a4401781632b7a4a7405993cd007e004a017c009052a0b2c0fb94b104710046025800b0022001c01780ef0372019c0c2402f80960044003800b004e500c01740118096002c00881010cf219dc2e1802682030404009804b0b650406008804b0016019c99b91c480cf08cca019524809b06140058327059601141d9979902dd012e025846f08e20046005804d002201660dc94b102e9013602091d502b1012e00580dd0012012c23684d91dae344c57c85f301560abc03b803d0685012e00580090002061402581b3009a102c57c81c3039248040e6404d8002012c0c2800900162be402694b123aa07340e1404b8016444c01480130132012c058840f2216090409985ef020901360098009001605bc0e48653240206cc0e5404b813239bc0594045864e00240dd84568053004457c800b0d020a2401381d1002200bc02280dd034a013421481fb054e0884014804b00ce1e943d591e9100253b41c784870db60b82026c00b0012192402681b529260dd2026c0090c9209c40fb800b0d020a2401381d1002201140d28059086608f41188029090e013403386db05550166004864904e2002c3408289004e07440088045034a026408292d50bde0dcc1d086db009a00a418e82e2808b002c004824703ee089404c8af90c924b541c5402f802206140048457005e0a0432a8af8805f002c0c2800908ae07dc0118099005e4b5403d402f80222be2011c433075a08e2008c643030a002c01381a500120044237823308ae199c10481f7060600bc1a0838b03a2056c101813704aa08a401182bf049200aa017c0090412061401783ad00520e4416581d1008a0a4a017c185034a108c1d083510baa074421382290202113405d40118c8606140058027034a002400886730cce115c10481f706060164017842307420d442ea81d108ba109c114810100464394223844d08b611e41248b66805f06941d6802907220b2c0e8825305260134114802e80b30824a5883408023061400580090466070c3358209038206f2005c059001206fc0a881f5030a03b4007800b2caa06a433983f108f5002e02c800f02a2002457c85f10446265c005822f01a20044556813c8023016400485f103ea0044493422f8a3e101a111c05900122be42f980ed03ea11cc14580e3019a061a107d4072736033cb0041f581da11c457c8059001217cc238846d0516) (ReplayFast.packedGroup 6 0xac301846d07fe118c02f818500da0264393802d14a601e4071402d8ade163c281807901c602d404e80d9023e0492015c0930086018c2b78025005611c4002860b296a1c342ee85650a06022c0c8802d01c500ae049804300c615bc012818523aa027c03680990e4e19c457c860b296a17742c78503005601e4132800b01c6155c22f83b100d2136c0a5409f80c615bc04c86710c1652d423985dd019a0cf4a8680e28133579c0f0409380c615bc03c80ec80d315bca5a860b0bde0f6a021c0630ade01b4021806903c21cc403c80930432043c0c1409381260ee49bb4093acb2151444d4043894e12d423e804300f3021ca8640438256010c44d406d804a12a425c84f3045a0cfc2ad812a80d3177c031856f004a522c3e191f50e161c9c395800d0032226c16095190125018e03184f703d2041c012948b0e4e1452030d1731cc20ec48ae405f814e034a02cc03f288208b49a940498f8e07f201dc2f5001500ce10a803309061242012c51f004a01a402484eb00b2050c222833301d200ec57c405980d2147c012805f0a3a4dac024806102fa147c03480590e66017ca58802500920ea40258af9007a086a030c44500160f4c0c2806d2962055c200404980d2147428f805f26d60094a8c8061030a0124036c00b00da0eb40d785110a2d01b60848033042e4302024d519088a0122030c05f0a3a147c9b5802509d601b4a018af900c2493404c406d80be5464005856900d2147428f936b004a11140f695250306003c0a180e700861ccc10783bf01ba0c045f9810904da0fb4762406980be1cf439b851f004a01a40f094b5007a0074036951904bd01b60f08445065101a602f856f0e7a1cdc28e851f26d60094275803f29624cd4034803d0bc200740c2844500f25464036854e80f301e40054069888a2be49b1843f00c1017e28f84ed09d2139c02f81e902d601bc39983210559017e39b80ac809706140c08455053500ee0309407019a017c16e4025804a02a402581e90a3a147c012804b006600ec054850509de1c5400780690e66546406f936b013e168c56582dc813f4dac054821502fe002486b8d9f1b36430406e8147079e422c14b867f057a04b40e989f502061a641f594ad0dfe2164408816080d301a401280a90096003c39981430a3a147c9b5800b0416085c86b8af901ba0f3c021908b01c60a5c0a3809f058614e415e81d302060bec077801c81bb082c10b80a9077e05247a84069804a02a4025800f0e66147c01d803d003a02a4007867303520024105812c80970094054851f0e6e1cf4034804b0a6a15bca8c81e12a1a52d49bf809384be0072034c737004a02a428e851f26d614d2025c0250e6e02a429a80250016082c39b803b0152147c861804b07b20782025c0250016082c39b803b0152147c0f08e3921a652d41d883168077009401d873703ca082c865403b804a02a40d340258a3e00ec0128069005e00ec01280690a3e1cdc025406989de0374565404b83ca01a4a588092805f00bc16594b101fa08342604025804a075201dc04b0a3a147c0f4936b021203dc57c81a7004a1414086803b13ea03e408180f5295a061442d846710664b340ed403b8096147c28e802503d24dac08480f715f204340048127007603c2086c5f303a5042675f8ef3041a11ea07bc51d0096069c23880250a3e05b405582568097147c39b873d1df2078429a83d9296a00f42d8801c804b009402587370565012e02e80f7059601bc070804b058503de07b8af904e2147ca5880fd01c2002c1af811a81fb138c26040f78566017428e851f0e6e03dc5e694b1001601bc18382c281ef004c9b580f70982066c01740f781c211c4339800b0362061420083610762068a012c0f701fa1de4012873d001d03f6282851d00ba03dc01e801d02a202ec2988859245a03f414783611d8103f601e801d00ba147428f8471030a03f407a8a312ad2278a07ec05d143655a44ef40f5a65a246c07e868d01e900963bc80251df219941b440f781ee147c1458af904e2042439b8eca821300241af8ed881ef2be428e810901ee0c22084caf900ba147428f850509de2b2ca3180b5019a04244d18a110c3201fc067410995f209c402e85f30212269c8fc8a1c82132be42f994ad10b620cc1fc80ce81ef52b442f888510b620cc138851f0a0a059c16e85f307f20fec32f818507ba164c66b819e81eb147428f80f50e6e07a49b583be81eb14d49b5836a81e301740b240d593ae01740bd40cf9072061202dc0d5026206dc15c4057841608447d5404b860e012a01ec783007a1abc08c403d8f060f340dc803d03c23bac37b403da8824e2c6ae403189b2061200ac03d020e005406d8128802b004c29d85410226016c296803d0bb600c42a3810704b6219406781970b8e131c8c28141002a015c07a81a112a60baa067c5470a82004c17885f902dd016e02d803d0a8e0a1c163405b8026041c2a0854700ae042457c803101ee106416c805b04ce097406e80cf01e103de23e80130bb6177407b805b0a5e507a07bc013020e04242a0854700ae00c412e80dd019e032c13380f68213151c2a082f11a25015e02b8d1281ef2be408880f181a201848a8403d807a03c40848013020e00f420c8d12807b041c01e80310a8214ec00982a101ee14b4432810d082e057420c80af0226)))) (q (q (ReplayFast.packedGroup 6 0xa52014c0f12a3200bc1654021804a008401480eb2a3200bc04381128053036c0784021800a035457c84590042036c081800a80432be42278459000a03542f8802500520c3c0048099004100a657c845900a50096001802515f2009c00280d50be200a405780b1008a012c20a84170212045486690c7238a15d42ca83b3012e007406980750675012e001802515f2009c014809f065d0116a95863f0201009e1388265014500960038003015e011400c8087004d0066005801903e60092022d52b0c7e19da013c00501aa07b4013805f0032098405140298052001c07c808d004f024c04f8026805302bc0018029011a2be400280d500be028c1328139082e17c408090c70c7e05d4025806b027d00a600180170052105c0be801880532be404f804480435afc0264003800600840038425018203c423284a28007008401480030cfa027c04880268007000c6ae8091810e03c2001c021000e00a40568003013e0032010c09f004100fe08b8111007d008657c8029008a00ac05980bd0ada024409084ab060a008432b8251024607ea090c02915f2002c0068120812300a40158295031a045c138824d049602c43908091074a053c17241218396076432b81e4812719f4a4e81b8806300c40be8092805300a409b80148143014c22c8071009500562b1802f0142031c00a4029824204dc0378087005104dea8c80f0824304dca92811380de04840894137884a47140f44131801e02f429a412f822e00841d584aa811f031c0f040818102023c09c412d811a039a095c56d0ace0402094c0a30c32064a08cc339020d004e32181e9002604f407083c7008d00ae08c81770cae193c1c34025827200ac012404b80960c4a093c04b02a5049602582768247012c1f7411f8096096207fc04b01fd028e02580a2823715b4050411982ee0aec3268390814b0294a298142822b0354090819c80f701ec00440ab8156062a089c027037104462b780c682070c641878102821f0c2c151410d819a03aa084c013082e041a082c46915f1040617e867715f102160428af880af41a4b55805681b30f7c06c40fd8196505c1a3932e81f7009c0e540f9862e04e207bc31715f103d63168af881e3027c00540ef9f965f24346929100390396039807d023a032c18a40dd806205f4095409582fa03aa035c06b061a025206cc30d0879035e13482728173001405c401189da0042069c1b100150326002829c818f0014b7240bd800a0eba059c00519bd029e002924481430014304409f800a048a04ec0050c19026e0028c8e81330014450409787520e4a04ac3d70309024e1e88184811f0e140c2408b88da0612040c081030902262e18184810b16fc0c240798b6a0612036c3c9030901ae26b818480cf0b3c097405d832601744e64063843e01744ec405f861e002a02cc63d01a20df202bc05f01a9012e02e81c6808b110c0044043808a2be201fc56b083a082c0f98eaa805f19b40dc402b9c4a0eac1d98e22804b41bc83583ad1c4d00661e981850032009409b8e32804b0eac1d98e3080330f4c00c818480070f4c0c2800b000600ac01283ad1c6a08147084025863e42fa001c3d3030a002c001802507660ba409b402585da002a001c3ab0762000a010c02100ae17a475f402188f60d4410384288033431471a83ad217d00160128019000a00840218013085a00fc0599335012e00bc070800b024208b49a9870915960392017c019000a010c009803f004202cc04b8d13005e02ac95d8185071a0b74229818a8087001400c8021179a52c4005806f024100860028019015e008403780430096089c0ee404b8032012c2378af908da0614002802100de010c00580b1015e00940ba80ef003a02f42ca87090802101c2e495248097010c002802100de0064057802504f2035c094829f23c6101a021c005004201bc00c80e1010e09e2010c019015e00140128043221600841e28029056e0484013404380320014012801306e24b4c203829f00830484016c0e10015008600c80b1004a11f400280af03ba478425985a5049e442c01080298242002a010c005003200941e282a3031200360438026800b006400680af0f860034302800500f20322006c019000a00d405992ed08ca0094268849b230a1c9c0cb40058032008400c8005101a00340148603016600fc0dc866d0ce205a2014c019000a20340c2800b005a1044047802d019202ac00c80b1004a1044014860502020282016caf9001a001400c80b30fa200fc025818d01f6031c2b8400d80320034057802d02c60064057802d123e025c04a809b004a51042b7822d296649940ad91de805b247c00c80af000a20340c2800b004a17fc338853700d602ac2e8802d10ee0dec16e402d8032025c04a8aca800b00640028417072a01042b680b325da026c04b891f08e20412002c019004200b400c80050e1a1c2c393819702763572002c019004a010c002843b2345010e0128067003100b600c83d3082211c43e89435004200b439381150ade065a016c019082200940168005800a0162016c019004a134424d935314e60212015cfe5040a431200cc02b0286018c0128043005a101c885800d0032226c0a69519011207b4019818500d316642cd8af900bf00f400e4043804a5be4203802da3c64ddc20f402b80c600942b780430126) (q (ReplayFast.packedGroup 5 0x2be200cc08315f1005e0f38af8802b190c04e40138efa2be2008c77915f1002e3398af8801319c457c40078cc62be2001c05b03d900060028003011611bc57c800103da166400380f10932038400a4001813e002c0048007000611bc0088001010e04fc00c8119008d004601680028003000c23780870001002e001846f0016021c011400b81aa000c23780d10026118c00881310015004e003800308de2be4045840b082203842f880608017001c001846f15f2157c20890dd04163c12004c0d5000611bc57c84630116002431e804301a2016486e812700160d84285821f014601fc381822b03f10026003800308de2be4231800902ba027caf380128013001c001846f15f2118c0458009002e07b42cc801b05720d7c84c401b8326014c06b80a28013000c2378af908c6022c2228019003a165400440198da2001c0438227050500561ed81110065004615981248017009402940078b26000c2378af908c6022c22280070013001406a80270be2197c43f888910762184a638285009a040c1cc8619085613742704007826e000c00a81e900de0102001c003001200840038af90016004416b812b011d004600380090016008409840038042109400180ed2bce1194083400f80a202fca15801e8013001c00d80210012000c0788029001e10940f4802f26aa15d428d8096801f2be400781070ade02f4a8c80111c3a05641ed400f8bbe0444053811b025d001e00480210006001c00784252dd204bc23280e714a60062007c35303c2003c0158a5301cd00ae04395190125006e0108003003600a605c81311806078200dcaf9004200240018765003600fc0d3401b8052001406a84590142040c02f802b00f6546400d8106805300a422c844f009900be2108142804b09ac142400b800a0342004c021000600240038425001606b4083400b8012008400384250bf61804001800b03c25ba404080f9011a0f8a005ca53025a2e3a004c00501aa00840018af9004e00240058025005601c418781291d8e433c0ff857b022240f2012c00300420024005809b04f602f42ec80d9020e030c0f5400b804210940f4814302024714a03812c80132be400280d50be2002c2128143034e002403680e7280e0c3c050400b95f2009c00280d50ac602640638071020e5464005805f0252154c2c54021804a0084022808900f2548c0178112808b0084012800501aa000c57c85f1004e0114863809900e200a2022c02100062be40138045000a03542f88025015e028431f8099023e40ea022c00501aa017c187808d01f500a6013800501aa0a54864830f025100860128003004200a457c8027013e) (ReplayFast.packedGroup 4 0x1e0f481070bbe001c73880fd03dd008615980fe803702ec000801b05ba008408e806701fe078c072803a8043000400d8021009200dc07f80b5004a02fc06580c5016e0cd430d8023117222ec41f8861023a009c08580dd089a1b22013c0011426532c06740258002006c0c340218002006c01080cd05b90086082801b01d203ac01a800100520b7200dc0ff02e6006c010805d019655ac082802701ea03a401a91548043008401280cd004e00d4014c07300ed009600d805c8043006c01080cd00b9008600d80e9020a013c07481050266111428480672aa6009400e401b8892142400d80b5005203dc0be80ed015200ac298849d099a4c7400e883d004220cc1fb402b80521124284885910b620ec419931d10820e5c1bc8030803711241ee850901fe00ac265857910b2216c403922d106600b41fd8033005e0474565815f00ce04d4195803d01aa006c00e956900c500f638282f91f7e0bbc0fb82c88067059c07f402f80020322016c02b0af22174416886710b6489c1cc84cb0892142407f80a901c60194043807d00e64b2c1db888f03da01dc1bc83f300d2059c06a827d10ee5b84077810e805703dc04a40298b523f6a013c1050219009600d80d501e25d6c0be4019819a0062010c0850041008e02b8af8804303e457c401b807a))) (q (ReplayFast.packedGroup 2 0x4033801b003203c429680ff0026004406a82f9000e1d7c3b2800d000603cc06f8051017e055401c8017014a007c23e85030a4205f484f810b09aa0e0424b400381e2019c00d801101fe035417c800d01d2002c00483d500ee01d402a8002800f03c400380db006a0512003c0f10036001c01c800f0289) (q (ReplayFast.packedGroup 1 0x540bc4003800203fc00d80f1000600840098011003a0354055964d0a160abc266806502fa021c2bc845303da217416d859b105a499c37240038042) (ReplayFast.packedGroup 0 0x1fe001406a80010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34570 : (runProg 6 (evenMask 217) (s34570,get4 s34570 0) p34570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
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
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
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
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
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
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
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
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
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
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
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
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h64 h72 h76 h78 h81 h88 h91 h92 h93 h112
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34570 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3585,(R Z7507 u88 88),(R u1 Z3 1)⟩,⟨(R u22 Z1104 22),(R Z5157 u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1973,(R (R (R Z5693 u27 27) u91 91) u112 112),Z1973,Z1973⟩,⟨Z2772,Z6758,Z2772,Z2772⟩⟩,⟨⟨(R u72 Z180 72),Z3827,Z7630,(R u72 Z180 72)⟩,⟨(R (R (R Z1302 u81 81) u91 91) u93 93),(R (R Z5252 u27 27) u91 91),(R (R (R Z1302 u81 81) u91 91) u93 93),(R (R (R Z1302 u81 81) u91 91) u93 93)⟩,⟨Z2175,Z5788,Z2175,Z2175⟩,⟨(R u113 Z2921 113),(R Z6934 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z480 u12 12),Z4388,(R Z7734 u92 92),(R Z480 u12 12)⟩,⟨(R u22 Z1527 22),(R Z5363 u93 93),(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨(R u109 Z2327 109),(R Z6098 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3105,Z7032,Z3105,Z3105⟩⟩,⟨⟨(R (R Z931 u81 81) u86 86),(R Z5069 u78 78),(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨Z1756,(R (R Z5592 u27 27) u91 91),Z1756,Z1756⟩,⟨(R u113 Z2603 113),Z6438,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3299,(R Z7399 u88 88),Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z35,Z3635,Z7537,Z35⟩,⟨Z1151,(R Z5174 u78 78),Z1151,Z1151⟩,⟨Z1993,(R Z5711 u93 93),Z1993,Z1993⟩,⟨Z2815,Z6809,Z2815,Z2815⟩⟩,⟨⟨(R u65 Z233 65),Z3863,(R (R (R Z7651 u64 64) u88 88) u92 92),(R u65 Z233 65)⟩,⟨Z1319,Z5269,Z1319,Z1319⟩,⟨(R u43 Z2216 43),Z5819,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2975,Z6960,Z2975,Z2975⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4496 u27 27) u91 91) u112 112),Z7769,(R u107 Z551 107)⟩,⟨(R (R Z1567 u86 86) u93 93),(R Z5392 u112 112),(R (R Z1567 u86 86) u93 93),(R (R Z1567 u86 86) u93 93)⟩,⟨(R (R Z2381 u78 78) u112 112),Z6198,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3183,Z7141,Z3183,Z3183⟩⟩,⟨⟨(R (R Z986 u81 81) u91 91),(R Z5106 u78 78),(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,⟨(R u107 Z1827 107),Z5611,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2652,(R Z6480 u88 88),Z2652,Z2652⟩,⟨Z3328,(R Z7422 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3686,(R (R Z7577 u64 64) u88 88),(R u65 Z68 65)⟩,⟨Z1172,(R Z5190 u78 78),Z1172,Z1172⟩,⟨Z2047,(R Z5752 u93 93),Z2047,Z2047⟩,⟨Z2839,(R Z6843 u92 92),Z2839,Z2839⟩⟩,⟨⟨(R u72 Z329 72),(R Z4136 u78 78),(R Z7669 u88 88),(R u72 Z329 72)⟩,⟨Z1350,Z5294,Z1350,Z1350⟩,⟨(R u107 Z2241 107),Z5861,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2994,(R Z6976 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4612,Z7787,(R (R Z665 u78 78) u93 93)⟩,⟨Z1606,(R (R Z5526 u27 27) u91 91),Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z6322,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3203,Z7218,Z3203,Z3203⟩⟩,⟨⟨Z1003,(R Z5125 u78 78),Z1003,Z1003⟩,⟨Z1873,Z5650,Z1873,Z1873⟩,⟨Z2672,(R Z6556 u92 92),Z2672,Z2672⟩,⟨Z3417,(R Z7443 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R Z7604 u64 64),(R u65 Z130 65)⟩,⟨(R u22 Z1202 22),Z5231,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2078,Z5770,Z2078,Z2078⟩,⟨Z2867,(R Z6880 u64 64),Z2867,Z2867⟩⟩,⟨⟨(R u72 Z392 72),(R Z4212 u93 93),(R Z7688 u92 92),(R u72 Z392 72)⟩,⟨(R (R Z1437 u12 12) u27 27),(R (R Z5328 u27 27) u91 91),(R (R Z1437 u12 12) u27 27),(R (R Z1437 u12 12) u27 27)⟩,⟨(R u45 Z2309 45),Z6010,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3074 u64 64),Z7002,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z776,(R Z4708 u112 112),(R Z7832 u64 64),Z776⟩,⟨(R u16 Z1639 16),Z5548,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2532 49),Z6374,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3242,(R Z7247 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z1042,(R (R Z5141 u78 78) u93 93),Z1042,Z1042⟩,⟨(R u109 Z1924 109),(R (R Z5669 u27 27) u91 91),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2718 113),Z6638,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3500,Z7470,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,(R Z7522 u92 92),(R u1 Z18 1)⟩,⟨(R u22 Z1108 22),(R Z5161 u78 78),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1981,(R (R Z5697 u27 27) u91 91),Z1981,Z1981⟩,⟨(R Z2782 u86 86),(R Z6783 u92 92),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u76 (R u72 Z185 72) 76),Z3831,(R Z7638 u88 88),(R u76 (R u72 Z185 72) 76)⟩,⟨Z1307,(R (R Z5256 u27 27) u91 91),Z1307,Z1307⟩,⟨Z2195,Z5796,Z2195,Z2195⟩,⟨(R u113 Z2937 113),Z6938,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u76 Z488 76),Z4420,(R Z7738 u92 92),(R u76 Z488 76)⟩,⟨Z1531,(R Z5370 u93 93),Z1531,Z1531⟩,⟨(R u45 Z2331 45),(R Z6130 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3134 109),(R Z7070 u88 88),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z936,(R (R (R Z5076 u27 27) u78 78) u91 91),Z936,Z936⟩,⟨Z1774,(R (R Z5596 u27 27) u91 91),Z1774,Z1774⟩,⟨(R u113 Z2613 113),(R Z6452 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3308,Z7406,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3652,Z7557,(R u1 Z39 1)⟩,⟨Z1155,(R (R Z5178 u78 78) u112 112),Z1155,Z1155⟩,⟨Z2006,(R Z5716 u93 93),Z2006,Z2006⟩,⟨Z2821,Z6814,Z2821,Z2821⟩⟩,⟨⟨Z247,Z3874,(R Z7655 u88 88),Z247⟩,⟨Z1323,Z5273,Z1323,Z1323⟩,⟨(R u107 Z2227 107),Z5836,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2982,Z6964,Z2982,Z2982⟩⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R (R Z4512 u27 27) u91 91),Z7774,(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨(R (R Z1571 u78 78) u86 86),Z5404,(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6296,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3188,Z7189,Z3188,Z3188⟩⟩,⟨⟨Z991,(R (R Z5110 u78 78) u112 112),Z991,Z991⟩,⟨Z1837,Z5615,Z1837,Z1837⟩,⟨Z2660,(R (R Z6490 u64 64) u88 88),Z2660,Z2660⟩,⟨Z3353,(R Z7426 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z87,Z3708,(R Z7588 u92 92),Z87⟩,⟨Z1188,(R Z5197 u93 93),Z1188,Z1188⟩,⟨Z2051,(R Z5756 u112 112),Z2051,Z2051⟩,⟨Z2844,Z6850,Z2844,Z2844⟩⟩,⟨⟨(R u72 Z333 72),(R Z4152 u78 78),(R Z7675 u88 88),(R u72 Z333 72)⟩,⟨(R Z1354 u92 92),Z5300,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2245 43),(R Z5865 u112 112),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2998,(R Z6980 u88 88),Z2998,Z2998⟩⟩,⟨⟨Z688,Z4636,Z7792,Z688⟩,⟨(R (R Z1619 u91 91) u93 93),(R (R Z5530 u27 27) u91 91),(R (R Z1619 u91 91) u93 93),(R (R Z1619 u91 91) u93 93)⟩,⟨(R u113 Z2516 113),Z6334,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3207,(R Z7227 u88 88),Z3207,Z3207⟩⟩,⟨⟨Z1007,(R (R (R Z5129 u27 27) u78 78) u91 91),Z1007,Z1007⟩,⟨Z1879,(R (R (R Z5657 u27 27) u91 91) u93 93),Z1879,Z1879⟩,⟨Z2676,Z6582,Z2676,Z2676⟩,⟨Z3454,(R Z7449 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3771,Z7612,(R (R Z163 u8 8) u12 12)⟩,⟨Z1208,Z5238,Z1208,Z1208⟩,⟨(R u72 Z2085 72),(R Z5774 u112 112),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2872,Z6902,Z2872,Z2872⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4232,Z7701,(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1473,(R Z5341 u93 93),Z1473,Z1473⟩,⟨(R u109 Z2314 109),Z6044,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3079,Z7006,Z3079,Z3079⟩⟩,⟨⟨(R u16 Z793 16),Z4732,Z7837,(R u16 Z793 16)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R Z5567 u112 112),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2552 113),(R Z6398 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3252,(R (R Z7256 u64 64) u92 92),Z3252,Z3252⟩⟩,⟨⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R Z5145 u78 78) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨Z1943,(R (R (R Z5675 u27 27) u91 91) u112 112),Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R Z6688 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3506,(R Z7478 u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3604,(R Z7529 u92 92),(R u65 Z23 65)⟩,⟨(R u22 Z1112 22),(R Z5165 u78 78),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1985,(R (R (R Z5701 u27 27) u91 91) u112 112),Z1985,Z1985⟩,⟨(R Z2786 u86 86),Z6788,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u1 Z195 1),Z3848,(R (R Z7642 u64 64) u88 88),(R u1 Z195 1)⟩,⟨Z1311,(R Z5260 u93 93),Z1311,Z1311⟩,⟨Z2202,Z5806,Z2202,Z2202⟩,⟨Z2958,Z6942,Z2958,Z2958⟩⟩,⟨⟨(R u76 Z500 76),Z4460,(R (R Z7753 u64 64) u92 92),(R u76 Z500 76)⟩,⟨Z1535,Z5378,Z1535,Z1535⟩,⟨(R u45 Z2335 45),Z6154,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3145 109),(R Z7109 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z960 u27 27),(R Z5081 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1780,(R Z5600 u93 93),Z1780,Z1780⟩,⟨Z2626,(R Z6458 u88 88),Z2626,Z2626⟩,⟨(R Z3315 u112 112),(R Z7413 u92 92),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R Z7569 u88 88),(R u1 Z44 1)⟩,⟨Z1159,(R Z5182 u78 78),Z1159,Z1159⟩,⟨Z2021,(R (R Z5733 u93 93) u112 112),Z2021,Z2021⟩,⟨Z2829,(R Z6822 u88 88),Z2829,Z2829⟩⟩,⟨⟨(R u72 Z286 72),Z3879,(R (R Z7659 u64 64) u88 88),(R u72 Z286 72)⟩,⟨Z1327,Z5277,Z1327,Z1327⟩,⟨(R u107 Z2232 107),(R Z5843 u112 112),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2986,Z6968,Z2986,Z2986⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R Z4548 u93 93),Z7778,(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨Z1576,(R Z5510 u93 93),Z1576,Z1576⟩,⟨(R Z2456 u64 64),(R Z6304 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3195,Z7193,Z3195,Z3195⟩⟩,⟨⟨Z995,(R Z5114 u78 78),Z995,Z995⟩,⟨Z1853,Z5622,Z1853,Z1853⟩,⟨Z2664,Z6518,Z2664,Z2664⟩,⟨Z3372,(R Z7430 u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R (R Z7596 u64 64) u92 92),(R u65 Z115 65)⟩,⟨Z1192,Z5204,Z1192,Z1192⟩,⟨Z2057,Z5760,Z2057,Z2057⟩,⟨Z2852,(R Z6855 u64 64),Z2852,Z2852⟩⟩,⟨⟨Z340,(R Z4168 u78 78),(R Z7680 u88 88),Z340⟩,⟨Z1358,(R Z5305 u112 112),Z1358,Z1358⟩,⟨(R u107 Z2270 107),Z5972,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3031 107),Z6990,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z750,(R Z4656 u112 112),(R Z7807 u64 64),Z750⟩,⟨(R (R Z1624 u91 91) u93 93),(R Z5540 u93 93),(R (R Z1624 u91 91) u93 93),(R (R Z1624 u91 91) u93 93)⟩,⟨(R u49 Z2523 49),(R Z6346 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3211,(R Z7234 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z1019,(R (R (R (R Z5133 u27 27) u78 78) u91 91) u112 112),Z1019,Z1019⟩,⟨Z1885,(R (R (R Z5661 u27 27) u91 91) u93 93),Z1885,Z1885⟩,⟨Z2680,Z6594,Z2680,Z2680⟩,⟨Z3460,Z7455,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3795,Z7619,(R (R Z167 u8 8) u12 12)⟩,⟨(R u22 Z1216 22),Z5243,(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u72 Z2094 72),(R Z5779 u112 112),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2880,Z6906,Z2880,Z2880⟩⟩,⟨⟨(R u65 Z437 65),Z4248,Z7723,(R u65 Z437 65)⟩,⟨Z1519,(R (R (R Z5352 u27 27) u91 91) u93 93),Z1519,Z1519⟩,⟨(R u109 Z2319 109),(R Z6056 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3090,Z7014,Z3090,Z3090⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5061 u27 27) u78 78) u91 91),Z7844,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5578 u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2556 113),(R Z6410 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3261,Z7278,Z3261,Z3261⟩⟩,⟨⟨(R u22 Z1096 22),(R Z5149 u78 78),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1959,(R (R Z5680 u27 27) u91 91),Z1959,Z1959⟩,⟨(R u22 Z2749 22),(R Z6710 u64 64),(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3547,(R Z7487 u64 64),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3617,Z7533,(R u65 Z28 65)⟩,⟨(R u22 Z1116 22),(R Z5170 u78 78),(R u22 Z1116 22),(R u22 Z1116 22)⟩,⟨Z1989,(R (R Z5705 u27 27) u91 91),Z1989,Z1989⟩,⟨Z2797,(R Z6796 u92 92),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z226 65),Z3859,(R (R Z7647 u88 88) u92 92),(R u65 Z226 65)⟩,⟨Z1315,(R Z5265 u93 93),Z1315,Z1315⟩,⟨Z2206,(R Z5810 u112 112),Z2206,Z2206⟩,⟨Z2968,Z6950,Z2968,Z2968⟩⟩,⟨⟨Z512,(R (R Z4480 u27 27) u91 91),(R Z7763 u92 92),Z512⟩,⟨(R u22 Z1539 22),Z5386,(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u45 Z2339 45),Z6178,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3179 u64 64),Z7137,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z981,(R Z5102 u78 78),Z981,Z981⟩,⟨(R u43 Z1789 43),(R Z5604 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2647,(R Z6476 u88 88),Z2647,Z2647⟩,⟨Z3322,Z7418,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3677,(R Z7573 u88 88),(R u65 Z64 65)⟩,⟨Z1163,(R (R Z5186 u78 78) u112 112),Z1163,Z1163⟩,⟨Z2041,(R (R Z5745 u93 93) u112 112),Z2041,Z2041⟩,⟨Z2835,(R (R Z6828 u64 64) u88 88),Z2835,Z2835⟩⟩,⟨⟨(R Z321 u8 8),Z3884,(R Z7664 u88 88),(R Z321 u8 8)⟩,⟨Z1340,Z5284,Z1340,Z1340⟩,⟨(R u107 Z2237 107),(R Z5853 u112 112),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2990,(R (R Z6972 u88 88) u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u45 Z628 45),(R Z4572 u112 112),Z7783,(R u45 Z628 45)⟩,⟨Z1586,(R (R Z5522 u27 27) u91 91),Z1586,Z1586⟩,⟨(R u113 Z2506 113),Z6314,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3199,Z7206,Z3199,Z3199⟩⟩,⟨⟨Z999,(R Z5119 u78 78),Z999,Z999⟩,⟨Z1862,(R Z5643 u112 112),Z1862,Z1862⟩,⟨Z2668,(R Z6540 u92 92),Z2668,Z2668⟩,⟨Z3385,(R Z7434 u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,Z7600,(R u65 Z125 65)⟩,⟨(R Z1196 u88 88),(R (R Z5223 u27 27) u91 91),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2066,Z5765,Z2066,Z2066⟩,⟨(R Z2861 u64 64),Z6870,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z352,(R Z4184 u78 78),(R (R Z7684 u64 64) u88 88),Z352⟩,⟨Z1428,Z5309,Z1428,Z1428⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z5992 u92 92),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R Z3047 u91 91),(R Z6997 u92 92),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R Z772 u80 80),Z4692,(R Z7826 u64 64),(R Z772 u80 80)⟩,⟨(R u16 Z1631 16),Z5544,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u49 Z2527 49),Z6358,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3236 u64 64),(R Z7238 u92 92),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R (R Z5137 u27 27) u78 78) u91 91),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1889,(R (R Z5665 u27 27) u91 91),Z1889,Z1889⟩,⟨(R u113 Z2708 113),Z6612,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3493,(R Z7460 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3811,Z7625,(R u76 Z175 76)⟩,⟨(R Z1276 u27 27),(R (R Z5248 u27 27) u91 91),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5783,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2890 u88 88),Z6913,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4296 u112 112),Z7728,(R u65 Z449 65)⟩,⟨Z1523,(R (R Z5359 u27 27) u91 91),Z1523,Z1523⟩,⟨(R u109 Z2323 109),Z6068,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3101 u92 92),(R Z7026 u64 64),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z907,(R Z5065 u78 78),(R Z7850 u64 64),Z907⟩,⟨Z1731,Z5586,Z1731,Z1731⟩,⟨(R u49 Z2576 49),Z6422,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3292,Z7287,Z3292,Z3292⟩⟩,⟨⟨(R u22 Z1100 22),(R Z5153 u78 78),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1966,(R (R Z5687 u27 27) u91 91),Z1966,Z1966⟩,⟨Z2762,Z6722,Z2762,Z2762⟩,⟨Z3559,(R (R Z7502 u88 88) u92 92),Z3559,Z3559⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3586,(R Z7508 u88 88),(R u1 Z5 1)⟩,⟨(R u22 Z1105 22),(R Z5158 u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1975,(R (R Z5694 u27 27) u91 91),Z1975,Z1975⟩,⟨Z2774,Z6779,Z2774,Z2774⟩⟩,⟨⟨(R u76 Z181 76),Z3828,(R Z7632 u64 64),(R u76 Z181 76)⟩,⟨(R (R Z1304 u81 81) u91 91),(R (R (R Z5253 u27 27) u91 91) u112 112),(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,⟨Z2176,Z5789,Z2176,Z2176⟩,⟨(R u113 Z2924 113),Z6935,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4396,(R Z7735 u92 92),(R Z483 u12 12)⟩,⟨(R u22 Z1528 22),(R Z5364 u93 93),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u109 Z2328 109),Z6110,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3108 45),(R Z7033 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z932 u81 81) u86 86),(R Z5071 u78 78),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨Z1768,(R (R (R Z5593 u27 27) u91 91) u112 112),Z1768,Z1768⟩,⟨(R u113 Z2604 113),Z6442,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3301,(R Z7401 u92 92),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,(R Z7538 u64 64),(R u1 Z36 1)⟩,⟨Z1152,(R Z5175 u78 78),Z1152,Z1152⟩,⟨Z1994,(R (R Z5712 u93 93) u112 112),Z1994,Z1994⟩,⟨Z2817,Z6811,Z2817,Z2817⟩⟩,⟨⟨(R u65 Z237 65),Z3866,(R Z7652 u88 88),(R u65 Z237 65)⟩,⟨Z1320,Z5270,Z1320,Z1320⟩,⟨(R u43 Z2217 43),(R Z5828 u112 112),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2976,(R Z6961 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4500 u27 27) u91 91),Z7770,(R u107 Z556 107)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5393,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6218,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3184 u64 64),Z7142,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R (R Z988 u81 81) u91 91),(R Z5107 u78 78),(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,⟨(R u107 Z1828 107),(R Z5612 u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2653,(R Z6482 u88 88),Z2653,Z2653⟩,⟨Z3337,(R Z7423 u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3694,(R Z7578 u92 92),(R u65 Z69 65)⟩,⟨Z1185,(R Z5191 u78 78),Z1185,Z1185⟩,⟨Z2048,Z5753,Z2048,Z2048⟩,⟨Z2840,(R (R Z6847 u64 64) u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u72 Z330 72),(R Z4140 u78 78),(R (R Z7672 u64 64) u88 88),(R u72 Z330 72)⟩,⟨Z1351,Z5295,Z1351,Z1351⟩,⟨Z2242,Z5862,Z2242,Z2242⟩,⟨Z2995,(R Z6977 u88 88),Z2995,Z2995⟩⟩,⟨⟨(R u16 Z682 16),Z4616,Z7788,(R u16 Z682 16)⟩,⟨Z1607,(R (R (R Z5527 u27 27) u91 91) u112 112),Z1607,Z1607⟩,⟨(R u113 Z2512 113),Z6326,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3204,Z7219,Z3204,Z3204⟩⟩,⟨⟨Z1004,(R Z5126 u78 78),Z1004,Z1004⟩,⟨Z1875,(R (R (R Z5653 u27 27) u91 91) u93 93),Z1875,Z1875⟩,⟨Z2673,(R Z6562 u92 92),Z2673,Z2673⟩,⟨Z3418,(R Z7444 u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z139,Z3763,Z7607,Z139⟩,⟨(R u22 Z1203 22),(R (R Z5235 u27 27) u91 91),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨(R u72 Z2079 72),Z5771,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2868,(R Z6882 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4216,(R Z7693 u92 92),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R Z1439 u12 12),Z5330,(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2311 45),Z6014,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3075 u64 64),Z7003,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u16 Z780 16),Z4712,Z7833,(R u16 Z780 16)⟩,⟨(R u16 Z1642 16),Z5549,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2549 113),Z6384,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3244,(R Z7248 u92 92),Z3244,Z3244⟩⟩,⟨⟨(R u22 Z1044 22),(R (R Z5142 u78 78) u93 93),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u109 Z1925 109),(R (R Z5670 u27 27) u91 91),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2719 113),Z6646,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3501,Z7472,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,(R Z7525 u92 92),(R u65 Z19 65)⟩,⟨(R u22 Z1109 22),(R Z5162 u78 78),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1982,(R (R (R Z5698 u27 27) u91 91) u112 112),Z1982,Z1982⟩,⟨(R Z2783 u86 86),Z6784,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u72 Z186 72),Z3842,(R Z7639 u88 88),(R u72 Z186 72)⟩,⟨Z1308,(R (R Z5257 u27 27) u91 91),Z1308,Z1308⟩,⟨Z2197,(R Z5797 u112 112),Z2197,Z2197⟩,⟨Z2942,Z6939,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z489 76),(R Z4428 u93 93),(R Z7739 u92 92),(R u76 Z489 76)⟩,⟨Z1532,Z5373,Z1532,Z1532⟩,⟨(R u45 Z2332 45),Z6133,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3137 109),Z7086,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z957 u27 27),(R (R Z5077 u78 78) u93 93),(R Z957 u27 27),(R Z957 u27 27)⟩,⟨Z1775,(R (R Z5597 u27 27) u91 91),Z1775,Z1775⟩,⟨(R u113 Z2614 113),(R (R Z6454 u88 88) u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R Z3311 u112 112),(R Z7410 u64 64),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3653,(R Z7560 u64 64),(R u1 Z40 1)⟩,⟨Z1156,(R Z5179 u78 78),Z1156,Z1156⟩,⟨Z2017,(R (R Z5720 u93 93) u112 112),Z2017,Z2017⟩,⟨Z2822,(R Z6817 u64 64),Z2822,Z2822⟩⟩,⟨⟨(R u22 Z267 22),Z3875,(R Z7656 u88 88),(R u22 Z267 22)⟩,⟨Z1324,Z5274,Z1324,Z1324⟩,⟨(R u107 Z2228 107),Z5837,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2983,Z6965,Z2983,Z2983⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R Z4516 u93 93),(R Z7775 u64 64),(R (R u76 Z613 76) u80 80)⟩,⟨Z1572,Z5405,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6298,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3189,(R Z7190 u88 88),Z3189,Z3189⟩⟩,⟨⟨Z992,(R Z5111 u78 78),Z992,Z992⟩,⟨Z1849,Z5616,Z1849,Z1849⟩,⟨Z2661,(R (R Z6492 u64 64) u88 88),Z2661,Z2661⟩,⟨Z3355,(R Z7427 u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3710,(R Z7589 u92 92),(R u1 Z89 1)⟩,⟨Z1189,Z5198,Z1189,Z1189⟩,⟨Z2052,Z5757,Z2052,Z2052⟩,⟨Z2846,Z6851,Z2846,Z2846⟩⟩,⟨⟨(R u72 Z334 72),(R Z4156 u78 78),(R (R Z7677 u64 64) u88 88),(R u72 Z334 72)⟩,⟨(R Z1355 u92 92),Z5301,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2247 43),Z5869,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2999,(R (R Z6981 u64 64) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z696,Z4640,(R Z7793 u64 64),Z696⟩,⟨(R (R Z1620 u91 91) u93 93),(R (R Z5531 u27 27) u91 91),(R (R Z1620 u91 91) u93 93),(R (R Z1620 u91 91) u93 93)⟩,⟨(R u113 Z2518 113),Z6336,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3208,(R (R Z7228 u88 88) u92 92),Z3208,Z3208⟩⟩,⟨⟨Z1008,(R (R (R Z5130 u27 27) u78 78) u91 91),Z1008,Z1008⟩,⟨Z1880,(R (R (R (R Z5658 u27 27) u91 91) u93 93) u112 112),Z1880,Z1880⟩,⟨Z2677,Z6586,Z2677,Z2677⟩,⟨Z3455,(R Z7451 u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3774,Z7613,(R Z164 u8 8)⟩,⟨Z1210,Z5240,Z1210,Z1210⟩,⟨Z2087,Z5776,Z2087,Z2087⟩,⟨Z2874,Z6903,Z2874,Z2874⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R Z4236 u112 112),Z7703,(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1483,Z5343,Z1483,Z1483⟩,⟨(R u109 Z2315 109),Z6050,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3080,Z7007,Z3080,Z3080⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),(R Z5057 u78 78),(R Z7839 u64 64),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R (R Z1674 u80 80) u92 92),Z5570,(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨(R u113 Z2553 113),(R Z6402 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3255,Z7260,Z3255,Z3255⟩⟩,⟨⟨(R (R Z1091 u81 81) u86 86),(R (R Z5146 u78 78) u93 93),(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨Z1950,(R (R Z5676 u27 27) u91 91),Z1950,Z1950⟩,⟨Z2731,Z6690,Z2731,Z2731⟩,⟨Z3528,Z7479,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,(R (R Z7530 u64 64) u92 92),(R u65 Z24 65)⟩,⟨(R u22 Z1113 22),(R Z5166 u78 78),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1986,(R (R Z5702 u27 27) u91 91),Z1986,Z1986⟩,⟨Z2787,Z6789,Z2787,Z2787⟩⟩,⟨⟨(R u1 Z206 1),Z3849,(R (R Z7643 u88 88) u92 92),(R u1 Z206 1)⟩,⟨Z1312,(R Z5262 u93 93),Z1312,Z1312⟩,⟨Z2203,(R Z5807 u112 112),Z2203,Z2203⟩,⟨Z2959,Z6944,Z2959,Z2959⟩⟩,⟨⟨(R u76 Z501 76),Z4464,(R Z7756 u92 92),(R u76 Z501 76)⟩,⟨(R u22 Z1536 22),Z5380,(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u45 Z2336 45),(R Z6166 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3153 u93 93),(R Z7114 u88 88),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z968,(R Z5082 u78 78),Z968,Z968⟩,⟨Z1781,(R Z5601 u93 93),Z1781,Z1781⟩,⟨Z2628,(R Z6460 u88 88),Z2628,Z2628⟩,⟨(R Z3316 u112 112),Z7414,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R Z7570 u88 88),(R u1 Z45 1)⟩,⟨Z1160,(R (R Z5183 u78 78) u112 112),Z1160,Z1160⟩,⟨Z2028,(R Z5736 u93 93),Z2028,Z2028⟩,⟨Z2831,(R Z6823 u88 88),Z2831,Z2831⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3880,(R Z7661 u88 88),(R (R Z298 u78 78) u86 86)⟩,⟨Z1333,Z5278,Z1333,Z1333⟩,⟨(R u107 Z2233 107),(R Z5844 u112 112),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2987,Z6969,Z2987,Z2987⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z4556,Z7779,(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨Z1580,Z5511,Z1580,Z1580⟩,⟨(R u49 Z2490 49),Z6306,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3196,Z7198,Z3196,Z3196⟩⟩,⟨⟨Z996,(R (R (R Z5115 u27 27) u78 78) u91 91),Z996,Z996⟩,⟨Z1856,(R Z5633 u112 112),Z1856,Z1856⟩,⟨Z2665,Z6520,Z2665,Z2665⟩,⟨Z3373,(R Z7431 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,Z7597,(R u65 Z116 65)⟩,⟨Z1193,Z5205,Z1193,Z1193⟩,⟨Z2060,Z5761,Z2060,Z2060⟩,⟨Z2853,Z6863,Z2853,Z2853⟩⟩,⟨⟨Z341,(R (R Z4172 u78 78) u112 112),(R (R Z7681 u64 64) u88 88),Z341⟩,⟨(R Z1359 u92 92),(R Z5306 u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2271 107),Z5978,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u107 Z3033 107),(R Z6991 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z761,(R Z4676 u112 112),Z7808,Z761⟩,⟨Z1625,(R Z5541 u93 93),Z1625,Z1625⟩,⟨(R u49 Z2524 49),Z6350,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3232 u64 64),(R Z7235 u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1025,(R (R (R Z5134 u27 27) u78 78) u91 91),Z1025,Z1025⟩,⟨Z1886,(R (R (R Z5662 u27 27) u91 91) u93 93),Z1886,Z1886⟩,⟨Z2681,(R Z6598 u64 64),Z2681,Z2681⟩,⟨Z3471,Z7456,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z3799,(R Z7622 u64 64),(R u76 (R u72 Z172 72) 76)⟩,⟨Z1219,Z5244,Z1219,Z1219⟩,⟨(R Z2096 u112 112),(R Z5780 u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2883,(R Z6907 u92 92),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z440 65),Z4252,Z7724,(R u65 Z440 65)⟩,⟨Z1520,(R (R Z5353 u27 27) u91 91),Z1520,Z1520⟩,⟨(R u109 Z2320 109),(R Z6062 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3095,Z7018,Z3095,Z3095⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5062 u78 78) u93 93),(R Z7845 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5579 u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2557 113),Z6414,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3262,Z7283,Z3262,Z3262⟩⟩,⟨⟨(R u22 Z1097 22),(R Z5150 u78 78),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1962,(R (R Z5681 u27 27) u91 91),Z1962,Z1962⟩,⟨(R u22 Z2750 22),(R Z6712 u64 64),(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3550,(R Z7488 u64 64),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3618,Z7534,(R u65 Z30 65)⟩,⟨Z1148,(R Z5171 u78 78),Z1148,Z1148⟩,⟨Z1990,(R (R Z5706 u27 27) u91 91),Z1990,Z1990⟩,⟨Z2807,Z6797,Z2807,Z2807⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R (R Z7648 u88 88) u92 92),(R u65 Z227 65)⟩,⟨Z1316,(R Z5266 u93 93),Z1316,Z1316⟩,⟨(R u43 Z2210 43),Z5815,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2970,Z6954,Z2970,Z2970⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4484 u27 27) u91 91),(R Z7764 u92 92),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1542,Z5389,Z1542,Z1542⟩,⟨(R u109 Z2360 109),Z6182,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3180 u64 64),Z7138,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z983 u81 81) u91 91),(R (R (R Z5103 u27 27) u78 78) u91 91),(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨(R u107 Z1815 107),(R Z5605 u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2648,(R Z6477 u88 88),Z2648,Z2648⟩,⟨Z3324,Z7419,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R Z7574 u88 88),(R u65 Z65 65)⟩,⟨Z1164,(R Z5187 u78 78),Z1164,Z1164⟩,⟨Z2043,(R (R Z5746 u93 93) u112 112),Z2043,Z2043⟩,⟨Z2836,Z6833,Z2836,Z2836⟩⟩,⟨⟨(R Z323 u8 8),Z3885,(R Z7665 u88 88),(R Z323 u8 8)⟩,⟨Z1341,Z5285,Z1341,Z1341⟩,⟨(R u107 Z2238 107),(R Z5854 u112 112),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2991,(R Z6973 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u45 Z634 45),Z4576,Z7784,(R u45 Z634 45)⟩,⟨Z1587,(R (R Z5523 u27 27) u91 91),Z1587,Z1587⟩,⟨(R u113 Z2507 113),Z6316,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3200,(R Z7215 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z1000,(R (R Z5122 u78 78) u112 112),Z1000,Z1000⟩,⟨Z1863,(R Z5644 u112 112),Z1863,Z1863⟩,⟨Z2669,(R Z6550 u92 92),Z2669,Z2669⟩,⟨Z3388,Z7435,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,Z7601,(R u65 Z126 65)⟩,⟨(R Z1197 u88 88),(R Z5224 u93 93),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2072 u8 8),Z5766,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R Z2864 u64 64),Z6871,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4188 u78 78),(R Z7685 u88 88),(R u72 Z380 72)⟩,⟨Z1431,Z5310,Z1431,Z1431⟩,⟨(R u107 (R u76 Z2278 76) 107),Z5994,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3052,(R Z6999 u92 92),Z3052,Z3052⟩⟩,⟨⟨(R Z773 u80 80),(R Z4696 u112 112),Z7828,(R Z773 u80 80)⟩,⟨(R u16 Z1633 16),Z5545,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u49 Z2528 49),(R Z6362 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3238,Z7239,Z3238,Z3238⟩⟩,⟨⟨(R Z1038 u88 88),(R (R Z5138 u78 78) u93 93),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1890,(R (R Z5666 u27 27) u91 91),Z1890,Z1890⟩,⟨(R u113 Z2712 113),Z6614,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3495,Z7464,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3823,(R Z7626 u64 64),(R u76 Z176 76)⟩,⟨(R Z1278 u27 27),(R (R Z5249 u27 27) u91 91),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5784,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2891 u88 88),Z6915,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨Z455,Z4308,(R Z7729 u64 64),Z455⟩,⟨(R u22 Z1524 22),(R (R Z5360 u27 27) u91 91),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u109 Z2324 109),Z6074,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3102 u92 92),Z7027,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z923,(R Z5066 u78 78),(R Z7851 u64 64),Z923⟩,⟨Z1742,(R (R (R Z5587 u27 27) u91 91) u93 93),Z1742,Z1742⟩,⟨(R u49 Z2579 49),Z6426,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3294,Z7288,Z3294,Z3294⟩⟩,⟨⟨(R u22 Z1101 22),(R Z5154 u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1967,(R (R (R Z5688 u27 27) u91 91) u112 112),Z1967,Z1967⟩,⟨Z2763,Z6725,Z2763,Z2763⟩,⟨Z3570,(R Z7503 u88 88),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3587,(R (R Z7511 u64 64) u88 88),(R u1 Z6 1)⟩,⟨(R u22 Z1106 22),(R Z5159 u78 78),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1976,(R (R Z5695 u27 27) u91 91),Z1976,Z1976⟩,⟨Z2777,Z6780,Z2777,Z2777⟩⟩,⟨⟨(R u76 Z182 76),Z3829,(R (R Z7633 u88 88) u92 92),(R u76 Z182 76)⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R Z5254 u27 27) u91 91),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2177,(R Z5791 u112 112),Z2177,Z2177⟩,⟨(R u113 Z2928 113),(R Z6936 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z484,(R Z4404 u112 112),(R Z7736 u92 92),Z484⟩,⟨Z1529,(R Z5366 u93 93),Z1529,Z1529⟩,⟨Z2329,Z6118,Z2329,Z2329⟩,⟨(R u45 Z3115 45),(R Z7035 u64 64),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z933 u81 81),(R Z5072 u78 78),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1770,(R (R Z5594 u27 27) u91 91),Z1770,Z1770⟩,⟨(R u113 Z2605 113),(R Z6446 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3303,Z7402,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,Z7554,(R u1 Z37 1)⟩,⟨Z1153,(R Z5176 u78 78),Z1153,Z1153⟩,⟨Z1995,(R Z5714 u93 93),Z1995,Z1995⟩,⟨Z2818,Z6812,Z2818,Z2818⟩⟩,⟨⟨(R u65 Z239 65),Z3868,(R Z7653 u88 88),(R u65 Z239 65)⟩,⟨Z1321,Z5271,Z1321,Z1321⟩,⟨(R u43 Z2222 43),(R Z5829 u112 112),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2978,Z6962,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4504 u27 27) u91 91),Z7771,(R u76 Z593 76)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),Z5397,(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6226,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3185,Z7143,Z3185,Z3185⟩⟩,⟨⟨Z989,(R Z5108 u78 78),Z989,Z989⟩,⟨(R u107 Z1830 107),Z5613,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2654,(R Z6484 u88 88),Z2654,Z2654⟩,⟨Z3351,(R (R Z7424 u88 88) u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3696,Z7584,(R u65 Z70 65)⟩,⟨Z1186,(R Z5192 u78 78),Z1186,Z1186⟩,⟨Z2049,Z5754,Z2049,Z2049⟩,⟨Z2841,Z6848,Z2841,Z2841⟩⟩,⟨⟨(R u72 Z331 72),(R (R (R Z4144 u27 27) u78 78) u91 91),(R Z7673 u88 88),(R u72 Z331 72)⟩,⟨Z1352,Z5297,Z1352,Z1352⟩,⟨(R u43 Z2243 43),(R Z5863 u112 112),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2996,(R Z6978 u88 88),Z2996,Z2996⟩⟩,⟨⟨(R u16 Z683 16),Z4620,(R Z7790 u64 64),(R u16 Z683 16)⟩,⟨Z1608,(R (R Z5528 u27 27) u91 91),Z1608,Z1608⟩,⟨(R u113 Z2513 113),Z6330,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3205,Z7223,Z3205,Z3205⟩⟩,⟨⟨Z1005,(R (R (R (R Z5127 u27 27) u78 78) u91 91) u93 93),Z1005,Z1005⟩,⟨Z1876,(R (R (R Z5654 u27 27) u91 91) u93 93),Z1876,Z1876⟩,⟨Z2674,(R (R Z6568 u64 64) u92 92),Z2674,Z2674⟩,⟨Z3451,(R Z7447 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3765,Z7608,Z141⟩,⟨(R u22 Z1205 22),(R Z5236 u93 93),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2081,Z5772,Z2081,Z2081⟩,⟨Z2869,(R Z6883 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4220,(R Z7695 u92 92),(R (R u72 Z401 72) u80 80)⟩,⟨Z1471,(R Z5335 u112 112),Z1471,Z1471⟩,⟨(R u45 Z2312 45),Z6034,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3077 u64 64),Z7004,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u16 Z781 16),Z4716,Z7834,(R u16 Z781 16)⟩,⟨(R Z1647 u64 64),Z5550,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2550 113),Z6386,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3246,(R Z7253 u92 92),Z3246,Z3246⟩⟩,⟨⟨Z1084,(R (R (R Z5143 u78 78) u93 93) u112 112),Z1084,Z1084⟩,⟨(R u109 Z1931 109),(R (R Z5671 u27 27) u91 91),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),Z6674,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3503,Z7474,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R Z7526 u92 92),(R u65 Z20 65)⟩,⟨(R u22 Z1110 22),(R Z5163 u78 78),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1983,(R (R (R Z5699 u27 27) u91 91) u112 112),Z1983,Z1983⟩,⟨(R Z2784 u86 86),Z6786,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u76 Z187 76),Z3843,(R Z7640 u88 88),(R u76 Z187 76)⟩,⟨Z1309,(R Z5258 u93 93),Z1309,Z1309⟩,⟨Z2200,Z5798,Z2200,Z2200⟩,⟨Z2946,Z6940,Z2946,Z2946⟩⟩,⟨⟨Z495,Z4432,(R (R Z7740 u64 64) u92 92),Z495⟩,⟨(R u22 Z1533 22),Z5375,(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨(R u45 Z2333 45),Z6134,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3139 109),Z7098,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z958 u27 27),(R Z5078 u78 78),(R Z958 u27 27),(R Z958 u27 27)⟩,⟨Z1778,(R Z5598 u93 93),Z1778,Z1778⟩,⟨(R u113 Z2616 113),(R (R Z6456 u88 88) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨(R Z3313 u112 112),(R Z7411 u88 88),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3654,(R Z7567 u88 88),(R u1 Z41 1)⟩,⟨Z1157,(R Z5180 u78 78),Z1157,Z1157⟩,⟨Z2018,(R Z5723 u93 93),Z2018,Z2018⟩,⟨Z2823,(R (R Z6819 u88 88) u92 92),Z2823,Z2823⟩⟩,⟨⟨(R Z269 u8 8),Z3876,(R Z7657 u88 88),(R Z269 u8 8)⟩,⟨Z1325,Z5275,Z1325,Z1325⟩,⟨(R u107 Z2229 107),(R Z5838 u112 112),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2984,Z6966,Z2984,Z2984⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),(R (R Z4536 u93 93) u112 112),Z7776,(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨Z1574,(R Z5408 u112 112),Z1574,Z1574⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6300,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3191,Z7191,Z3191,Z3191⟩⟩,⟨⟨Z993,(R Z5112 u78 78),Z993,Z993⟩,⟨Z1850,Z5618,Z1850,Z1850⟩,⟨Z2662,(R Z6494 u92 92),Z2662,Z2662⟩,⟨Z3357,(R Z7428 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3713,(R Z7593 u92 92),(R u1 Z91 1)⟩,⟨Z1190,Z5199,Z1190,Z1190⟩,⟨Z2054,Z5758,Z2054,Z2054⟩,⟨Z2847,Z6852,Z2847,Z2847⟩⟩,⟨⟨(R u72 Z335 72),(R Z4160 u78 78),(R Z7678 u88 88),(R u72 Z335 72)⟩,⟨(R Z1356 u92 92),(R Z5303 u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2248 43),Z5871,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3005 43),(R Z6982 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z724,Z4644,(R Z7795 u64 64),Z724⟩,⟨(R (R Z1621 u91 91) u93 93),(R Z5532 u93 93),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6338,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3209,(R Z7229 u88 88),Z3209,Z3209⟩⟩,⟨⟨Z1009,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1009,Z1009⟩,⟨Z1882,(R (R (R Z5659 u27 27) u91 91) u93 93),Z1882,Z1882⟩,⟨Z2678,Z6588,Z2678,Z2678⟩,⟨Z3456,(R (R Z7452 u64 64) u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3793,(R Z7617 u64 64),(R Z165 u12 12)⟩,⟨(R u22 Z1212 22),Z5241,(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u72 Z2088 72),Z5777,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2877,Z6904,Z2877,Z2877⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4240,(R Z7704 u64 64),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1489,Z5348,Z1489,Z1489⟩,⟨(R u109 Z2316 109),Z6052,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3083,(R Z7008 u64 64),Z3083,Z3083⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5059 u78 78),(R Z7841 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z5572 u112 112),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2554 113),(R Z6404 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3258,Z7261,Z3258,Z3258⟩⟩,⟨⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R Z5147 u78 78) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨Z1955,(R (R Z5678 u27 27) u91 91),Z1955,Z1955⟩,⟨Z2734,Z6694,Z2734,Z2734⟩,⟨Z3540,Z7484,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3614,Z7531,(R u65 Z25 65)⟩,⟨(R u22 Z1114 22),(R (R Z5167 u78 78) u112 112),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1987,(R (R Z5703 u27 27) u91 91),Z1987,Z1987⟩,⟨Z2795,(R Z6792 u64 64),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R (R Z7644 u88 88) u92 92),(R u65 Z221 65)⟩,⟨Z1313,(R (R Z5263 u93 93) u112 112),Z1313,Z1313⟩,⟨Z2204,(R Z5808 u112 112),Z2204,Z2204⟩,⟨Z2962,(R Z6945 u64 64),Z2962,Z2962⟩⟩,⟨⟨Z505,(R (R (R Z4472 u27 27) u91 91) u93 93),(R Z7759 u92 92),Z505⟩,⟨(R u22 Z1537 22),Z5382,(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u45 Z2337 45),Z6174,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,(R Z7128 u92 92),Z3158,Z3158⟩⟩,⟨⟨Z969,(R (R Z5083 u78 78) u112 112),Z969,Z969⟩,⟨Z1782,(R Z5602 u93 93),Z1782,Z1782⟩,⟨Z2645,(R Z6464 u88 88),Z2645,Z2645⟩,⟨Z3318,Z7415,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3674,(R Z7571 u88 88),(R u65 Z62 65)⟩,⟨Z1161,(R (R Z5184 u78 78) u112 112),Z1161,Z1161⟩,⟨Z2032,(R (R Z5743 u93 93) u112 112),Z2032,Z2032⟩,⟨Z2833,(R Z6824 u88 88),Z2833,Z2833⟩⟩,⟨⟨Z300,Z3881,(R Z7662 u88 88),Z300⟩,⟨Z1338,Z5281,Z1338,Z1338⟩,⟨(R u107 Z2234 107),(R Z5845 u112 112),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2988,(R Z6970 u64 64),Z2988,Z2988⟩⟩,⟨⟨Z618,Z4560,(R Z7781 u64 64),Z618⟩,⟨Z1581,(R Z5516 u112 112),Z1581,Z1581⟩,⟨(R u49 Z2496 49),(R Z6310 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3197,Z7200,Z3197,Z3197⟩⟩,⟨⟨Z997,(R (R Z5116 u78 78) u93 93),Z997,Z997⟩,⟨Z1858,Z5635,Z1858,Z1858⟩,⟨Z2666,(R Z6534 u92 92),Z2666,Z2666⟩,⟨Z3375,(R Z7432 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3739,Z7598,(R u65 Z117 65)⟩,⟨Z1194,Z5206,Z1194,Z1194⟩,⟨Z2061,(R Z5763 u112 112),Z2061,Z2061⟩,⟨Z2856,Z6865,Z2856,Z2856⟩⟩,⟨⟨Z343,(R Z4176 u78 78),(R Z7682 u88 88),Z343⟩,⟨Z1424,Z5307,Z1424,Z1424⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z5984 u88 88),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u107 Z3037 107),(R Z6992 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z764,Z4684,Z7813,Z764⟩,⟨(R u16 Z1628 16),Z5542,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2525 49),(R Z6354 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3234 u64 64),(R Z7236 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1031,(R (R (R Z5135 u27 27) u78 78) u91 91),Z1031,Z1031⟩,⟨Z1887,(R (R Z5663 u27 27) u91 91),Z1887,Z1887⟩,⟨(R u49 Z2682 49),(R Z6600 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3488,Z7457,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3800,Z7623,(R u72 Z173 72)⟩,⟨(R Z1226 u8 8),Z5245,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5781 u112 112),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2888 u88 88),Z6908,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4268 u27 27) u91 91),(R Z7726 u64 64),(R u65 Z443 65)⟩,⟨(R u22 Z1521 22),(R (R Z5356 u27 27) u91 91),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 Z2321 109),(R Z6064 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3099,(R Z7021 u64 64),Z3099,Z3099⟩⟩,⟨⟨Z883,(R Z5063 u78 78),(R Z7847 u64 64),Z883⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5580 u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),Z6416,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3263,Z7284,Z3263,Z3263⟩⟩,⟨⟨(R u22 Z1098 22),(R Z5151 u78 78),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1964,(R (R (R Z5682 u27 27) u91 91) u112 112),Z1964,Z1964⟩,⟨(R u22 Z2754 22),Z6718,(R u22 Z2754 22),(R u22 Z2754 22)⟩,⟨Z3553,(R Z7489 u88 88),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3620,Z7535,(R u65 Z32 65)⟩,⟨Z1149,(R Z5172 u78 78),Z1149,Z1149⟩,⟨Z1991,(R (R Z5707 u27 27) u91 91),Z1991,Z1991⟩,⟨Z2809,Z6801,Z2809,Z2809⟩⟩,⟨⟨(R u65 Z231 65),Z3861,(R (R Z7649 u88 88) u92 92),(R u65 Z231 65)⟩,⟨Z1317,(R Z5267 u93 93),Z1317,Z1317⟩,⟨(R u43 Z2212 43),Z5816,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2971,Z6955,Z2971,Z2971⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z4488 u27 27) u91 91),(R (R Z7765 u64 64) u92 92),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1558,Z5390,Z1558,Z1558⟩,⟨(R u109 Z2361 109),(R Z6186 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3181 u64 64),Z7139,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R (R Z984 u81 81) u91 91),(R (R Z5104 u78 78) u93 93),(R (R Z984 u81 81) u91 91),(R (R Z984 u81 81) u91 91)⟩,⟨(R u107 Z1818 107),(R Z5606 u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2650,(R Z6478 u88 88),Z2650,Z2650⟩,⟨Z3325,Z7420,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3682,(R Z7575 u88 88),(R u65 Z66 65)⟩,⟨Z1165,(R Z5188 u78 78),Z1165,Z1165⟩,⟨Z2044,(R Z5748 u93 93),Z2044,Z2044⟩,⟨Z2837,(R Z6839 u92 92),Z2837,Z2837⟩⟩,⟨⟨(R Z325 u8 8),(R Z4124 u78 78),(R Z7667 u88 88),(R Z325 u8 8)⟩,⟨Z1342,Z5288,Z1342,Z1342⟩,⟨(R u107 Z2239 107),(R Z5856 u112 112),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2992,(R Z6974 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u109 Z657 109),Z4584,Z7785,(R u109 Z657 109)⟩,⟨Z1588,(R (R Z5524 u27 27) u91 91),Z1588,Z1588⟩,⟨(R u113 Z2508 113),Z6318,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3201,Z7216,Z3201,Z3201⟩⟩,⟨⟨Z1001,(R Z5123 u78 78),Z1001,Z1001⟩,⟨Z1866,(R Z5645 u112 112),Z1866,Z1866⟩,⟨Z2670,(R Z6552 u92 92),Z2670,Z2670⟩,⟨Z3413,Z7440,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3760,Z7602,(R u65 Z127 65)⟩,⟨(R Z1198 u88 88),Z5225,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2074 u8 8),Z5768,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨(R Z2865 u64 64),Z6872,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u72 Z383 72),Z4200,(R (R Z7686 u64 64) u88 88),(R u72 Z383 72)⟩,⟨(R (R Z1434 u12 12) u27 27),Z5311,(R (R Z1434 u12 12) u27 27),(R (R Z1434 u12 12) u27 27)⟩,⟨(R u45 Z2299 45),Z6006,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3067,(R (R Z7000 u64 64) u92 92),Z3067,Z3067⟩⟩,⟨⟨(R Z774 u80 80),(R Z4700 u112 112),(R Z7829 u64 64),(R Z774 u80 80)⟩,⟨Z1636,(R Z5546 u112 112),Z1636,Z1636⟩,⟨(R u49 Z2529 49),(R Z6364 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3239,Z7244,Z3239,Z3239⟩⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R Z5139 u78 78) u93 93),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u45 Z1892 45),(R (R (R Z5667 u27 27) u91 91) u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2713 113),Z6622,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3496,Z7468,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z3825,Z7628,(R u76 (R u72 Z178 72) 76)⟩,⟨Z1290,(R (R Z5250 u27 27) u91 91),Z1290,Z1290⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5786,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2892 u88 88),(R Z6916 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z459,(R (R Z4376 u27 27) u91 91),(R Z7732 u64 64),Z459⟩,⟨Z1525,(R (R Z5361 u27 27) u91 91),Z1525,Z1525⟩,⟨(R u109 Z2325 109),Z6086,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3103 u92 92),(R Z7030 u64 64),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z924,(R Z5067 u78 78),(R Z7852 u64 64),Z924⟩,⟨Z1754,(R (R Z5588 u27 27) u91 91),Z1754,Z1754⟩,⟨(R u49 Z2588 49),Z6430,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3295,(R Z7289 u64 64),Z3295,Z3295⟩⟩,⟨⟨(R u22 Z1102 22),(R Z5155 u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1969,(R (R Z5689 u27 27) u91 91),Z1969,Z1969⟩,⟨Z2768,Z6727,Z2768,Z2768⟩,⟨Z3581,(R Z7504 u88 88),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3589,(R Z7512 u92 92),(R u1 Z9 1)⟩,⟨(R u22 Z1107 22),(R (R Z5160 u78 78) u112 112),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1979,(R (R Z5696 u27 27) u91 91),Z1979,Z1979⟩,⟨Z2781,(R Z6781 u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u76 (R u72 Z184 72) 76),Z3830,(R Z7635 u88 88),(R u76 (R u72 Z184 72) 76)⟩,⟨(R (R (R Z1306 u81 81) u91 91) u93 93),(R (R Z5255 u27 27) u91 91),(R (R (R Z1306 u81 81) u91 91) u93 93),(R (R (R Z1306 u81 81) u91 91) u93 93)⟩,⟨Z2178,Z5792,Z2178,Z2178⟩,⟨(R u113 Z2934 113),Z6937,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z485 u12 12),Z4416,(R Z7737 u92 92),(R Z485 u12 12)⟩,⟨(R u22 Z1530 22),(R (R Z5368 u93 93) u112 112),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u45 Z2330 45),(R Z6122 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3121 45),(R Z7036 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z934 u81 81) u86 86),(R Z5074 u78 78),(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨Z1772,(R (R Z5595 u27 27) u91 91),Z1772,Z1772⟩,⟨(R u113 Z2612 113),(R Z6450 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3305,Z7405,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R Z7556 u64 64),(R u1 Z38 1)⟩,⟨Z1154,(R Z5177 u78 78),Z1154,Z1154⟩,⟨Z1996,(R Z5715 u93 93),Z1996,Z1996⟩,⟨Z2820,Z6813,Z2820,Z2820⟩⟩,⟨⟨Z244,Z3873,(R Z7654 u88 88),Z244⟩,⟨Z1322,(R Z5272 u112 112),Z1322,Z1322⟩,⟨(R u107 Z2226 107),(R Z5831 u112 112),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2979,Z6963,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z606 76),(R (R Z4508 u27 27) u91 91),Z7772,(R u76 Z606 76)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),Z5399,(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6294,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3186,(R Z7144 u64 64),Z3186,Z3186⟩⟩,⟨⟨Z990,(R Z5109 u78 78),Z990,Z990⟩,⟨Z1833,Z5614,Z1833,Z1833⟩,⟨Z2659,(R Z6486 u88 88),Z2659,Z2659⟩,⟨Z3352,(R Z7425 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,Z7586,(R u65 Z71 65)⟩,⟨Z1187,(R (R Z5196 u27 27) u91 91),Z1187,Z1187⟩,⟨Z2050,Z5755,Z2050,Z2050⟩,⟨Z2843,Z6849,Z2843,Z2843⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4148 u78 78) u93 93),(R Z7674 u88 88),(R u72 Z332 72)⟩,⟨Z1353,(R Z5298 u112 112),Z1353,Z1353⟩,⟨(R u43 Z2244 43),(R Z5864 u112 112),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2997,(R Z6979 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u16 Z685 16),(R Z4632 u112 112),Z7791,(R u16 Z685 16)⟩,⟨Z1618,(R (R Z5529 u27 27) u91 91),Z1618,Z1618⟩,⟨(R u113 Z2515 113),Z6332,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3206,Z7225,Z3206,Z3206⟩⟩,⟨⟨Z1006,(R (R (R Z5128 u27 27) u78 78) u91 91),Z1006,Z1006⟩,⟨Z1877,(R (R (R Z5656 u27 27) u91 91) u93 93),Z1877,Z1877⟩,⟨Z2675,Z6574,Z2675,Z2675⟩,⟨Z3452,(R Z7448 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3767,Z7610,(R (R Z162 u8 8) u12 12)⟩,⟨Z1206,Z5237,Z1206,Z1206⟩,⟨(R u72 Z2082 72),Z5773,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2871,(R Z6889 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4224,(R (R Z7696 u64 64) u92 92),(R (R u72 Z402 72) u88 88)⟩,⟨Z1472,Z5336,Z1472,Z1472⟩,⟨(R u109 Z2313 109),Z6042,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3078 u64 64),Z7005,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u16 Z787 16),Z4724,(R Z7836 u64 64),(R u16 Z787 16)⟩,⟨Z1655,(R Z5561 u112 112),Z1655,Z1655⟩,⟨(R u113 Z2551 113),Z6394,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3250,(R Z7255 u92 92),Z3250,Z3250⟩⟩,⟨⟨(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R Z5144 u78 78) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨Z1939,(R (R Z5672 u27 27) u91 91),Z1939,Z1939⟩,⟨(R u113 Z2725 113),(R Z6686 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3505,Z7475,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3596,(R Z7527 u92 92),(R u65 Z21 65)⟩,⟨(R u22 Z1111 22),(R Z5164 u78 78),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1984,(R (R (R Z5700 u27 27) u91 91) u112 112),Z1984,Z1984⟩,⟨(R Z2785 u86 86),Z6787,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z194,Z3847,(R Z7641 u88 88),Z194⟩,⟨Z1310,(R Z5259 u93 93),Z1310,Z1310⟩,⟨Z2201,Z5803,Z2201,Z2201⟩,⟨Z2952,Z6941,Z2952,Z2952⟩⟩,⟨⟨(R u76 Z499 76),(R Z4452 u112 112),(R Z7744 u92 92),(R u76 Z499 76)⟩,⟨(R u22 Z1534 22),(R Z5377 u112 112),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u45 Z2334 45),Z6138,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3143 109),Z7103,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z959,(R Z5080 u78 78),Z959,Z959⟩,⟨Z1779,(R Z5599 u93 93),Z1779,Z1779⟩,⟨(R u113 Z2617 113),(R Z6457 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨(R Z3314 u112 112),Z7412,(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3656,(R (R Z7568 u88 88) u92 92),(R u1 Z42 1)⟩,⟨Z1158,(R Z5181 u78 78),Z1158,Z1158⟩,⟨Z2020,(R (R Z5727 u93 93) u112 112),Z2020,Z2020⟩,⟨Z2828,(R Z6820 u88 88),Z2828,Z2828⟩⟩,⟨⟨(R u72 Z277 72),Z3878,(R Z7658 u88 88),(R u72 Z277 72)⟩,⟨Z1326,Z5276,Z1326,Z1326⟩,⟨(R u107 Z2230 107),Z5839,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2985,Z6967,Z2985,Z2985⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),(R Z4544 u93 93),Z7777,(R (R u76 Z615 76) u92 92)⟩,⟨Z1575,(R (R Z5509 u27 27) u91 91),Z1575,Z1575⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6302 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3193,(R Z7192 u92 92),Z3193,Z3193⟩⟩,⟨⟨Z994,(R Z5113 u78 78),Z994,Z994⟩,⟨Z1852,Z5621,Z1852,Z1852⟩,⟨Z2663,Z6498,Z2663,Z2663⟩,⟨Z3359,(R Z7429 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R Z7595 u92 92),(R u1 Z100 1)⟩,⟨Z1191,(R Z5203 u112 112),Z1191,Z1191⟩,⟨Z2055,Z5759,Z2055,Z2055⟩,⟨Z2850,Z6853,Z2850,Z2850⟩⟩,⟨⟨(R u72 Z336 72),(R Z4164 u78 78),(R Z7679 u88 88),(R u72 Z336 72)⟩,⟨(R Z1357 u92 92),(R Z5304 u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2250 43),Z5970,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3028 107),Z6988,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u16 Z732 16),Z4648,(R Z7796 u64 64),(R u16 Z732 16)⟩,⟨(R Z1622 u93 93),(R (R Z5537 u93 93) u112 112),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨Z2522,Z6342,Z2522,Z2522⟩,⟨Z3210,(R Z7233 u88 88),Z3210,Z3210⟩⟩,⟨⟨Z1018,(R (R (R Z5132 u27 27) u78 78) u91 91),Z1018,Z1018⟩,⟨Z1884,(R (R (R Z5660 u27 27) u91 91) u93 93),Z1884,Z1884⟩,⟨Z2679,Z6590,Z2679,Z2679⟩,⟨Z3458,Z7454,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3794,Z7618,(R (R Z166 u8 8) u12 12)⟩,⟨(R u22 Z1214 22),(R Z5242 u112 112),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u72 Z2091 72),Z5778,(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2878,(R Z6905 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z414 1),Z4244,Z7708,(R u1 Z414 1)⟩,⟨Z1490,Z5349,Z1490,Z1490⟩,⟨(R u109 Z2317 109),(R Z6054 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3089,Z7012,Z3089,Z3089⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5060 u78 78),Z7843,(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R Z5577 u112 112),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u113 Z2555 113),Z6406,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3260,Z7263,Z3260,Z3260⟩⟩,⟨⟨(R (R Z1094 u81 81) u93 93),(R Z5148 u78 78),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1956,(R (R Z5679 u27 27) u91 91),Z1956,Z1956⟩,⟨Z2748,(R Z6700 u64 64),Z2748,Z2748⟩,⟨Z3545,(R Z7485 u64 64),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,Z7532,(R u65 Z27 65)⟩,⟨(R u22 Z1115 22),(R Z5169 u78 78),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1988,(R (R Z5704 u27 27) u91 91),Z1988,Z1988⟩,⟨Z2796,(R Z6794 u88 88),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z225 65),Z3858,(R (R Z7646 u88 88) u92 92),(R u65 Z225 65)⟩,⟨Z1314,(R Z5264 u93 93),Z1314,Z1314⟩,⟨Z2205,(R Z5809 u112 112),Z2205,Z2205⟩,⟨Z2965,(R Z6947 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4476 u27 27) u91 91),(R Z7760 u92 92),(R Z510 u78 78)⟩,⟨Z1538,(R Z5385 u112 112),Z1538,Z1538⟩,⟨(R u45 Z2338 45),Z6176,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3176,(R Z7131 u92 92),Z3176,Z3176⟩⟩,⟨⟨Z972,(R Z5084 u78 78),Z972,Z972⟩,⟨Z1784,(R (R Z5603 u93 93) u112 112),Z1784,Z1784⟩,⟨Z2646,(R Z6466 u88 88),Z2646,Z2646⟩,⟨Z3320,Z7417,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3675,(R Z7572 u88 88),(R u65 Z63 65)⟩,⟨Z1162,(R (R Z5185 u78 78) u112 112),Z1162,Z1162⟩,⟨Z2038,(R (R Z5744 u93 93) u112 112),Z2038,Z2038⟩,⟨Z2834,(R Z6825 u88 88),Z2834,Z2834⟩⟩,⟨⟨Z320,Z3882,(R Z7663 u88 88),Z320⟩,⟨Z1339,Z5282,Z1339,Z1339⟩,⟨(R u107 Z2236 107),(R Z5846 u112 112),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2989,(R Z6971 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u45 Z622 45),Z4568,Z7782,(R u45 Z622 45)⟩,⟨Z1582,(R (R (R Z5521 u27 27) u91 91) u93 93),Z1582,Z1582⟩,⟨(R u49 Z2505 49),(R Z6312 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3198,(R Z7201 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z998,(R Z5117 u78 78),Z998,Z998⟩,⟨Z1859,Z5640,Z1859,Z1859⟩,⟨Z2667,(R Z6536 u92 92),Z2667,Z2667⟩,⟨Z3382,(R (R Z7433 u64 64) u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,Z7599,(R u65 Z118 65)⟩,⟨(R Z1195 u88 88),Z5222,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2063,Z5764,Z2063,Z2063⟩,⟨Z2859,Z6869,Z2859,Z2859⟩⟩,⟨⟨Z346,(R Z4180 u78 78),(R Z7683 u88 88),Z346⟩,⟨Z1426,Z5308,Z1426,Z1426⟩,⟨(R u107 Z2276 107),(R Z5990 u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3042 107),(R Z6993 u92 92),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z767,Z4688,Z7815,Z767⟩,⟨Z1630,Z5543,Z1630,Z1630⟩,⟨(R u49 Z2526 49),(R Z6356 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3235 u64 64),(R (R Z7237 u64 64) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R (R Z5136 u27 27) u78 78) u91 91),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1888,(R (R Z5664 u27 27) u91 91),Z1888,Z1888⟩,⟨(R u49 Z2694 49),Z6610,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3489,Z7459,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3810,Z7624,(R u72 Z174 72)⟩,⟨Z1254,(R (R (R Z5247 u27 27) u91 91) u93 93),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5782 u112 112),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2889 u88 88),Z6912,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u65 Z446 65),Z4276,Z7727,(R u65 Z446 65)⟩,⟨Z1522,(R (R (R Z5358 u27 27) u91 91) u112 112),Z1522,Z1522⟩,⟨(R u109 Z2322 109),Z6066,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3100 u92 92),Z7023,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u22 Z894 22),(R Z5064 u78 78),(R Z7848 u64 64),(R u22 Z894 22)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5582,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2575,Z6418,Z2575,Z2575⟩,⟨Z3291,(R Z7286 u64 64),Z3291,Z3291⟩⟩,⟨⟨(R u22 Z1099 22),(R (R Z5152 u78 78) u112 112),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1965,(R (R Z5685 u27 27) u91 91),Z1965,Z1965⟩,⟨Z2755,(R Z6719 u88 88),Z2755,Z2755⟩,⟨Z3555,Z7492,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3633,Z7536,(R (R u65 Z34 65) u81 81)⟩,⟨Z1150,(R (R Z5173 u78 78) u112 112),Z1150,Z1150⟩,⟨Z1992,(R Z5708 u93 93),Z1992,Z1992⟩,⟨Z2810,(R Z6806 u88 88),Z2810,Z2810⟩⟩,⟨⟨(R u65 Z232 65),Z3862,(R (R Z7650 u88 88) u92 92),(R u65 Z232 65)⟩,⟨Z1318,Z5268,Z1318,Z1318⟩,⟨(R u43 Z2213 43),(R Z5818 u112 112),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2973,(R Z6959 u88 88),Z2973,Z2973⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z4492 u27 27) u91 91),(R (R Z7768 u64 64) u92 92),(R u107 (R u76 Z547 76) 107)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),Z5391,(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2363 109),(R Z6194 u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3182 u64 64),Z7140,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z985 u81 81),(R Z5105 u78 78),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u107 Z1819 107),(R Z5607 u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2651,(R Z6479 u88 88),Z2651,Z2651⟩,⟨Z3326,Z7421,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3684,(R Z7576 u88 88),(R u65 Z67 65)⟩,⟨Z1167,(R Z5189 u78 78),Z1167,Z1167⟩,⟨Z2046,(R Z5750 u93 93),Z2046,Z2046⟩,⟨Z2838,(R Z6842 u92 92),Z2838,Z2838⟩⟩,⟨⟨(R u72 Z328 72),(R Z4128 u78 78),(R Z7668 u88 88),(R u72 Z328 72)⟩,⟨Z1343,Z5291,Z1343,Z1343⟩,⟨(R u107 Z2240 107),Z5857,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2993,(R Z6975 u88 88),Z2993,Z2993⟩⟩,⟨⟨(R u109 Z659 109),(R Z4604 u112 112),(R Z7786 u64 64),(R u109 Z659 109)⟩,⟨Z1592,(R (R Z5525 u27 27) u91 91),Z1592,Z1592⟩,⟨(R u113 Z2509 113),Z6320,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3202,(R Z7217 u92 92),Z3202,Z3202⟩⟩,⟨⟨Z1002,(R Z5124 u78 78),Z1002,Z1002⟩,⟨Z1870,Z5647,Z1870,Z1870⟩,⟨Z2671,(R Z6554 u92 92),Z2671,Z2671⟩,⟨Z3415,Z7442,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3761,Z7603,(R u65 Z128 65)⟩,⟨(R Z1199 u88 88),(R Z5230 u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2076,(R Z5769 u112 112),Z2076,Z2076⟩,⟨(R Z2866 u64 64),(R Z6873 u64 64),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u72 Z386 72),(R (R Z4208 u27 27) u91 91),(R (R Z7687 u64 64) u88 88),(R u72 Z386 72)⟩,⟨(R Z1435 u27 27),Z5312,(R Z1435 u27 27),(R Z1435 u27 27)⟩,⟨(R u45 Z2300 45),Z6008,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3073 u64 64),Z7001,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4704 u112 112),(R Z7831 u64 64),(R Z775 u80 80)⟩,⟨(R u16 Z1637 16),Z5547,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2530 49),Z6366,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3241,Z7246,Z3241,Z3241⟩⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z5140 u78 78) u93 93),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 Z1918 109),(R (R Z5668 u27 27) u91 91),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2714 113),(R Z6626 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3498,Z7469,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3826,(R Z7629 u64 64),(R u72 Z179 72)⟩,⟨(R (R (R Z1301 u81 81) u91 91) u93 93),(R (R Z5251 u27 27) u91 91),(R (R (R Z1301 u81 81) u91 91) u93 93),(R (R (R Z1301 u81 81) u91 91) u93 93)⟩,⟨Z2155,Z5787,Z2155,Z2155⟩,⟨(R u49 Z2902 49),Z6933,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z478,Z4384,(R Z7733 u92 92),Z478⟩,⟨Z1526,(R (R Z5362 u27 27) u91 91),Z1526,Z1526⟩,⟨(R u109 Z2326 109),Z6094,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3104 u92 92),Z7031,(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R (R Z930 u81 81) u86 86),(R (R Z5068 u78 78) u112 112),(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨Z1755,(R (R Z5591 u27 27) u91 91),Z1755,Z1755⟩,⟨(R u113 Z2602 113),Z6434,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3297,(R Z7292 u64 64),Z3297,Z3297⟩⟩,⟨⟨(R u22 Z1103 22),(R Z5156 u78 78),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1972,(R (R Z5691 u27 27) u91 91),Z1972,Z1972⟩,⟨Z2771,Z6739,Z2771,Z2771⟩,⟨Z3582,(R Z7506 u88 88),Z3582,Z3582⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34570 ok34570)
