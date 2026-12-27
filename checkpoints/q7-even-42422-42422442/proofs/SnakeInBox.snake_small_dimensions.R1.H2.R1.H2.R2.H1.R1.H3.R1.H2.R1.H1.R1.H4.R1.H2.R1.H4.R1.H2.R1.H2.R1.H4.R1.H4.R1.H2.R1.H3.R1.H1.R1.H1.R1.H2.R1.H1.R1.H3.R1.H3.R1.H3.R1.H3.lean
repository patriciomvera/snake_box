import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s31382 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408153) (lf 57349) (lf 57349)) (node (lf 86441664369572064459407374) (lf 1135009369000796218) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8412634141899923931268) (lf 1144001175226744862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1843421) (lf 14161330214) (lf 1843421) (lf 1843421))) (node (node (lf 40134926082057) (lf 3391821) (lf 40134926082057) (lf 40134926082057)) (node (lf 7046766629) (lf 138548129792016) (lf 7046766629) (lf 7046766629)) (node (lf 100344237589254090412032012) (lf 1135006070465789992) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108541542600) (lf 6567707499954620760076) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 43432789794823) (lf 107212047613968) (lf 43432789794823) (lf 43432789794823)) (node (lf 133603213615283) (lf 7822194189957278826520) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709085573321) (lf 102266795671606) (lf 123709085573321) (lf 123709085573321)) (node (lf 1657385143260282928) (lf 129753378816036) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 83418980840614172431630340) (lf 105564055535656) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015911276715) (lf 327708) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288921) (lf 7084387493895012302902) (lf 6510288921) (lf 6510288921)) (node (lf 9372081034555501134010) (lf 8781713156148537688168) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 1335435) (lf 3309861) (lf 1335435) (lf 1335435)) (node (lf 123155906756752) (lf 1144026468625399884) (lf 123155906756752) (lf 123155906756752)) (node (lf 57729259987013) (lf 138549069316126) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925351) (lf 14966833214) (lf 1925351) (lf 1925351))) (node (node (lf 900803497552822404) (lf 3391835) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1417261) (lf 8264979093723850162192) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 918839882200645672) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16846282987) (lf 127552744914956) (lf 16846282987) (lf 16846282987))) (node (node (lf 9346855575561) (lf 107212584484888) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852171301) (lf 6862999526919656341528) (lf 7852171301) (lf 7852171301)) (node (lf 1728707) (lf 139650460008506) (lf 1728707) (lf 1728707)) (node (lf 8389566517) (lf 127554758180906) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677910023) (lf 12080930868) (lf 1677910023) (lf 1677910023)) (node (lf 35738356211743) (lf 1008900880973791260) (lf 35738356211743) (lf 35738356211743)) (node (lf 1007643) (lf 9298059835337991585850) (lf 1007643) (lf 1007643)) (lf 14093884496544902398014))) (node (node (node (lf 10000343173) (lf 3227955) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414891845003001860) (lf 711647907975233552) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107132035269) (lf 7379535385880762466334) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564517) (lf 1062965523690389572) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476885643) (lf 3375473) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577765) (lf 918817891967795224) (lf 130304007577765) (lf 130304007577765)) (node (lf 131405532717255) (lf 139649520484396) (lf 131405532717255) (lf 131405532717255)) (node (lf 130307900154029) (lf 9002947934765865107470) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 97316511015053) (lf 954870333587488792) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015642841255) (lf 7379535382582227583000) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002017000365523092) (lf 116562057658446) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041811574325428) (lf 8781587024572645507120) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1677910025) (lf 14227767363) (lf 1677910025) (lf 1677910025)) (node (lf 105015911309471) (lf 1008905279020367900) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810525) (lf 7600977402648716738632) (lf 1810525) (lf 1810525)) (lf 139654889996480))) (node (node (node (lf 9597689991) (lf 3522881) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981061849222) (lf 819734300642836496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5302214667) (lf 12080021544) (lf 5302214667) (lf 5302214667)) (node (lf 16040927463) (lf 8560036922513145774088) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787531) (lf 3391869) (lf 112709673787531) (lf 112709673787531)) (node (lf 11215908654132547092496) (lf 810731499300388888) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 6510223439) (lf 7822338316140471222316) (lf 6510223439) (lf 6510223439)) (node (lf 1144045712696983758) (lf 9002893894868871446548) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 82814444134824463330082835) (lf 116559171977244) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362510377) (lf 8265096191712208519192) (lf 4362510377) (lf 4362510377)) (node (lf 1728711) (lf 7379535397975390371892) (lf 1728711) (lf 1728711)) (node (lf 2056315) (lf 129756331606096) (lf 2056315) (lf 2056315))) (node (node (lf 10671579275) (lf 954870335466537012) (lf 10671579275) (lf 10671579275)) (node (lf 1614019) (lf 954875276826345500) (lf 1614019) (lf 1614019)) (node (lf 16980353229) (lf 1044957718224109576) (lf 16980353229) (lf 16980353229)) (lf 3195149)))) (node (node (node (node (lf 286731) (lf 3440925) (lf 286731) (lf 286731)) (node (lf 8191210140077751713934) (lf 927847087293972544) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5302198343) (lf 8264916051025648255006) (lf 5302198343) (lf 5302198343)) (node (lf 843877) (lf 14966669354) (lf 843877) (lf 843877))) (node (node (lf 79791760605869320014209030) (lf 3440975) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128457) (lf 7084360451406527102992) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323595) (lf 900819985864507432) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638249672) (lf 90169349013516) (lf 15638249672) (lf 15638249672))) (node (node (lf 113809185431691) (lf 878300893047848976) (lf 113809185431691) (lf 113809185431691)) (node (lf 6863008549520194945170) (lf 98966247473176) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912724066449) (lf 113261912113206) (lf 114912724066449) (lf 114912724066449)) (node (lf 111830139851395719213236274) (lf 8560081975002093977638) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 99516071190661) (lf 123151745089571) (lf 99516071190661) (lf 99516071190661)) (node (lf 102816351084699) (lf 105557411561500) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272277) (lf 7379562420672666271798) (lf 15101272277) (lf 15101272277)) (lf 1711436586065756252))) (node (node (node (lf 7158066364012550996100) (lf 3227943) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 303139) (lf 1144030866671910996) (lf 303139) (lf 303139)) (node (lf 57729259970569) (lf 7084360459103108497438) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 15570108499) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3408225) (lf 1006739467) (lf 1006739467)) (node (lf 24741897609229) (lf 7600923328666862616592) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 1144019866924613672) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15772246187) (lf 8707800028486463782924) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361898505) (lf 774708756306296856) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702322573477) (lf 7600869289869380583448) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610181) (lf 116561118134336) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664576213) (lf 97868346441776) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10268893331) (lf 12214362166) (lf 10268893331) (lf 10268893331)) (node (lf 69823216705591) (lf 12482723868) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056413) (lf 9298167921729048674362) (lf 2056413) (lf 2056413)) (lf 17114816759))) (node (node (node (lf 11074117765) (lf 3359035) (lf 11074117765) (lf 11074117765)) (node (lf 1026919682631049378) (lf 819734300642738192) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128107668971721) (lf 9371783745845017919518) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241477) (lf 5239505895649074839560) (lf 15638241477) (lf 15638241477))) (node (node (lf 15944059559947) (lf 3539313) (lf 15944059559947) (lf 15944059559947)) (node (lf 1062946280693907596) (lf 711652306692849688) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8191291231262545068174) (lf 9297969755648862617644) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127393965) (lf 6567806583544469602324) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14026940559) (lf 107212987154460) (lf 14026940559) (lf 14026940559)) (node (lf 1107989974220161174) (lf 7379562404179991855128) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 729111) (lf 138552693194836) (lf 729111) (lf 729111)) (node (lf 974951) (lf 8781713125362212110384) (lf 974951) (lf 974951))) (node (node (lf 10268893321) (lf 15033172035) (lf 10268893321) (lf 10268893321)) (node (lf 864796144299327646) (lf 1135007169977434140) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6510321693) (lf 8265096218100487585864) (lf 6510321693) (lf 6510321693)) (lf 3195139))) (node (node (node (lf 11208351879) (lf 3227973) (lf 11208351879) (lf 11208351879)) (node (lf 22542605918217) (lf 6715389541134645952528) (lf 22542605918217) (lf 22542605918217)) (node (lf 13758980235) (lf 13422362664) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 9002803816279254106120) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552868493) (lf 3506557) (lf 112711552868493) (lf 112711552868493)) (node (lf 105564995944592) (lf 900803493189976088) (lf 105564995944592) (lf 105564995944592)) (node (lf 5436448841) (lf 9298167914032467279916) (lf 5436448841) (lf 5436448841)) (node (lf 139654017630414) (lf 91270471270436) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 12013756563) (lf 139651063988252) (lf 12013756563) (lf 12013756563)) (node (lf 434217) (lf 86864103194652) (lf 434217) (lf 434217)) (node (lf 1826967) (lf 7379562419573154644020) (lf 1826967) (lf 1826967)) (node (lf 8389615675) (lf 130857453863016) (lf 8389615675) (lf 8389615675))) (node (node (lf 837756402512576650) (lf 864791194952532022) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 46734412161093) (lf 1008922871206674460) (lf 46734412161093) (lf 46734412161093)) (node (lf 1040479) (lf 1062926485121818636) (lf 1040479) (lf 1040479)) (lf 3211535)))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 1204357) (lf 1204357)) (node (lf 12953313425) (lf 1144021520621748288) (lf 12953313425) (lf 12953313425)) (node (lf 13893181639) (lf 100066161770526) (lf 13893181639) (lf 13893181639)) (node (lf 942187) (lf 950373882396278832) (lf 942187) (lf 942187))) (node (node (lf 110511187370119) (lf 3391829) (lf 110511187370119) (lf 110511187370119)) (node (lf 10994736873683535806474) (lf 9297969740255699828752) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912724033677) (lf 1135007169977434152) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742763) (lf 7674638245168773726220) (lf 7315742763) (lf 7315742763))) (node (node (lf 113810124955787) (lf 864780748316999696) (lf 113810124955787) (lf 113810124955787)) (node (lf 1482805) (lf 109961363914776) (lf 1482805) (lf 1482805)) (node (lf 1008921229322190992) (lf 139650191573046) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577880243) (lf 8560226090190170095654) (lf 16577880243) (lf 16577880243))) (node (node (lf 810731505810817156) (lf 878301994438541356) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1126004372998078618) (lf 138546786926620) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101272217) (lf 9298113876334496874550) (lf 15101272217) (lf 15101272217)) (lf 16980599021))) (node (node (node (lf 2483101701) (lf 3162411) (lf 2483101701) (lf 2483101701)) (node (lf 1351843) (lf 684626310076760080) (lf 1351843) (lf 1351843)) (node (lf 99135754527523827993837576) (lf 7822230222052832739358) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1990819) (lf 15839518828) (lf 1990819) (lf 1990819))) (node (node (lf 5033287691) (lf 3514795) (lf 5033287691) (lf 5033287691)) (node (lf 59926672416805) (lf 711652306021744664) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465414) (lf 1135030259721961512) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389501029) (lf 7674611224670521081870) (lf 8389501029) (lf 8389501029))) (node (node (lf 44533509398541) (lf 13087473688) (lf 44533509398541) (lf 44533509398541)) (node (lf 134152566751396) (lf 9371756720948718764056) (lf 134152566751396) (lf 134152566751396)) (node (lf 102762974726248130400632852) (lf 123158724870216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664461493) (lf 114361021104176) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671546515) (lf 12482797626) (lf 10671546515) (lf 10671546515)) (node (lf 11732696719620923932726) (lf 13825064988) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 1826971) (lf 8265042170506912530496) (lf 1826971) (lf 1826971)) (lf 17114718399))) (node (node (node (lf 13221798021) (lf 3162431) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 1143993478645252112) (lf 1368103) (lf 1368103)) (node (lf 8560226109437932765320) (lf 9298023791147809767454) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906676901) (lf 78074452492296) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143965709) (lf 3375481) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288703017) (lf 6715326495137909162008) (lf 3288703017) (lf 3288703017)) (node (lf 1712209) (lf 9297978762848117375020) (lf 1712209) (lf 1712209)) (node (lf 1135037413930401964) (lf 96766955749396) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11879456909) (lf 1597468) (lf 11879456909) (lf 11879456909)) (node (lf 4362526773) (lf 8265006119719660945432) (lf 4362526773) (lf 4362526773)) (node (lf 581655) (lf 139654889193596) (lf 581655) (lf 581655)) (node (lf 16577880247) (lf 134152364916786) (lf 16577880247) (lf 16577880247))) (node (node (lf 972861642219094152) (lf 17046683683) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953575601) (lf 918839882200645660) (lf 12953575601) (lf 12953575601)) (node (lf 8389369933) (lf 9298167931624653324364) (lf 8389369933) (lf 8389369933)) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 3211591) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128487) (lf 98965710602256) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634004080183119200394) (lf 15033172008) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870068535266164902) (lf 127552476479496) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828891648401546) (lf 3408255) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 32439284441139) (lf 1134990677302902808) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448785) (lf 105565196386356) (lf 5436448785) (lf 5436448785)) (node (lf 7449944145) (lf 7674611236765148987428) (lf 7449944145) (lf 7449944145))) (node (node (lf 46731190509587) (lf 918841536971112478) (lf 46731190509587) (lf 46731190509587)) (node (lf 335897) (lf 819741997224149020) (lf 335897) (lf 335897)) (node (lf 9076798002143725928598) (lf 8265006135112823734324) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980599027) (lf 134156391448686) (lf 16980599027) (lf 16980599027))) (node (node (lf 1279072873654468620) (lf 954870335600754742) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 117111747322053) (lf 810734797835272222) (lf 117111747322053) (lf 117111747322053)) (node (lf 2089183) (lf 950356288330924052) (lf 2089183) (lf 2089183)) (lf 3440913)))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 1204359) (lf 1204359)) (node (lf 15100747921) (lf 1135017070347386952) (lf 15100747921) (lf 15100747921)) (node (lf 13893165191) (lf 112160789856286) (lf 13893165191) (lf 13893165191)) (node (lf 1925349) (lf 1071972721602969648) (lf 1925349) (lf 1925349))) (node (node (lf 110511187435657) (lf 3539285) (lf 110511187435657) (lf 110511187435657)) (node (lf 1053944578930204834) (lf 8264961079325340647440) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 130306960629957) (lf 1008908577555300392) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040960235) (lf 9002812825677532119052) (lf 16040960235) (lf 16040960235))) (node (node (lf 927820697673220230) (lf 1008913528579162128) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 29140480991253) (lf 123155503644696) (lf 29140480991253) (lf 29140480991253)) (node (lf 680003) (lf 113262180548666) (lf 680003) (lf 680003)) (node (lf 8389566579) (lf 9002812842170206535722) (lf 8389566579) (lf 8389566579))) (node (node (lf 954862087250813060) (lf 1135001672419401772) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1564735) (lf 837764092583575580) (lf 1564735) (lf 1564735)) (node (lf 1007709) (lf 7527136375461634375738) (lf 1007709) (lf 1007709)) (lf 16980484317))) (node (node (node (lf 4630618117) (lf 3178801) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 6715299469142098378768) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 7379517371482252951582) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258181) (lf 16375513183) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624254603) (lf 3309923) (lf 13624254603) (lf 13624254603)) (node (lf 95119232770189) (lf 810731499300290584) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644899552838074382) (lf 105564659515436) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68726792233005) (lf 129751902421006) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10035389090457605750792) (lf 864780748853870616) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1499191) (lf 8264961083723387158552) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406084) (lf 116561923440716) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513980596) (lf 134152230699056) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12282159239) (lf 13422362659) (lf 12282159239) (lf 12282159239)) (node (lf 140200686117051) (lf 17046683676) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056395) (lf 8265069192104676802624) (lf 2056395) (lf 2056395)) (lf 17114603713))) (node (node (node (lf 2617319431) (lf 3375425) (lf 2617319431) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 6862900443329807499280) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 8265096195010743402526) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 90169080578056) (lf 1892455) (lf 1892455))) (node (node (lf 80999653353768227677749252) (lf 3506553) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416572945) (lf 8264852997332330070040) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523155985) (lf 7527172396562072010796) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523735143) (lf 104463537258516) (lf 8523735143) (lf 8523735143))) (node (node (lf 114910844559497) (lf 105564055535644) (lf 114910844559497) (lf 114910844559497)) (node (lf 532535) (lf 7822338305145354944536) (lf 532535) (lf 532535)) (node (lf 1827033) (lf 7527091336166825705524) (lf 1827033) (lf 1827033)) (node (lf 1144050111280365750) (lf 114362363281476) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1946378251) (lf 864790095440904244) (lf 1946378251) (lf 1946378251)) (node (lf 1597507) (lf 918844280247222300) (lf 1597507) (lf 1597507)) (node (lf 15101305037) (lf 1004392885984198664) (lf 15101305037) (lf 15101305037)) (lf 3227913))) (node (node (node (lf 40133852209157) (lf 3424585) (lf 40133852209157) (lf 40133852209157)) (node (lf 3288670245) (lf 109960827043856) (lf 3288670245) (lf 3288670245)) (node (lf 44535388872717) (lf 837768490630152232) (lf 44535388872717) (lf 44535388872717)) (node (lf 860233) (lf 8560226073697495678984) (lf 860233) (lf 860233))) (node (node (lf 17043571204107) (lf 3539327) (lf 17043571204107) (lf 17043571204107)) (node (lf 102816619602099) (lf 6715389545532692463640) (lf 102816619602099) (lf 102816619602099)) (node (lf 6510223377) (lf 116560312827956) (lf 6510223377) (lf 6510223377)) (node (lf 7315726385) (lf 104464611000356) (lf 7315726385) (lf 7315726385))) (node (node (lf 46732801155093) (lf 327715) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957909018) (lf 927828389891653660) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 729173) (lf 8265060178308352278580) (lf 729173) (lf 729173)) (node (lf 17114816747) (lf 8781695128555888640080) (lf 17114816747) (lf 17114816747))) (node (node (lf 10551960965571011592206) (lf 864793393975787578) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125908377247941) (lf 900806791724859422) (lf 125908377247941) (lf 125908377247941)) (node (lf 12986944728738600517712) (lf 14161313828) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424531))))) (node (node (node (node (node (lf 286725) (lf 3424537) (lf 286725) (lf 286725)) (node (lf 10671579279) (lf 900827140743299136) (lf 10671579279) (lf 10671579279)) (node (lf 8412670170696942895236) (lf 6641602572536254922782) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101272273) (lf 14966636582) (lf 15101272273) (lf 15101272273))) (node (node (lf 79790579942186610048679940) (lf 3457357) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 139647641436176) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827885064449117683724) (lf 1144013269854748712) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638249700) (lf 81373255860236) (lf 15638249700) (lf 15638249700))) (node (node (lf 9961376916589078724614) (lf 107212047712272) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 102816619585683) (lf 8264916047727113371672) (lf 102816619585683) (lf 102816619585683)) (node (lf 114912858284177) (lf 105565330604086) (lf 114912858284177) (lf 114912858284177)) (node (lf 1657385142991847472) (lf 134151425392676) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 99516071190675) (lf 107215269134376) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015911276699) (lf 98959536488476) (lf 105015911276699) (lf 105015911276699)) (node (lf 729161) (lf 7379535399074901999670) (lf 729161) (lf 729161)) (lf 2072701))) (node (node (node (lf 1597579) (lf 3326245) (lf 1597579) (lf 1597579)) (node (lf 123158188507288) (lf 1008919579315667022) (lf 123158188507288) (lf 123158188507288)) (node (lf 40136939708425) (lf 139648580960286) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990887) (lf 14161576004) (lf 1990887) (lf 1990887))) (node (node (lf 900803498022609030) (lf 3490139) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 26941055131685) (lf 9371783738148436525072) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 954868679756480552) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943819) (lf 129751768203276) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175854093) (lf 734173610880778264) (lf 26939175854093) (lf 26939175854093)) (node (lf 7852171285) (lf 7084360455804573614104) (lf 7852171285) (lf 7852171285)) (node (lf 1990867) (lf 109964048269376) (lf 1990867) (lf 1990867)) (node (lf 7852564565) (lf 129753781469226) (lf 7852564565) (lf 7852564565))) (node (node (lf 2080563219) (lf 12080144436) (lf 2080563219) (lf 2080563219)) (node (lf 69823350956087) (lf 1144008871808172060) (lf 69823350956087) (lf 69823350956087)) (node (lf 104576584825608356753915930) (lf 9371873833230728282170) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 14093884496544365527102))) (node (node (node (lf 11074084997) (lf 3309875) (lf 11074084997) (lf 11074084997)) (node (lf 99517413499013) (lf 79167521783824) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455598217) (lf 7527109338470707314718) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 1062965524495695952) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 3441009) (lf 13624500363) (lf 13624500363)) (node (lf 130303739076749) (lf 927825091356753944) (lf 130303739076749) (lf 130303739076749)) (node (lf 113813078204559) (lf 6715425585324827770924) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104127590605) (lf 9003056021156922195982) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9731956873) (lf 1008913529116033048) (lf 9731956873) (lf 9731956873)) (node (lf 135801968418983) (lf 7527109335172172431384) (lf 135801968418983) (lf 135801968418983)) (node (lf 729171) (lf 123159127523406) (lf 729171) (lf 729171)) (node (lf 2023543) (lf 8707908134668730171440) (lf 2023543) (lf 2023543))) (node (node (lf 1677893641) (lf 14228676692) (lf 1677893641) (lf 1677893641)) (node (lf 140200551866551) (lf 1135006070465789980) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510321749) (lf 8265060189303468556360) (lf 6510321749) (lf 6510321749)) (lf 17047486656))) (node (node (node (lf 11208302727) (lf 3547567) (lf 11208302727) (lf 11208302727)) (node (lf 1035927981061849222) (lf 837748699420753936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 12214255656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577798375) (lf 93467615510536) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835723) (lf 3416479) (lf 112711552835723) (lf 112711552835723)) (node (lf 106114751766673) (lf 819738698689347608) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750412305) (lf 8265060173910305767468) (lf 53331750412305) (lf 53331750412305)) (node (lf 139654017663206) (lf 8560226080294565445652) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10134659219) (lf 116561319460892) (lf 10134659219) (lf 10134659219)) (node (lf 4362510361) (lf 9298113859841822457880) (lf 4362510361) (lf 4362510361)) (node (lf 2023635) (lf 7527109350565335220276) (lf 2023635) (lf 2023635)) (node (lf 8523849851) (lf 130855843250256) (lf 8523849851) (lf 8523849851))) (node (node (lf 12550660251) (lf 1008913530995081268) (lf 12550660251) (lf 12550660251)) (node (lf 1630403) (lf 1008918473160097820) (lf 1630403) (lf 1630403)) (node (lf 1135030266232471756) (lf 1062965519663857672) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3244301)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473693) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10671562897) (lf 954870336271843392) (lf 10671562897) (lf 10671562897)) (node (lf 6912811079) (lf 9297933719155262193694) (lf 6912811079) (lf 6912811079)) (node (lf 942181) (lf 14161412144) (lf 942181) (lf 942181))) (node (node (lf 79791760605869320014209028) (lf 3457359) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 7046766601) (lf 7379508356586416799760) (lf 7046766601) (lf 7046766601)) (node (lf 130305886871749) (lf 918834384642424872) (lf 130305886871749) (lf 130305886871749)) (node (lf 15638233288) (lf 6494001588452941152268) (lf 15638233288) (lf 15638233288))) (node (node (lf 87420906365063) (lf 819734300642795536) (lf 87420906365063) (lf 87420906365063)) (node (lf 8929043885775664726162) (lf 100065759117336) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 123709085556881) (lf 116560447045686) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577896691) (lf 9002803832771928522790) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108257235077) (lf 123151745310760) (lf 117108257235077) (lf 117108257235077)) (node (lf 138001260109995) (lf 109955994943516) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368585) (lf 7527136373262611120182) (lf 14564368585) (lf 14564368585)) (lf 1711436586065690716))) (node (node (node (lf 1089541) (lf 3260711) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 1135030264486920288) (lf 319523) (lf 319523)) (node (lf 57729796874249) (lf 7379508364282998194206) (lf 57729796874249) (lf 57729796874249)) (node (lf 1925315) (lf 15570985064) (lf 1925315) (lf 1925315))) (node (node (lf 2885787659) (lf 3440993) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964965) (lf 8265006115321614434320) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 1008916274136809512) (lf 1695823) (lf 1695823)) (node (lf 9224444023324234301610) (lf 8781587004781436207116) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44533509398543) (lf 774702703288090648) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702322573461) (lf 7822230218754297856024) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 123158187999296) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 9002812845468741419056) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671562903) (lf 13087719478) (lf 10671562903) (lf 10671562903)) (node (lf 69823216705567) (lf 12885426204) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810587) (lf 9371954898024021098554) (lf 1810587) (lf 1810587)) (lf 17114816751))) (node (node (node (lf 13221601413) (lf 3391803) (lf 13221601413) (lf 13221601413)) (node (lf 1026915284114751620) (lf 837748699420655632) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035209) (lf 7379562407478526738462) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241445) (lf 6493884492663606050824) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217674763) (lf 3359091) (lf 42334217674763) (lf 42334217674763)) (node (lf 1062944631225090188) (lf 6346391613663047041048) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8781650092566125297806) (lf 9371756731943835041836) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135037413930598604) (lf 93468420816916) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9731940489) (lf 10939072540) (lf 9731940489) (lf 9731940489)) (node (lf 1107986125593821334) (lf 7527136356769936703512) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 680007) (lf 139652204838996) (lf 680007) (lf 680007)) (node (lf 974903) (lf 104465550524466) (lf 974903) (lf 974903))) (node (node (lf 10268876937) (lf 15033983072) (lf 10268876937) (lf 10268876937)) (node (lf 1581121) (lf 1144014369366392860) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 9372081006510169096264) (lf 6241820749) (lf 6241820749)) (lf 3227907))) (node (node (node (lf 13355835527) (lf 3260741) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241189) (lf 6862963493724590800912) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772278987) (lf 13690830888) (lf 15772278987) (lf 15772278987)) (node (lf 16040911015) (lf 104462731952136) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835717) (lf 3539325) (lf 112711552835717) (lf 112711552835717)) (node (lf 12886352016) (lf 918817891967893528) (lf 12886352016) (lf 12886352016)) (node (lf 44535388905489) (lf 9372080991117006307372) (lf 44535388905489) (lf 44535388905489)) (node (lf 7449976937) (lf 7674593222366639472676) (lf 7449976937) (lf 7449976937))) (node (node (lf 7748434236364146507923) (lf 774706000279396382) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 434201) (lf 774706000279355420) (lf 434201) (lf 434201)) (node (lf 2023623) (lf 7527136372163099492404) (lf 2023623) (lf 2023623)) (node (lf 8523833403) (lf 134155988795496) (lf 8523833403) (lf 8523833403))) (node (node (lf 1279038238836817932) (lf 878307492667850806) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681079912863791333380) (lf 1135023662652096540) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 778271) (lf 1062965519932293132) (lf 778271) (lf 778271)) (lf 3244303)))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 1335429) (lf 1335429)) (node (lf 15100797073) (lf 918844288233209928) (lf 15100797073) (lf 15100797073)) (node (lf 15503794375) (lf 102265185058846) (lf 15503794375) (lf 15503794375)) (node (lf 876579) (lf 1044951123838697520) (lf 876579) (lf 876579))) (node (node (lf 84122371432581) (lf 3424597) (lf 84122371432581) (lf 84122371432581)) (node (lf 102815948431499) (lf 9371756716550672252944) (lf 102815948431499) (lf 102815948431499)) (node (lf 130306960662733) (lf 1144014369366392872) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449960523) (lf 8560081960708442816524) (lf 7449960523) (lf 7449960523))) (node (node (lf 113810124955783) (lf 878307490117713936) (lf 113810124955783) (lf 113810124955783)) (node (lf 3557187621) (lf 112160387203096) (lf 3557187621) (lf 3557187621)) (node (lf 1008921229322158224) (lf 105565599039546) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16846315699) (lf 8781587019075087368230) (lf 16846315699) (lf 16846315699))) (node (node (lf 954846693886673028) (lf 837764092583575587) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126004372998013082) (lf 139646432772124) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564270233) (lf 9298167919530025418806) (lf 14564270233) (lf 14564270233)) (lf 139105067245805))) (node (node (node (lf 4630585349) (lf 3195179) (lf 4630585349) (lf 4630585349)) (node (lf 1368227) (lf 6346364587667236257808) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485877768) (lf 8264952079822667284510) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8929278100447367282850) (lf 15973638254) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 3539297) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416781) (lf 83565568294936) (lf 59926672416781) (lf 59926672416781)) (node (lf 100948774286038799349235726) (lf 98967589650476) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8389501005) (lf 96766553096206) (lf 8389501005) (lf 8389501005))) (node (node (lf 44533509398537) (lf 878300893584719896) (lf 44533509398537) (lf 44533509398537)) (node (lf 134152566751380) (lf 6863008534118911098904) (lf 134152566751380) (lf 134152566751380)) (node (lf 121510599237781) (lf 138551887888456) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104664330421) (lf 127555160834096) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12282159251) (lf 13087752250) (lf 12282159251) (lf 12282159251)) (node (lf 11732696719620923899934) (lf 14227767324) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 1728715) (lf 7600977398250670227520) (lf 1728715) (lf 1728715)) (lf 9408965512754617893054))) (node (node (node (lf 7231862348606289805445) (lf 3244351) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10846928731713944436742) (lf 86871082516496) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 8560262138234951729288) (lf 9298059819944828796958) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547845) (lf 8781289765007005958152) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217707533) (lf 3408249) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416605713) (lf 6862900447727854010392) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523156041) (lf 8264979109117012951084) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135037413527748780) (lf 8560081965106489327636) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14026940557) (lf 107214463729692) (lf 14026940557) (lf 14026940557)) (node (lf 3691421721) (lf 7600959361861928157208) (lf 3691421721) (lf 3691421721)) (node (lf 974871) (lf 6863008549512073887796) (lf 974871) (lf 974871)) (node (lf 17114783975) (lf 127556100358206) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269787) (lf 17046683715) (lf 1269787) (lf 1269787)) (node (lf 12953575601) (lf 927847081589604380) (lf 12953575601) (lf 12953575601)) (node (lf 6241755165) (lf 8265096221399022469198) (lf 6241755165) (lf 6241755165)) (lf 3326211))) (node (node (node (lf 1122313) (lf 3227975) (lf 1122313) (lf 1122313)) (node (lf 2751782921) (lf 100065222246416) (lf 2751782921) (lf 2751782921)) (node (lf 1679437) (lf 16912449576) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 129751499767816) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 3441023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 63225878470707) (lf 1143997876691861528) (lf 63225878470707) (lf 63225878470707)) (node (lf 6510223433) (lf 109963242962996) (lf 6510223433) (lf 6510223433)) (node (lf 7449944113) (lf 96768029491236) (lf 7449944113) (lf 7449944113))) (node (node (lf 15944596496389) (lf 954870333990141982) (lf 15944596496389) (lf 15944596496389)) (node (lf 11511056562061215858712) (lf 837756396002066460) (lf 11511056562061215858712) (lf 11511056562061215858712)) (node (lf 1777753) (lf 9298023803242437673012) (lf 1777753) (lf 1777753)) (node (lf 16980599019) (lf 8560226106682844512324) (lf 16980599019) (lf 16980599019))) (node (node (lf 10478164980977407000588) (lf 1008913531129298998) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 112713432342661) (lf 819741997224230942) (lf 112713432342661) (lf 112713432342661)) (node (lf 1826975) (lf 14161182740) (lf 1826975) (lf 1826975)) (lf 3457297)))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 1335431) (lf 1335431)) (node (lf 15101075609) (lf 1144024269602144328) (lf 15101075609) (lf 15101075609)) (node (lf 15503777927) (lf 113260301500446) (lf 15503777927) (lf 15503777927)) (node (lf 1990885) (lf 1098994319367241776) (lf 1990885) (lf 1990885))) (node (node (lf 684626317392527492) (lf 3359063) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1053936882281627786) (lf 9297978747454954586128) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886822541) (lf 1135009369000722472) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846266603) (lf 104463000387596) (lf 16846266603) (lf 16846266603))) (node (node (lf 927828394321764490) (lf 1134996725959720976) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 64324987412517) (lf 138548666662936) (lf 64324987412517) (lf 64324987412517)) (node (lf 942163) (lf 116560715481146) (lf 942163) (lf 942163)) (node (lf 7852679253) (lf 104465013653546) (lf 7852679253) (lf 7852679253))) (node (node (lf 1237015) (lf 1135014320024813612) (lf 1237015) (lf 1237015)) (node (lf 35738356244535) (lf 900814488306286620) (lf 35738356244535) (lf 35738356244535)) (node (lf 761883) (lf 7600923351756606799930) (lf 761883) (lf 761883)) (lf 1139548161054703836))) (node (node (node (lf 4630683653) (lf 3309873) (lf 4630683653) (lf 4630683653)) (node (lf 29140078370853) (lf 6862873421732043227152) (lf 29140078370853) (lf 29140078370853)) (node (lf 110514274869385) (lf 7527091324072197799966) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258149) (lf 1071972722542493758) (lf 7047258149) (lf 7047258149))) (node (node (lf 10403045515) (lf 3244397) (lf 10403045515) (lf 10403045515)) (node (lf 130303739125925) (lf 837753097467166744) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405666967751) (lf 116559775957036) (lf 131405666967751) (lf 131405666967751)) (node (lf 110016824868412175078228012) (lf 134149948997646) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10035389090457605734408) (lf 878307490654584856) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4228309043) (lf 9297978751853001097240) (lf 4228309043) (lf 4228309043)) (node (lf 8117540287063797563540) (lf 123158993305676) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041812513849524) (lf 8560172052492199690288) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 6715326495144419672198) (lf 13423370312) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115691372703) (lf 819754091852234780) (lf 106115691372703) (lf 106115691372703)) (node (lf 1663131) (lf 9371873836529263165504) (lf 1663131) (lf 1663131)) (lf 16980385985))) (node (node (node (lf 4764803079) (lf 3408193) (lf 4764803079) (lf 4764803079)) (node (lf 127005875298439) (lf 7084261372214724771856) (lf 127005875298439) (lf 127005875298439)) (node (lf 5302231115) (lf 9298113863140357341214) (lf 5302231115) (lf 5302231115)) (node (lf 7047274567) (lf 8560027915313891016712) (lf 7047274567) (lf 7047274567))) (node (node (lf 81000834017446539126980612) (lf 3187075) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477609) (lf 9297870665461944008728) (lf 4362477609) (lf 4362477609)) (node (lf 53331750412361) (lf 7600959372857044434988) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523735119) (lf 127553281785876) (lf 8523735119) (lf 8523735119))) (node (node (lf 14027202705) (lf 107215269134364) (lf 14027202705) (lf 14027202705)) (node (lf 3691323417) (lf 9298077831044803428376) (lf 3691323417) (lf 3691323417)) (node (lf 1777863) (lf 8264961099116549947444) (lf 1777863) (lf 1777863)) (node (lf 974965) (lf 127556503011396) (lf 974965) (lf 974965))) (node (node (lf 3959660571) (lf 878307492533633076) (lf 3959660571) (lf 3959660571)) (node (lf 565315) (lf 927851479636181020) (lf 565315) (lf 565315)) (node (lf 16980386013) (lf 1004399483054063624) (lf 16980386013) (lf 16980386013)) (lf 3293449))) (node (node (node (lf 22541666230281) (lf 3244363) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786647049) (lf 112159850332176) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162573) (lf 864790088797028392) (lf 59928820162573) (lf 59928820162573)) (node (lf 860201) (lf 6493893502061884063756) (lf 860201) (lf 860201))) (node (node (lf 17043571204103) (lf 107212584542232) (lf 17043571204103) (lf 17043571204103)) (node (lf 100617462112403) (lf 6862963498122637312024) (lf 100617462112403) (lf 100617462112403)) (node (lf 114912858317001) (lf 123157382692916) (lf 114912858317001) (lf 114912858317001)) (node (lf 7315529777) (lf 107763145932836) (lf 7315529777) (lf 7315529777))) (node (node (lf 46731190509573) (lf 548904) (lf 46731190509573) (lf 46731190509573)) (node (lf 11585104751532957843482) (lf 954849988058529820) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 5973385241) (lf 8265069185507607035956) (lf 5973385241) (lf 5973385241)) (node (lf 17114816699) (lf 9003056057440805912656) (lf 17114816699) (lf 17114816699))) (node (node (lf 10551960982613777399830) (lf 878307492936286266) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747289221) (lf 918821190502776862) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457348696) (lf 14966620196) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3178773))))) (node (node (node (node (node (lf 155655) (lf 3375389) (lf 155655) (lf 155655)) (node (lf 12819095707) (lf 918839888039215168) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 6715389548831227346974) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1843417) (lf 1044951123167608870) (lf 1843417) (lf 1843417))) (node (node (lf 79791760605864921497911300) (lf 3490125) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288670217) (lf 6715425569931664982032) (lf 3288670217) (lf 3288670217)) (node (lf 100344827939109294114947084) (lf 837769590141796392) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108541542600) (lf 9002677717688710758412) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9961593089371192508422) (lf 774698303698001936) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 133603213631667) (lf 9297933715856727310360) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085573265) (lf 109963377180726) (lf 123709085573265) (lf 123709085573265)) (node (lf 1657384043480219696) (lf 8560226089090658467876) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 117108257235091) (lf 112163272884264) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911211163) (lf 100059182333980) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973286937) (lf 7527109351664846848054) (lf 5973286937) (lf 5973286937)) (lf 14020088513050675347548))) (node (node (node (lf 1335443) (lf 3162407) (lf 1335443) (lf 1335443)) (node (lf 123158188507280) (lf 1008922877850550356) (lf 123158188507280) (lf 123158188507280)) (node (lf 57729796874309) (lf 6715425577628246376478) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892547) (lf 14966882372) (lf 1892547) (lf 1892547))) (node (node (lf 900803498022609028) (lf 3318163) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 26941055131661) (lf 7379562399781945344016) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 1008911876090232872) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040943787) (lf 134149814779916) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361898509) (lf 107212584583192) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987297813) (lf 7379508360984463310872) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728659) (lf 112163071557696) (lf 1728659) (lf 1728659)) (node (lf 7852433461) (lf 134151828045866) (lf 7852433461) (lf 7852433461))) (node (node (lf 2080563207) (lf 13087703092) (lf 2080563207) (lf 2080563207)) (node (lf 69823350956063) (lf 12080021532) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810643) (lf 8265096210403906191418) (lf 1810643) (lf 1810643)) (lf 14093884494345342271550))) (node (node (node (lf 13221568645) (lf 3211577) (lf 13221568645) (lf 13221568645)) (node (lf 125906229502117) (lf 9663905808) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107668906181) (lf 8264979101420431556638) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906709733) (lf 1071984262045827155) (lf 15906709733) (lf 15906709733))) (node (node (lf 7453250302387237781643) (lf 3457393) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 792728653582860428) (lf 954846689523630104) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131405532684431) (lf 6862999537914772619308) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127590573) (lf 9003083042754686468110) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114908697059465) (lf 1135014318682636312) (lf 114908697059465) (lf 114908697059465)) (node (lf 855784546461073558) (lf 8264979098121896673304) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 729159) (lf 139651802185806) (lf 729159) (lf 729159)) (node (lf 974963) (lf 8781695110963702595632) (lf 974963) (lf 974963))) (node (node (lf 10330573011789929414664) (lf 15033172003) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 140200551866527) (lf 837769590141796380) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321741) (lf 7822347338732888768584) (lf 6510321741) (lf 6510321741)) (lf 16913268928))) (node (node (node (lf 13355786375) (lf 3178821) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663461) (lf 864770297587630096) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893214411) (lf 12482723880) (lf 13893214411) (lf 13893214411)) (node (lf 15638257863) (lf 96766150443016) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743109) (lf 3441021) (lf 95117487743109) (lf 95117487743109)) (node (lf 12886352044) (lf 837753097467265048) (lf 12886352044) (lf 12886352044)) (node (lf 5436465169) (lf 8265069181109560524844) (lf 5436465169) (lf 5436465169)) (node (lf 131407344877774) (lf 8781587009179482718228) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10403094675) (lf 123158389325852) (lf 10403094675) (lf 10403094675)) (node (lf 532533) (lf 9298167903037351002136) (lf 532533) (lf 532533)) (node (lf 1728663) (lf 7600896326860307644468) (lf 1728663) (lf 1728663)) (node (lf 8389615731) (lf 134154378182736) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550627475) (lf 1135014320561684532) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 1135019264605519900) (lf 1663171) (lf 1663171)) (node (lf 794719) (lf 14161117196) (lf 794719) (lf 794719)) (lf 3293453)))) (node (node (node (node (lf 1106053) (lf 3490077) (lf 1106053) (lf 1106053)) (node (lf 12953313433) (lf 1008913531800387648) (lf 12953313433) (lf 12953313433)) (node (lf 4899528711) (lf 9371720695450234617886) (lf 4899528711) (lf 4899528711)) (node (lf 876647) (lf 14966718512) (lf 876647) (lf 876647))) (node (node (lf 84122371432583) (lf 3539279) (lf 84122371432583) (lf 84122371432583)) (node (lf 89464347790445215167578120) (lf 7600869285471334072336) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 130305886871693) (lf 927841584031383592) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449976939) (lf 93467883945996) (lf 7449976939) (lf 7449976939))) (node (node (lf 113809185431687) (lf 819734301515366416) (lf 113809185431687) (lf 113809185431687)) (node (lf 8929061900174174208146) (lf 102264782405656) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085524113) (lf 123157516910646) (lf 123709085524113) (lf 123709085524113)) (node (lf 16846332147) (lf 129753513033766) (lf 16846332147) (lf 16846332147))) (node (node (lf 117110136316053) (lf 138551552344104) (lf 117110136316053) (lf 117110136316053)) (node (lf 855786745484361882) (lf 112155286634524) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564368537) (lf 7600923349557583544374) (lf 14564368537) (lf 14564368537)) (lf 1711436585663037532))) (node (node (node (lf 872488965) (lf 3309863) (lf 872488965) (lf 872488965)) (node (lf 352291) (lf 1144037463741677664) (lf 352291) (lf 352291)) (node (lf 99135754527527676485877828) (lf 7527082316872943042590) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925283) (lf 15571083368) (lf 1925283) (lf 1925283))) (node (node (lf 5033271307) (lf 3473761) (lf 5033271307) (lf 5033271307)) (node (lf 59926403964941) (lf 9371954874934276915216) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028331806795) (lf 1135017065582231592) (lf 61028331806795) (lf 61028331806795)) (node (lf 1941613) (lf 8707908114877520871436) (lf 1941613) (lf 1941613))) (node (node (lf 26939175837705) (lf 878296495538143256) (lf 26939175837705) (lf 26939175837705)) (node (lf 134702322458773) (lf 8264952076524132401176) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 138551351017536) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 134706483601589) (lf 104465416306736) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10268893319) (lf 12482723875) (lf 10268893319) (lf 10268893319)) (node (lf 69823216672799) (lf 13422362652) (lf 69823216672799) (lf 69823216672799)) (node (lf 1827019) (lf 7527172407557188288576) (lf 1827019) (lf 1827019)) (lf 17114816703))) (node (node (node (lf 11074183301) (lf 3506491) (lf 11074183301) (lf 11074183301)) (node (lf 1026919682161262724) (lf 864770297587531792) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8560262142083443769540) (lf 7527136360068471586846) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16443613413) (lf 76974940848136) (lf 16443613413) (lf 16443613413))) (node (node (lf 15944059559941) (lf 3391859) (lf 15944059559941) (lf 15944059559941)) (node (lf 1062946280693858444) (lf 86871619387416) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781650092566125265038) (lf 7527091331768779194412) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135037413930598572) (lf 9002776801278559600660) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 97316510998665) (lf 13086556188) (lf 97316510998665) (lf 97316510998665)) (node (lf 1107989974220062870) (lf 7600923333064909127704) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 679959) (lf 138553498501216) (lf 679959) (lf 679959)) (node (lf 8523800631) (lf 127555295051826) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877013) (lf 16912769148) (lf 14563877013) (lf 14563877013)) (node (lf 4362592305) (lf 900822184887795740) (lf 4362592305) (lf 4362592305)) (node (lf 8389369941) (lf 8265069198701746569292) (lf 8389369941) (lf 8389369941)) (lf 3252619))) (node (node (node (lf 11208417415) (lf 3293509) (lf 11208417415) (lf 11208417415)) (node (lf 3288670247) (lf 9297933711458680799248) (lf 3288670247) (lf 3288670247)) (node (lf 13893197963) (lf 13825065000) (lf 13893197963) (lf 13893197963)) (node (lf 16577781927) (lf 107761266884616) (lf 16577781927) (lf 16577781927))) (node (node (lf 774698310208405636) (lf 3359103) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105564995944592) (lf 954846689523728408) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510223437) (lf 100067638165556) (lf 6510223437) (lf 6510223437)) (node (lf 7449976913) (lf 8560036937906308562980) (lf 7449976913) (lf 7449976913))) (node (node (lf 1220629) (lf 13087522846) (lf 1220629) (lf 1220629)) (node (lf 532521) (lf 10603446300) (lf 532521) (lf 532521)) (node (lf 1630359) (lf 7600923348458071916596) (lf 1630359) (lf 1630359)) (node (lf 8255266875) (lf 130857722298476) (lf 8255266875) (lf 8255266875))) (node (node (lf 10478164980977407000588) (lf 900827140072210486) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 97926681115941660810297348) (lf 1135030259721961500) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843423) (lf 14161133582) (lf 1843423) (lf 1843423)) (lf 3293455)))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 1597573) (lf 1597573)) (node (lf 15101075615) (lf 954873085252239432) (lf 15101075615) (lf 15101075615)) (node (lf 13490512007) (lf 105563719991326) (lf 13490512007) (lf 13490512007)) (node (lf 106994141370981130044981282) (lf 1044957720908464176) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110510650499205) (lf 3473749) (lf 110510650499205) (lf 110510650499205)) (node (lf 129205167038635) (lf 6863008529720864587792) (lf 129205167038635) (lf 129205167038635)) (node (lf 121510062301325) (lf 864793387331960872) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449960491) (lf 8707655913298387664908) (lf 7449960491) (lf 7449960491))) (node (node (lf 711647915559436422) (lf 900827137522073616) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3557187605) (lf 113259898847256) (lf 3557187605) (lf 3557187605)) (node (lf 1008921229187940496) (lf 109963645616186) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 9224480056519836713138) (lf 96768432144426) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954862087250813074) (lf 1135001672419213347) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1126002723126591642) (lf 11543085084) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1008925627771322520) (lf 9371954895824997842998) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 16980549869))) (node (node (node (lf 1409392645) (lf 3244331) (lf 1409392645) (lf 1409392645)) (node (lf 1400995) (lf 83572547584016) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485861384) (lf 9297969747952281223198) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876069) (lf 16375513171) (lf 1876069) (lf 1876069))) (node (node (lf 10403029131) (lf 3162467) (lf 10403029131) (lf 10403029131)) (node (lf 59926403915789) (lf 774702701744455704) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465358) (lf 100067101294636) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389500973) (lf 7674638246268285353998) (lf 8389500973) (lf 8389500973))) (node (node (lf 10035389073414974177288) (lf 878301993096364056) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1098977826827436180) (lf 7084369463003828371480) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 121510330671253) (lf 139651399532616) (lf 121510330671253) (lf 121510330671253)) (node (lf 134705544077493) (lf 129754184122416) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10671546503) (lf 12886237248) (lf 10671546503) (lf 10671546503)) (node (lf 106115691405495) (lf 15033171996) (lf 106115691405495) (lf 106115691405495)) (node (lf 2056403) (lf 8265060184905422045248) (lf 2056403) (lf 2056403)) (lf 17114833121))) (node (node (node (lf 1105927) (lf 3277119) (lf 1105927) (lf 1105927)) (node (lf 10847144912192706764834) (lf 6641539514444890226704) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8560262142083443769480) (lf 9371846796239801221150) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443547813) (lf 6125057697579801018376) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143932933) (lf 3424633) (lf 42333143932933) (lf 42333143932933)) (node (lf 4362477613) (lf 7084261376612771282968) (lf 4362477613) (lf 4362477613)) (node (lf 53331750412365) (lf 9297996777246626889772) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 9002803822876323872788) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 100066497314844) (lf 11879456905) (lf 11879456905)) (node (lf 450613) (lf 7822320290746845429784) (lf 450613) (lf 450613)) (node (lf 103367511432038938879508502) (lf 7084369478396991160372) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114783927) (lf 129755123646526) (lf 17114783927) (lf 17114783927))) (node (node (lf 2080612379) (lf 17047249022) (lf 2080612379) (lf 2080612379)) (node (lf 1581247) (lf 954868679756480540) (lf 1581247) (lf 1581247)) (node (lf 8389369885) (lf 9298167936022699835476) (lf 8389369885) (lf 8389369885)) (lf 3178761))) (node (node (node (lf 40133852209159) (lf 3342663) (lf 40133852209159) (lf 40133852209159)) (node (lf 7046766631) (lf 102264245534736) (lf 7046766631) (lf 7046766631)) (node (lf 42336231399437) (lf 17046683688) (lf 42336231399437) (lf 42336231399437)) (node (lf 860263) (lf 130851011411976) (lf 860263) (lf 860263))) (node (node (lf 918828891648401540) (lf 3473791) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 92487031319406406334308386) (lf 94568200896536) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750363153) (lf 112162266251316) (lf 53331750363153) (lf 53331750363153)) (node (lf 7449747505) (lf 8560081973902582349860) (lf 7449747505) (lf 7449747505))) (node (node (lf 29139004497941) (lf 1135014319085289502) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 900806791724777500) (lf 1531963) (lf 1531963)) (node (lf 6510288981) (lf 9371810779537410097204) (lf 6510288981) (lf 6510288981)) (node (lf 16980598971) (lf 9002947964452679057476) (lf 16980598971) (lf 16980598971))) (node (node (lf 1279072873654419468) (lf 1135014320695902262) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 125908377215173) (lf 837756396002148382) (lf 125908377215173) (lf 125908377215173)) (node (lf 1843297) (lf 1004393987374891044) (lf 1843297) (lf 1843297)) (lf 3522833)))) (node (node (node (node (lf 1597575) (lf 3178789) (lf 1597575) (lf 1597575)) (node (lf 15101075601) (lf 954875284275494988) (lf 15101075601) (lf 15101075601)) (node (lf 8486430125394151096454) (lf 116558836432926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876163) (lf 14161428530) (lf 1876163) (lf 1876163))) (node (node (lf 7379382255801213173892) (lf 3424599) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8633913990596238000266) (lf 7084387473004291375120) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306960629901) (lf 1144016568389681192) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726091) (lf 107761535320076) (lf 15906726091) (lf 15906726091))) (node (node (lf 927828394321764486) (lf 1135014318145765392) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 64324987412501) (lf 139648178307096) (lf 64324987412501) (lf 64324987412501)) (node (lf 679955) (lf 123157785346106) (lf 679955) (lf 679955)) (node (lf 8389566565) (lf 107763548586026) (lf 8389566565) (lf 8389566565))) (node (node (lf 1677910035) (lf 1144008871808172067) (lf 1677910035) (lf 1677910035)) (node (lf 35738356244511) (lf 918828887084204060) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007691) (lf 7822284280641524072506) (lf 1007691) (lf 1007691)) (lf 2089087))) (node (node (node (lf 4630814725) (lf 3162419) (lf 4630814725) (lf 4630814725)) (node (lf 88253503491431971867082756) (lf 7526956208386795044880) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 128107132035271) (lf 9297978755151535980574) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693637) (lf 1071979319612260414) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3309933) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 864774695634042904) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912858267791) (lf 123156845821996) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127639757) (lf 8560226076996030562318) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 79724190736521) (lf 900827138058944536) (lf 79724190736521) (lf 79724190736521)) (node (lf 3691405351) (lf 9371765728147973521432) (lf 3691405351) (lf 3691405351)) (node (lf 9003002018649834406036) (lf 138552156323916) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1103514964915290292) (lf 8560226095687728234544) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1253401) (lf 13691805772) (lf 1253401) (lf 1253401)) (node (lf 140200686117047) (lf 837768490630152220) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056347) (lf 8265096213702441074752) (lf 2056347) (lf 2056347)) (lf 17047716064))) (node (node (node (lf 2617368583) (lf 3440961) (lf 2617368583) (lf 2617368583)) (node (lf 126456052375714) (lf 9297870661063897497616) (lf 126456052375714) (lf 126456052375714)) (node (lf 7181279307) (lf 9298167906335885885470) (lf 7181279307) (lf 7181279307)) (node (lf 7047274535) (lf 6494001586253917896712) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017453136196747268) (lf 3219847) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3288670225) (lf 9371657641756916432920) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 8265042159511796252716) (lf 5436465225) (lf 5436465225)) (node (lf 140203773485263) (lf 129752305074196) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7674638247921714299016) (lf 109964249595932) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 450601) (lf 9371864807339775852568) (lf 450601) (lf 450601)) (node (lf 2023641) (lf 9297978767246163886132) (lf 2023641) (lf 2023641)) (node (lf 958569) (lf 129755526299716) (lf 958569) (lf 958569))) (node (node (lf 3959676955) (lf 900827139937992756) (lf 3959676955) (lf 3959676955)) (node (lf 581699) (lf 1008916274136809500) (lf 581699) (lf 581699)) (node (lf 14832804045) (lf 14161084424) (lf 14832804045) (lf 14832804045)) (lf 3326217))) (node (node (node (lf 40133852274697) (lf 3293515) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727649128485) (lf 116557896908816) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551661581) (lf 900818886352863272) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047028777) (lf 78074720927756) (lf 7047028777) (lf 7047028777))) (node (node (lf 43432789811215) (lf 107214597963811) (lf 43432789811215) (lf 43432789811215)) (node (lf 133602945179827) (lf 7379472332187444281368) (lf 133602945179827) (lf 133602945179827)) (node (lf 123709085573325) (lf 138550545711156) (lf 123709085573325) (lf 123709085573325)) (node (lf 7047094321) (lf 114360215797796) (lf 7047094321) (lf 7047094321))) (node (node (lf 46732801187861) (lf 1597480) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104749883086422042) (lf 1008893184392282140) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510288969) (lf 8265096207105371308084) (lf 6510288969) (lf 6510288969)) (node (lf 16846315707) (lf 8781713142954398154832) (lf 16846315707) (lf 16846315707))) (node (node (lf 10551960982613777399822) (lf 1008913531397734458) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125908377182341) (lf 1008893184392364062) (lf 125908377182341) (lf 125908377182341)) (node (lf 1585320401457348688) (lf 1044957720103157796) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195157))))) (node (node (node (node (node (lf 155659) (lf 3391773) (lf 155659) (lf 155659)) (node (lf 12819095695) (lf 918841539252813888) (lf 12819095695) (lf 12819095695)) (node (lf 1630279) (lf 6862963501421172195358) (lf 1630279) (lf 1630279)) (node (lf 1843409) (lf 14161362986) (lf 1843409) (lf 1843409))) (node (node (lf 79791760605869319544422404) (lf 3359055) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 7046832169) (lf 6862999522521609830416) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939109294114897932) (lf 864791188308672552) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108541542600) (lf 6493992581253686394892) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 87420906365067) (lf 13087408144) (lf 87420906365067) (lf 87420906365067)) (node (lf 133603213598867) (lf 9371720692151699734552) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709085556937) (lf 112162400469046) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852679219) (lf 96768163708966) (lf 7852679219) (lf 7852679219))) (node (node (lf 117110136283283) (lf 116561319460904) (lf 117110136283283) (lf 117110136283283)) (node (lf 138001528610987) (lf 102258474024988) (lf 138001528610987) (lf 138001528610987)) (node (lf 729113) (lf 8264979114614571089974) (lf 729113) (lf 729113)) (lf 1711436586065756268))) (node (node (node (lf 1597587) (lf 3211559) (lf 1597587) (lf 1597587)) (node (lf 123158188458128) (lf 1135023667417153620) (lf 123158188458128) (lf 123158188458128)) (node (lf 44535120437257) (lf 6862999530218191224862) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892515) (lf 14161674320) (lf 1892515) (lf 1892515))) (node (node (lf 1138699) (lf 3375457) (lf 1138699) (lf 1138699)) (node (lf 59926672416811) (lf 7527136352371890192400) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854107422429315212) (lf 1135012667535654952) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846250155) (lf 8560226075896518934540) (lf 16846250155) (lf 16846250155))) (node (node (lf 26939175854089) (lf 774702701744513048) (lf 26939175854089) (lf 26939175854089)) (node (lf 99517816152213) (lf 7527082313574408159256) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 113262583201856) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 9002947950159027896362) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3691241495) (lf 12214255651) (lf 3691241495) (lf 3691241495)) (node (lf 34638576148511) (lf 12214255644) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810635) (lf 9298113878533520130106) (lf 1810635) (lf 1810635)) (lf 115457101795695841518534718))) (node (node (node (lf 10000375941) (lf 3277113) (lf 10000375941) (lf 10000375941)) (node (lf 810742502000967812) (lf 810727101253779472) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 128106595131529) (lf 9297996769550045495326) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 1099008065611399276) (lf 16443580645) (lf 16443580645))) (node (node (lf 1155085) (lf 3482023) (lf 1155085) (lf 1155085)) (node (lf 1062946280693907620) (lf 1134990677302804504) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8781650092566125297862) (lf 8264952087519248678956) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307497500845) (lf 90169885884436) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11879456911) (lf 1144021517937393688) (lf 11879456911) (lf 11879456911)) (node (lf 1107989974220161190) (lf 9297996766251510611992) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 974937) (lf 123159530176596) (lf 974937) (lf 974937)) (node (lf 1040503) (lf 9003056039848619868208) (lf 1040503) (lf 1040503))) (node (node (lf 10268893333) (lf 15033720928) (lf 10268893333) (lf 10268893333)) (node (lf 140200551833759) (lf 1008906378532012060) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389402717) (lf 8265069196502723313736) (lf 8389402717) (lf 8389402717)) (lf 3162371))) (node (node (node (lf 10134610055) (lf 3195205) (lf 10134610055) (lf 10134610055)) (node (lf 2751782949) (lf 1134986279256391696) (lf 2751782949) (lf 2751782949)) (node (lf 15772262603) (lf 12885426216) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 8560081958509419560968) (lf 15638257831) (lf 15638257831))) (node (node (lf 112709673787525) (lf 3473789) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879678096) (lf 864774695634141208) (lf 11879678096) (lf 11879678096)) (node (lf 53331750395977) (lf 8265096202707324796972) (lf 53331750395977) (lf 53331750395977)) (node (lf 139654017663182) (lf 6494001601647080685604) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 12013707411) (lf 138551552344092) (lf 12013707411) (lf 12013707411)) (node (lf 3557105689) (lf 9372080980121890029592) (lf 3557105689) (lf 3557105689)) (node (lf 1827015) (lf 9297996781644673400884) (lf 1827015) (lf 1827015)) (node (lf 8389615723) (lf 129757942218856) (lf 8389615723) (lf 8389615723))) (node (node (lf 12550627467) (lf 1144021519816441908) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 1008919572671741980) (lf 1613893) (lf 1613893)) (node (lf 778319) (lf 14966423564) (lf 778319) (lf 778319)) (lf 3162383)))) (node (node (node (node (lf 1138821) (lf 3522845) (lf 1138821) (lf 1138821)) (node (lf 15100797081) (lf 1135014321366990912) (lf 15100797081) (lf 15100797081)) (node (lf 98531217785703672605851654) (lf 98966650126366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942183) (lf 950367285326413872) (lf 942183) (lf 942183))) (node (node (lf 110510650499207) (lf 3375445) (lf 110510650499207) (lf 110510650499207)) (node (lf 1400875) (lf 8264952072126085890064) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 1008906378532012072) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742795) (lf 96766418878476) (lf 7315742795) (lf 7315742795))) (node (node (lf 113810124972175) (lf 878301992559493136) (lf 113810124972175) (lf 113810124972175)) (node (lf 8929061901273685835922) (lf 105563317338136) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1008921229322191048) (lf 138550679928886) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16443662515) (lf 130853024677926) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283269) (lf 13087637548) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126004372998078634) (lf 123151745089564) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272265) (lf 9298059833138968330294) (lf 15101272265) (lf 15101272265)) (lf 16980599029))) (node (node (node (lf 1409359877) (lf 3424553) (lf 1409359877) (lf 1409359877)) (node (lf 417827) (lf 1144052856904466556) (lf 417827) (lf 417827)) (node (lf 99135164195684672269221896) (lf 7600869293167915466782) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1990851) (lf 15839420524) (lf 1990851) (lf 1990851))) (node (node (lf 2885804043) (lf 3490145) (lf 2885804043) (lf 2885804043)) (node (lf 26941055082509) (lf 9372080975723843518480) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028331806735) (lf 1008922871206674472) (lf 61028331806735) (lf 61028331806735)) (node (lf 8389501035) (lf 7674593210272011567118) (lf 8389501035) (lf 8389501035))) (node (node (lf 44531361882121) (lf 10939990040) (lf 44531361882121) (lf 44531361882121)) (node (lf 99517749035156) (lf 9297969744653746339864) (lf 99517749035156) (lf 99517749035156)) (node (lf 102762089264516544363790356) (lf 139650862661696) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461525) (lf 107763951239216) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12282175639) (lf 12483584058) (lf 12282175639) (lf 12282175639)) (node (lf 11732417495893935570974) (lf 13690830876) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 2056415) (lf 7600959383852160712768) (lf 2056415) (lf 2056415)) (lf 17114783983))) (node (node (node (lf 13221666949) (lf 3522875) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 918813493921284112) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7969930299079227113608) (lf 7822284265248361283614) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676933) (lf 6493893499862860808200) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740957921293) (lf 3252619) (lf 24740957921293) (lf 24740957921293)) (node (lf 1450033) (lf 6641539518842936737816) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 8264961094718503436332) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1067481769849749676) (lf 6567833605142233874452) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114908697043081) (lf 1335324) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653868811560468630) (lf 7822284261949826400280) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974919) (lf 139653010145376) (lf 974919) (lf 974919)) (node (lf 17114783987) (lf 129754318340146) (lf 17114783987) (lf 17114783987))) (node (node (lf 14563877001) (lf 16913031292) (lf 14563877001) (lf 14563877001)) (node (lf 175926223028272) (lf 1008908577555300380) (lf 175926223028272) (lf 175926223028272)) (node (lf 6241820701) (lf 8265096220299510841420) (lf 6241820701) (lf 6241820701)) (lf 3293443))) (node (node (node (lf 13356032135) (lf 3342661) (lf 13356032135) (lf 13356032135)) (node (lf 26940786663433) (lf 9371720687753653223440) (lf 26940786663433) (lf 26940786663433)) (node (lf 15772246155) (lf 14227767336) (lf 15772246155) (lf 15772246155)) (node (lf 15503777959) (lf 114358336749576) (lf 15503777959) (lf 15503777959))) (node (node (lf 918813498284261508) (lf 3383707) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1466419) (lf 1008889885857480728) (lf 1466419) (lf 1466419)) (node (lf 53331750395921) (lf 102266661453876) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449976881) (lf 93469494558756) (lf 7449976881) (lf 7449976881))) (node (node (lf 15944596496403) (lf 837759151492251678) (lf 15944596496403) (lf 15944596496403)) (node (lf 532505) (lf 810734797835190300) (lf 532505) (lf 532505)) (node (lf 2023575) (lf 7822284277342989189172) (lf 2023575) (lf 2023575)) (node (lf 17114833147) (lf 134156257230956) (lf 17114833147) (lf 17114833147))) (node (node (lf 1279072873654468628) (lf 918841538581725238) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 97926681115943859833552900) (lf 10603528222) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1827023) (lf 950350790772703252) (lf 1827023) (lf 1827023)) (lf 3375377)))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 1138823) (lf 1138823)) (node (lf 12953264273) (lf 1008916280780783688) (lf 12953264273) (lf 12953264273)) (node (lf 15503843527) (lf 109961766567966) (lf 15503843527) (lf 15503843527)) (node (lf 1892581) (lf 1062965522348212272) (lf 1892581) (lf 1892581))) (node (node (lf 110511187370117) (lf 3490133) (lf 110511187370117) (lf 110511187370117)) (node (lf 837764100167843978) (lf 7084369458605781860368) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 130306155323533) (lf 918836583665713192) (lf 130306155323533) (lf 130306155323533)) (node (lf 7181262891) (lf 97865930522636) (lf 7181262891) (lf 7181262891))) (node (node (lf 7600770206283894702214) (lf 918841536031588368) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7852171315) (lf 116558433779736) (lf 7852171315) (lf 7852171315)) (node (lf 696403) (lf 112162668904506) (lf 696403) (lf 696403)) (node (lf 2007157) (lf 97867943788586) (lf 2007157) (lf 2007157))) (node (node (lf 954862087049461892) (lf 1135001675037114412) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9224227823600260169882) (lf 810742494416699420) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761931) (lf 7379562422871689527354) (lf 761931) (lf 761931)) (lf 16980549853))) (node (node (node (lf 2483134469) (lf 3309867) (lf 2483134469) (lf 2483134469)) (node (lf 1466531) (lf 6641512492847125954576) (lf 1466531) (lf 1466531)) (node (lf 114912455614661) (lf 9371756724247253647390) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315726437) (lf 16376291444) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476770955) (lf 3228003) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292645) (lf 10200776728) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929432590) (lf 102266124582956) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7315497005) (lf 114358739402766) (lf 7315497005) (lf 7315497005))) (node (node (lf 10035389090457605750796) (lf 878304192119652376) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134152566636692) (lf 7527091320773662916632) (lf 134152566636692) (lf 134152566636692)) (node (lf 134704470204565) (lf 113263388508236) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513980628) (lf 130853695766576) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12282224791) (lf 13087801408) (lf 12282224791) (lf 12282224791)) (node (lf 106115691405471) (lf 16912449564) (lf 106115691405471) (lf 106115691405471)) (node (lf 1728667) (lf 9298077853035035983936) (lf 1728667) (lf 1728667)) (lf 17114833089))) (node (node (node (lf 1006706695) (lf 3350935) (lf 1006706695) (lf 1006706695)) (node (lf 10847144904496058220550) (lf 6715326490739862650896) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262142083443753096) (lf 9371864810638310735902) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15369543845) (lf 6493992579054663139336) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217805837) (lf 3449251) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288702993) (lf 7526983234382605828120) (lf 3288702993) (lf 3288702993)) (node (lf 5436465229) (lf 9371783753541599313964) (lf 5436465229) (lf 5436465229)) (node (lf 8523735147) (lf 97866467393556) (lf 8523735147) (lf 8523735147))) (node (node (lf 14026940553) (lf 107214597963804) (lf 14026940553) (lf 14026940553)) (node (lf 4362526745) (lf 9371846792941266337816) (lf 4362526745) (lf 4362526745)) (node (lf 1777875) (lf 7379517383576880857140) (lf 1777875) (lf 1777875)) (node (lf 16577781943) (lf 134153170223166) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946378259) (lf 878301994975412276) (lf 1946378259) (lf 1946378259)) (node (lf 1581233) (lf 1008911876090232860) (lf 1581233) (lf 1581233)) (node (lf 15101305045) (lf 950340894362599432) (lf 15101305045) (lf 15101305045)) (lf 3211529))) (node (node (node (lf 13745036271621) (lf 3408201) (lf 13745036271621) (lf 13745036271621)) (node (lf 57727112241161) (lf 105562780467216) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162629) (lf 819754091852234792) (lf 59928820162629) (lf 59928820162629)) (node (lf 860261) (lf 134149546344456) (lf 860261) (lf 860261))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 6641602569237720039448) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5436416017) (lf 113261777895476) (lf 5436416017) (lf 5436416017)) (node (lf 7315726417) (lf 97867541135396) (lf 7315726417) (lf 7315726417))) (node (node (lf 46731190542357) (lf 1144021518340046878) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576115755) (lf 918821190502694940) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385289) (lf 8265042163909842763828) (lf 5973385289) (lf 5973385289)) (node (lf 17114816755) (lf 8707908152260916215888) (lf 17114816755) (lf 17114816755))) (node (node (lf 1302559) (lf 1144021519950659638) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 864777994169024542) (lf 117111478853765) (lf 117111478853765)) (node (lf 12986944728738600517712) (lf 1004399484933111844) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391763)))) (node (node (node (node (lf 1204363) (lf 3195173) (lf 1204363) (lf 1204363)) (node (lf 105563720712336) (lf 1135019269370642508) (lf 105563720712336) (lf 105563720712336)) (node (lf 1646665) (lf 123155906297886) (lf 1646665) (lf 1646665)) (node (lf 1876131) (lf 14161526846) (lf 1876131) (lf 1876131))) (node (node (lf 900799099506311300) (lf 3359067) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1053944578863022218) (lf 7379535378184181071888) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8707854109071898132676) (lf 900825483422728232) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 114358605185036) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187857) (lf 1144021517400522768) (lf 1187857) (lf 1187857)) (node (lf 3557072917) (lf 6715425574329711493144) (lf 3557072917) (lf 3557072917)) (node (lf 1745107) (lf 138550948364346) (lf 1745107) (lf 1745107)) (node (lf 8389566549) (lf 114360618450986) (lf 8389566549) (lf 8389566549))) (node (node (lf 2080579607) (lf 12080021539) (lf 2080579607) (lf 2080579607)) (node (lf 69823350956091) (lf 954857684640038940) (lf 69823350956091) (lf 69823350956091)) (node (lf 614427) (lf 8265006138411358617658) (lf 614427) (lf 614427)) (lf 14093884496544902529118))) (node (node (node (lf 9463472261) (lf 3195187) (lf 9463472261) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 9371630615761105649680) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128106595147913) (lf 7084387480700872769566) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 950373883738456132) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 3285391) (lf 13624270987) (lf 13624270987)) (node (lf 97318390243469) (lf 900803493189877784) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405666967695) (lf 138550008840236) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127639725) (lf 8781587005880947834894) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731956877) (lf 918841536568459288) (lf 9731956877) (lf 9731956877)) (node (lf 4228309031) (lf 7084387477402337886232) (lf 4228309031) (lf 4228309031)) (node (lf 9002984002601856041108) (lf 139651667968076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9298262528114529304756) (lf 8707800048277673082928) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1677910037) (lf 13826023502) (lf 1677910037) (lf 1677910037)) (node (lf 140200686117023) (lf 900818886352863260) (lf 140200686117023) (lf 140200686117023)) (node (lf 9224371956932425629850) (lf 9298113881832055013440) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17047716032))) (node (node (node (lf 4764852231) (lf 3506497) (lf 4764852231) (lf 4764852231)) (node (lf 126455045701766) (lf 9664004112) (lf 126455045701766) (lf 126455045701766)) (node (lf 5167996939) (lf 11543085096) (lf 5167996939) (lf 5167996939)) (node (lf 7449927719) (lf 91268592222216) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743115) (lf 3375485) (lf 95117487743115) (lf 95117487743115)) (node (lf 4362477585) (lf 10200875032) (lf 4362477585) (lf 4362477585)) (node (lf 44535523123217) (lf 7600977387255553949740) (lf 44535523123217) (lf 44535523123217)) (node (lf 140203773452495) (lf 134150351650836) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3422724115) (lf 112163272884252) (lf 3422724115) (lf 3422724115)) (node (lf 450585) (lf 9371873814539030609944) (lf 450585) (lf 450585)) (node (lf 1777815) (lf 7084387492795500675124) (lf 1777815) (lf 1777815)) (node (lf 1693418338862825560) (lf 127557308317776) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10671579283) (lf 918841538447507508) (lf 10671579283) (lf 10671579283)) (node (lf 614467) (lf 927853678659469340) (lf 614467) (lf 614467)) (node (lf 16980353237) (lf 14966390792) (lf 16980353237) (lf 16980353237)) (lf 3178765))) (node (node (node (lf 40134926016521) (lf 3342667) (lf 40134926016521) (lf 40134926016521)) (node (lf 2751766537) (lf 123154966773776) (lf 2751766537) (lf 2751766537)) (node (lf 100344827939109294114947140) (lf 1008905279020367912) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7047028777) (lf 7674485122781442850828) (lf 7047028777) (lf 7047028777))) (node (node (lf 43432789794827) (lf 878285499884830736) (lf 43432789794827) (lf 43432789794827)) (node (lf 102816485367955) (lf 7527046284777389129752) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912858316945) (lf 139650057355316) (lf 114912858316945) (lf 114912858316945)) (node (lf 1657385143260479568) (lf 127554355527716) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 83417800140907063963435012) (lf 107214597963816) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94905178124557991190806554) (lf 1144001175226662940) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 794713) (lf 9298167918430513791028) (lf 794713) (lf 794713)) (node (lf 16846250171) (lf 9003074071839315427408) (lf 16846250171) (lf 16846250171))) (node (node (lf 10551960982613777367054) (lf 1135009369000722467) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8412670172896167502018) (lf 1134993975837786142) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1585320401457315920) (lf 1004399485067329574) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3293461))))))
set_option maxRecDepth 524288 in
private def p31382 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1da43908788a1fb43543af4fa59f4a07ea87dc5a90b560e4287cc51721ef1c7c29850af8baa161c38f90aea0df41bc1e750f587864272448c5311122225c47188b111a623c4474875f0f3e43ce3758784a1e33f0c46950818e8e420283cc5e50afe171c83c484b91c6212a44dc8ef11361552877c74f0ea618ca84bc5a1212d14f62c6853c90c3218c43050ed91ea222e463888aa1d71acc0688484a16317ac1d690b0a1d315fc2e485faa1cf17943a5876b075243963d090a10bf53fa67f48392a1c70bc47d050e1831a14f286fc2f9066517de2be84f30bed43760878fb2a1b7148c2df50d98cce1a1286bcf87005143562a78432a1a71d8c84b50cd82ea07ba83ec64b0491419e0ea8763075607bc833907ca1631d8c8668f8ca12b15f427a85f8915f172484a481190b2217c47788b1102222bc85881faa087147c82150d1a12a067c45981fb1037218c40d50cf9156200e46b8802a19b3e8c84b506fa0de23b2853d0a71021432e3bc87770c65432602381912147007c07948199032428c1e750c78be21dec1e287b2a18b043c26450c38a3e177429e50c18a3e14f285fc3f10a7142f632286cca177031c0f850b98a3e14e285bc8b1115d42d60b38308a167076c0f7506983aa067c83481fa814b067c84640a38146003405250b18a9217ea857c17720f7145c83d50ad85f20e32855c7690f1142a617c8390a14b17a485250a791de229a83ec5e920f942962fd88a711de41f640888ed20f941fe2ea907ea14722c442f50a1914e427e47788eca13b0be41a4509b824207b284cc5e90e9a0e8c3d050978bd21d341d687a0a0ff0e9483f50958b0217ea849c1dd0ed242462f581a705e20e9c1bc884b11c6204c0fd508f88221152470c8e311c142362f5839d03ba07ea845c8e5112614c2844c8a91f1d421e44888e310ed224e46b8892a10b145c2ba853121073f147c750818bd21d8c83587a111c2238c47848019122238c400507f8bd21d8c83588e111c6204c478907d83f6154c3d0507b8a62224c46b880903dd41e63c485fb1f733ee447050779162206283ac39903f541ce7dd81ee900f238c4035071915e22c446c506f91de2162836c1af0eaa0d22835c7630f1141a60f7881120cf23bc402423f807a08fa832c5dd07e214ea831c0b70da541860428825904a236c3ea505f8cde19b42b8505d8d4a1b8a82dc6290c5a05a418650598c5a1884031825ea0af011c0795055816e03b2829c6530a6e1d02343c649088a1a1a828c69f016e0af414e40f5818216fa078c0f1001e03d27fbc66b0d4a3fdc131504f8d3e0a62826c6670d05411e11b9046a097194c39c50498d2a4112033c11500ce15c2823c16706563fba822c0af0521410e2eb853ca08302f414d503f8d1a1aea81ec831103921b6452886ca07703cc81cc48d093a16fa81bc167206b011c0c85033882a00a2818c58b0ae140be3228682a05b013c29b8196a057191c34150298d321b32813c1e703ca00a23f0c8dd0fc11f1e3e3800aa04b07941c8500f8cc2403a3e4c7c90015408e32886cc9177233c45d440587c2126c202502187b618fc29583ee8933126424585bea03f1fec41ec8db107940761f08404a03701bc2b8501985ba319a80bc06904bd405646d8824a02708c40288657049920a633086828f9b1f34414501187c601ac26286690839403e3d886e2a01b1b2c805c69b0d3a16fa804c6330052096c31980290eae06e41a6500784621954387824f00220c2a802c70f0e71400e413883391ba20ca7fcc2312002092c30b86191ff14006006800f04be188414d4fff8d3e0a6a3efc8310fbd3ff61f080510cae10027fdc7b10f851ffe1f080510cae100a3e8c1810fa21ffa418c8db106120fe34f86ce84c3237441f4005845e001402a82f7067209827fcc25f1fef005c14d44a98abe0d32251c4a90b4e128a7fac46909491f9645287e49fe71f8c7f8c8cf10d13fbe387830c9fdb08c4028865704953fae35480c3053922de3e688b70c293fa605e86d38d4a0a6a368c6d10c321b4a7f3c22d00ba095a7f2c7ef1fc723bc408411d8c921a0208dc11b002e04727f0c70f06521cf27efc36d06b20dbc5714fdd86ba0dc459a4fdb89d219e47bb4fd980b2197412b4fd7818616fa7eac70f0c8e1cda7e9c6790cf62fe2345c67918551a2634586170d113f462f6851f0b1215c272dc27104ca396a7e7c5ed09fa11942644faf8bde3eba222c445087215c27e6c6a50dc93f2e353829a9f931a8437046a38efe1df431944579f3e08240f0802888a3115c2ad84508d431a8c35085be9f8f164c0e84fc591523f0e47188909f8307b47dfc89311ae20227dec5c903da17e47ddc8071f73238c4544fb788b612027dac46d099d3ece2f7841108ca13ec2644fb18bda14047d7c41109993eb620885ed0a0213227d5c7750f353ea672e82751ccd1ba6352829e8dcf1ba431086e69f4f17ac0ee876b03fa3e963d08fa3903222c447b4fa183b60de21c7c6a90b7d0e361c785bd07193e7e0d881df04113e7632386809f371af436186329f330b7c2788f9781a204da7c9c5eb03aa3e4a362c6bf0d8a18ca7cac3db09e613b41f54f9387423e327c8c6f10dda3d9a7c7c5e50aea170c2fd4f8d834e07ea7c5c5c509de12027c4c5e509f216042ff4f87816a02e42df4f8582ce0c2a7c1c229047d) (ReplayFast.packedGroup 6 0x232a84ac2f9068942160278400a0d341a406d507b88ca1322244c4890b7d41a63e587e2a0cf1f243eb504f88221132822c16d2185400638b87849fef0104022853a9fbb06e47ecc0650ae13ef6026853e9f4f06cc0144e5b8bce466a29cc51f0a7123be2e7907a91c7175483348dd8bd641a2408c5e510210016119800488af17cc22b48db8bca3ef246bc1dd224d23560ee9164919f15dc8b148cd8b864212465c5d52199231e1d58fa6917f179484a423f8c8608fa45cc5d520d522d62f290e8916308d482748a584564112451c2351fed22861b68fdc913f09bc72d489d84ee3f62431c235200107f62f581fc84a708ac12945ff8bca17fa17bc22f05ed0bd611782f484af08ac12b425584560952148c22d05210fae1ed83ea87db0f6c1f643ef87b60fba259c5e7096514c628b85308a5b145c29645fd8bca17f23d0c5e90f4108062f5820083f317ac0fc41ff8bd607fa3d1c5e90f451e7e2f4879e8f4f17a43d344b98bce12e225bc5e7096d12c62f384b0896b179c25a42418452090211ec2290479213e431884e8b4722c42d1480d91622032207c8cf081d1f2e46787ca8fb3233c3ec47c991ba1f22433c8dd10cd1ff646e87fc903f237440f4883918e220a3f9c8c70fe5155646b855482c3235c0b0482f91ae20ba440c8d711a921fe471887e90eb238c43a47d391c61f4a43dc8e311011c26477870890e323bc43d484991de212242bc85710e11fde42b87f690df215c4374463914a118a3f6c8a50fd91f6e45287da90ab22fc42a4847917e211a30ac8db0c291f1e46d87c690a3236c42847e791b61f9a384c8cb0e1121fe46687088c2b22d430a487d917218522d1c8a30b4521ee44f85a290eb22842d14555913a1552231c87d08c521ce43d846290e321fc231440f90e6103a3fcc871081d1fde43a840e82c31fe40b047d38fee0582005c7d300151f2e3e5800aa34b1d1c88ec76b03ba447212cc22b04b117de2f285f6a347069c0fdc5eb03f517e62f285f8a343007c18650bf8b16177485f47a58bd21e92895c5df225542d611b90b4a04300ec8105049845a4122820c2352081405e1199016a0c708d48314fe18caa3f827f7c2371fdd401e1949006a33f19ac7e64fcb846a3f2a7dac5ef1f691ba611a86e8849f08c4127424d846209321ffc3e107fd100e1f084028e2b148c38a416b8a4a05aa124c2310491092e118824a848f08c412342638466098a14bc235052d097e119825e84bb08cc12e45418a3e150229dc51f0a7514fe28f853e88e30f94238440187c21002264c5ef099110761f1841c853f08d414f4299846a0a6214ec23505390a6e11a829a899717bc26544c78bde131a266c5ef0999133e2f784ce8f6717c43d9430d846e0c32187c237061d0c2e11b830a861308dc1844f85846e3e1288bc3c1222d414611a90509fd708d47f54ff9856e3fe27cfc5f31f3d458e2759162841317cc104519d882615c28cdc1f90b3e12ca8ccc4650949465e284844ea32b191c39b91938c461a0a895c51f0e5e44aa8c8c52b1c35422e393908a91770b743814869917621a28c7c5d52165461e3939186a31b0754858488591d222c4442508b8a2e1754845518b912e23a2342c64b0d09422e3c4817d21154626843842c915f179445750f78b0e175487b51878baa41ea2fdc5e50bf546163b49078a24f067c893518388ca46062ec84fd093d45fe469875ea2fb17ac0cf81faa2f7173c0bb90b2a2f3136c8ab517789e61c0a83ec23120f945d60b690c08ee71dcc3b88632a2e716ac2de879a90f3235c43c5171916642cc407c863101d45be2698ce291db23bc2f488ed0f4121064678840a2db1dac2f483a90e9a1e828b5c5c90ed642960ed83ab214a45a62a485471f49438e3b583a921c5459e0a9849ea2cb15fc3b583ab214943162f984110a0643128b1c67f00fe45861f48434a1c31634870515f81ce00a2297c5170a5d457606881f0a2b7116c24245398a7242fc1fa86cea2b3201c42d47f190f2235c3f85157881210ca884c5d3221145561188330a2a71e54251507b82fa41ea8a8c3e90859453e0268192a29b05f40f7513f866244fc199514b863a07ba3e7c00b114a1f3a896c3c3225945262e481d521a317ac86850e18e6643828a3c1e70da708d4369453d8a3e177c29e50758bd641d28a2c1e708d216fa83ac7430aa641d41a4514382da07ba7c6c5eb075a3e328a0c51702da14c289fc04d049544f60b680c703d9225e45888968feb218c3fa488791de221a89dc6610dc144e63ba90a8a26f00fc0764fff846a3ffa89ac5a10b3207ba899c5170af205f439285cf0a6142fe28f90bea263034426c8136a0cb147c832512f809603b2462c8c7118944b617c906ca2570fd429c4fe98eaa3fa486350e18a3e177c8704fa99e120a2c7d4512999720db462f51278ed21d1c88e512582ee07ba891c51f21c14486470885a9fd31dec1e181e31fd2445a88fc76b223b0eac7d2c5e91f49446e3b19114a1ef145c0bb90f6a233063c0c38028a22f17cc0db81e3041144563909078a22701f4888c6790865443e0ed90cca21b15b42b58348a217177c3cd510981a207b2883c4650b7d44160c28028a1cb17942e3876321c9440e2e68890868f05f42e7872520f50d161a2856f068d440640688b111d122463b187470a2e15e438f8890a1ff)) (q (ReplayFast.packedGroup 6 0x1edc2e785170bca3e3c45388a91156201c7e188030a6214bc38b863f22661d6c1b8876d033a06840cf896b181a300c0568c07076a453a056c3db213e173c28b81db0ed607b4438879f007202b423a86148edb179465c87b7038a226c019842300b602143eb886707d61db41da925b229e300a3b6c5e50efe496c60381db0ed61db23bfd25b18191db60f6847510e11d963b28af48ecf02f4014476586be32d2349c8b710e5185636d86d724910ece1af8a6886ff208c5ca92b7197632e430a837f16063024674817721ee0dac44c8cc70e12203c8c78cd286ff173c28b8cb90bca3e3c45388a9115622b484f88071f86220443c8803118a1d9458289951332302c0bb913304220eec0db85310a5e3324536871b0e4613e48fb870919aa076c46d80cd01a203241f5886510da20c4428837f25721d1c3b5879f10e21a4c36c887c86ff22f419c879d0eaa0d24177837f0ec21db43d9887d0d761b5433a86fe86ff212443883b306fe1a5c148476591c2173c95f892915961c7c94591ab160e3fa457d470987761dfa30ac61516060d7c66746158c2a334458246159f1e22ac44088a911c23f0c43d88a7213e173c28b92c1124e24ac5658af904221c7c8eb928b0e9628cc8d58531160e1d7c27c8afb02f60efc3bd86790cee19d40f1839105de1c242ce87650ece185443290ea8e131e1438486b30d5e4a42960cf8f11524afe7e190f6a1d743ac1f552bd8dae21f2947c61510c9451e17c877b251e1d541c691470f65408e34f902299a30d7c66852b799762e5495b8af4a577056c25052b999d6463c66b52b7997a41ce0bb85cf03aa41cc45752b5a31e4ace7dd88aea42b485425b52b1862a0de2957d097114d4ab6022901ca5570f942df52a98caa1cda953c07f02714a9645987f502714a8e2e185f89f473e8c3d252a18ade08228fbc4f923ed4a7e33086470c654a7635480c305354a4e94983eaa13b157c2ae83b521394a6e0f19138a29f0be489c8333066205948a752998092093a3fbc7f700154a5e32692958d3218ca949cff110e54a4643e886d07d54a3e17c928d8ef60e42945c7630e8e1e143af86eb0f3d48fe07e923f09694a260fb8220826b03f409a528781fa07e2942cff107d52e763598b9c99cf092c006825e9047208c580858119cd208e2bd857516051b7e43788228dbb1b7c36e8632a507193c2004f8d83aa3e328e3c41d0ae13ede2e58fb7238e14b2878c52d21e21d7a940c76910e149fe39d927d8e4e05f476f527b900a3f8c4439245a48a07e2898d1310dde121293cc52b086949de3118738909f0de442788eaa4eb11a42535273a4b649c67dd85faa4df42dc2fd526d8e1a1ce2935c0b301d949a63bd87b2a4cf19947ce52658a06498e20884c6a4c322a48dfc80711c246fa874c5dd218614ec38b83e721d1497e2ce8484a4bb220443c90e8a4b707540f7525991d242dc2fe525788b621c292ac5bb0949433620490cca38b170c2ba84e707d247128e5d1cb0a61117e912879a88bb117c22e91aea1fb01fc33f90fca4a71ab43825251a14e17e2927c6ad094d49361828714a497156c2b681d0a493215c00551e790f222048f352478cae40727eac32f1faa0cda922c5510965490e26a90cca3470e9c0ee91a2a4831b6c25b84b50aa248fe2cf81f8a47b1044288523b8d321b3a8fbc07d23ed48e62dc879aa46f03f4463516380fa458a91ac6d50f3d48ce0258400a4631c4c7c2522fa3161e12916c4b121da1e7a40ac19f01fa07144018814a457102407e922b102920064008530a45721e42195229836e1d541e38348a44f161438b854107ce1d7421a52258b72129a911c607044d488606384a6a43f1d541e387b2a43b1214441880aa4371d8c908c7472421486604e92178032064290ac88b102d484e3b985bea2831c5c8a052118db61e7a907c0f70269483624f804b080544be24f80b3225d482e02380eca4131d4417e8714a40f16743cf50979fc6427c84b8f8ca40b23c447091aa8eff078c17c911707220e343bf9040a4071d8c900c7470f3d1086210875ea3ff078c10451fd803e06428fdc6230e6d46e60d991b8a3f302f43694815902a222472d51638cf210d421983e70aa2153c0e2875f02da458a8fbc5810cf210d421985510a9e0714295875ea3eb1ab438051f38ed647c63a387a0a2eb1c5c8ba51ef882213228f6c76f0f8547ae23484a0a1cb1d1c87251e9881212ca8f3c71f23cb19e487e51e38abe08228f0c64d0d99477e23385bea3bb02cc0794fa783723e9a8e8d1d1111d454e85f83f122a5476e2ea81771f8243da8ecc19f03aa07e28ebc5c30e3e3e3c8eacfc50a59474e2e485fb03aa229c8e8cfe303f1473e85085faa39b14bc8e5cfc3115217ea8e4c3e90a5e11fc8e3c883112947162978fc3238722a42fc51898b960fa48c4852ea37746ec3d95111881244420d8c1b1005147063a387630f4146fe89a8788a37b1acc38051bb8daa12da8dcc2fb02d546de32984008e831194263473b8e82186c39d51b58b3e12ca843c1b102d510be843842ea3670e6410451b18a823ff419b51af8f9e21f28d6c6eb096146ae2ea90aaa353161c0bb90f7100320040e251a7816e03ca8cdd10d089d43a6874875ea2cb1acc37f51638e2e15023fdc7c70ff5449e0288657049d43a62a7842ca19b116c25848cb900e) (ReplayFast.packedGroup 6 0x17c42f687c2a64f0f2c3e153258d2a0a42991c05d262d4c860318028a63f17c42f98c6317de0eb463a531d874e348298dc7830f794c666328c7507562fba12bc05d04ad4c369868c64a62f197c12b499b8be6266a98ac6c10c65197602e865d04ad4c4e05e86e8a62307542e481eca61f15fc2ff52a38aea4a8a986c5f10bda17cc63a8bef18e245ac5c0530b8cd6405a984c31f1e054c1e9838e15050237da983c279050e37f2437c3310a6e0cba3eec86f0fb94c160558290a607102426d84b2a6031c3c1854dc189da37026e1c4d709ba370a6e0c4e109e63702909c6990d95111e2f09212808b111c3248045080504d626c8134a5ff059405d8028a5fb15f42ff52fb80d2476a97cc5830cf2497297bce8f1de60ad479a52f585320a7c05b82cca5e71a7c32882bb0d9d4bc615c804901e54bbe33c895ca5db0da41aa836b15c54bae46288aca59b107c3404e5d802600840764e558cf62e2a63ec67918f909ae135827d04e20a2472a426ba59a0a0c1358e5ca59b4b3472b52e99e423bfc1518f32a5cf3bfc75082af1e654b9633d8c5ea5c73bf41548e9ea5af4b8c96b8e8d05563a2296bc2ad25ad4b8e7518f0105523c8a970c00f003e064a96fc00d0032064a511c2030176045200dc01b003a43ba50bc6510495284e50b84f309da284a50bca1709ba288a96ec7f511654b6e068813aa5b3195412452d7856a3bba96ac049048d494692881f8a5a73e1c90552d19f7607c28e1c80723854b3e3528298a59b09dc77352cba566443a964cf87210e03b2963d2c706be0d5458452c796160dac67643478af20d1a962c651049107d6023819683e7174c06b81f283d707ac2cd81f4a587198c3ac52bf8e422d1a594cb290bf14af625a85970bf14ae62e285f8a56f171427685f8a55f02dc07752ad809a1502949c04d00a214ea92dc6250c561b92924c6230c5248c637287b2a41f187c009863103221ce486051f78c321b928edc2630ea619ac3d94891834e1d2c2bf83ad1122474695785fa9327264c45451cb8b3a12c28e4c64d0e7146b62c485d721d742e487590c0a353078c110511fa18242e40b390eb809e0642871c5a90b560e4a7d1c3ad1f463e3286ecf9f21ba082422b85bb0832132286ec56d036a132484dc46d005141962c590648dbf1b7c12050898c421a02843c047009614ea81fc39324620e324b5c04912d53fe605981189fd316042fd4b298bee13b427c84e1164a2c9c51b90dd165133ae2dc849e99d3157c2b6845299af106408684c88fef196c3fb47278e4e233266ac5c32395334e0ef908699a31b242534ccf915222ba664c45b0969303636d87a4836306d40d84c0b89d2116c8d691c89813438c42588f122d92d562bc858316a9301e0ea917c980b1acc3b4878a96c718a43674b618e424612582c5a311d12056204881496071ae43c54af98e421c7c6be4a6b94d62c0c57c8f1496070a8c1578e8c95f30aa47474a6b9de629ac7774a6f85460ac47914a6d85563cd2535c2a51d1129a60b181ba946701344cec655049d266e4cd8c11075634024cdc3a9075a304a4cbc57f132d205603e8814933316642fd49978af2161c5b049958cca198c2b8499390f61212207c40f0bf125ae32882c3049d24ae1f4852e9253462c83549058e4a2a42476c00f053522f615e8ffe9123166c2cc8fa490e70a54319486d8e4a1c845b1482383b617540f8480189f217f23bfc5c90afe49c23b2c5c924b518562e488b51f76496a309d2ad089911d61da82f921f5103e47688a68767235457d437f9f8a44ca0ccc807211106560cc80110329067627780d111b5002638f87888007000c65d4007a356238440940039972000c3dd8af519722e540018215043a05dc00385e90012440c60540098bd205dc00485cf043a17b40ea819f11221d1c4cb899b14da0dac88f80ad1992335438b82f9076a42741a2838d06620ccc0268ff90326006429281650366417c1c886a30c96317c04d867b05ba01ec73340ad833e07542bd81770b9e2004298888f11323f8c407909b03f1001e65c80070f723032003ccb90f7233ac0038a6e80131eec10a800915f22b2c0ea8b0521621ee4583405b91c21e22004c215043a0ecc004835f1809002665f8007833e07548ed90f7235204848e8400399762bd465e8cb9172a208c3b2837f0f6e185410887831f1e22a47e1913300061c2465940038b9e05dc7c788a91f8614c4297863f0e361d741b8875b07b622cc3fa88ab100621e44408807114e427c2f281b719720eec28b877f000e06740d081c100b6076c3b580ad03da21c43cf80030012184c48280d10db647dc949405b94d6264c27c81ef03a611d410480cd241d001e2e781771f1e22a47e1852f07b622ac4018807114e427c2f28517038a226c211805b000e32dc0ed876b03da21c43cf80d101921b6c36c86d7081e21ca23ac5a103ae24a436c879e800f00cc2e78517120a021453587d703b61dac05687e103da21c4003847501b51dfe2e781771f1e22a47e185310a5e18fc45688c51156200c43c8881100e29bc66b84f923ee076c0f680cd01a20fac43688bd125604b40e2819d03421dfa495c705207e1c0a494c5a103b21e7c3e792bc8eff0f6c537899d19ae076c0f680d101920fac437800a8edb01240764615972a0dfc3b28823044232f408f81771972))) (q (q (ReplayFast.packedGroup 6 0xc32a16c7570ea21b12a15c589208646dc3c6406d84be01b41a454298d6e0b5c0698e94a84f3e9c2b8542581860a7aa11c41520612d8e30d8b62a8431a7c14e541f846208d41624dab875a3432243c23706064022241c4830b2e121a6cacdab07560e9c6ca4dab9b560eb46c3541d8e6646c263ec67b18f9506e0b38390a1f315e487c541986aa2cf257bc37115ed505e328824ca82b1a7c36554138c421b2aa08c55d0abe0d22a07c6190c521ce2a06d3f92391502e30c86290e6d50263b4876319394fb69f68b2d280f0da45775405868a0d340d9830ca807067c943540186e231c29ffc5590b7d4ff638793d8a7f719343278540a7f3186c31486caa50317ac9404c99a12632629fbc4d525714fd6328824ea7e70a4c1c953f18caa09329f7cd4f075634729f6c36b06e231fa9f5c2ef06654f2e3a393caa7d317bc2089030a7cf15fc2e2872523a94f967dc90aaa7c7090c16644a98aba12a29f0c3ab23e548f6229923d08a14f7e0fc80f7099d4f762088108a7b7018c04f51d589ce0fa48ea85f8a7b3195439c53d78996133c20885149faf17c43bd8fd707254f5603e9226a36346c486053738c9a4dca8d8c58b23614f4e118832ea7a31c9429845398b1614e29e7c6ad0e2e1e6a9e6c2d515e94f2e0cf911ca24344841e7508f8b1e140484753c98e2e0cda9e3c2db05aa317a9e2c78b24bf166492f53c38eae105c7e853c18e421acc3c353bfa3e216848be53bd8c0e3cc29ddc6071ec136fe6df87210e3e35ba6dfcd730e4a36fa9dccf551e460ddc7a753b787c614842b853b58d6e1c029d9c5c50bed4ec62f8851f0bbe1dbc7c353af81be039401453ada05e191498653ab85fe4ea2844c61921114ea60d4816aa74f06b403853a5846e08cc1a553a39e5e3ce42958ed0a6f310540384e5581324e2c9bc496188aa113c324901c92af145c2e5887492ab25844b180288117255c4aa8028811319e472a400181120004045528183ba4a02917c579245d4e861ce83a1152947be28191ee9257172c495539f8cf619e4574533184664cc2984c5c923a130162e88c04a1230774848515d8ba64572982c2a52609370e2708dc2a3af191c4144a6d86464c2243fc2a314d9215e2ba91d682c314740b047d38a3a1f4a28dc51b10fd118e1ef84628ff30f7c42b43dd87ba1fe283fc1d520fd4bc605b92f0a73b010c1234b558b0e2d5294dc3c1253508fe114823e8e231c4431486230dca1c4c3d951038bd2440a3c6c5890f1928ce1968a32a257162c895539b8ed60e7c8f8539985de0df414782c8a6ef15e484547a38db6472c3d1527382fa49ca426c379109a212c83b88f126ed4e5e40c81fca1371334265841921354e562fb84f3115a231438250318a3e40c2258c4db081212c29c9c4c10dc94e467f185eb0ed242340ee854d10e143d63aa90f4a71f019421d841ca6db13bc243936d2545422e8c385a121154e360f185f30eea17842df52738b8615d4939530388b64c0a9c0c3e107c6189430e858b27014e2614d839293cb4e244f0871f13c94e2e312861d0d054e263928721144d46061f083e523014e1e2c485d721714e161f083e50bb2142c24f538387c20f8c312861d0b1e14349c0c68308994dfe79e826d1e214df61f0862f0c3a163429d90b9031a1ce23c0c7810b7d48be38f922e9eef3ddc79e86ef1ef14dee37184cea6d319e449e489f8db62752135c26b26d2227c776827b1cc14de61f083e30b26114a971d2e31e3d4dde0ee937587561e842a981fa870b0e142df5373a5ea0b1a9b8c5f10a420f8c8c4c75523114dbe3ba85bea6db220c456536b87c20f8c04c8593089d4da61358e671dea09a478453678b864b449515189835e15c2605c1b706990426084846d0991223e20485d30b0a0fa40bb852f2312223c4438c0aa45f17349178530a37b13c48de478d8bae14ea3c3c7870b321e328b6c8af214245b29b2c5fd214e07f29b1c5990b4243429b0c3370c9a0cbc3878736917b37ec9a180b7117a4d426fdce0d1bf63822202c04b0c9e10129afcca30e3e329a4e6c9cd139e18ca673c6670c96339a9aec32707214d6e14b8299001e4d3a9acc29b07294d5e11b823507294d5605b88bc913b1aac319422b8456227204dc063013537ee1518dfaa6a7004c07953519c6238341588dfa942f012450b534f8c32092a9a6c0b7052d4d2e32593498092092a9a3c14b04494d16333825ca687379c9a0cdfb055e383299fc7d910694cf632593398086092a98ec08510431f6c410530d8c421b3a983c667205d46e61d58d8084c7018c1314dff8d220a426facdff059e37d2854cdff261a0b3c6ed4dff9bfe4ca2701c66b04b937fe1eb8e0c9bfb060c8dc4df787562db24cdc5f10be6266c611931d1a2137d698693391c0638326f0cb6d177223545d445af8b6216bc8544dd99bb20a2c13f8dfc9bb337841408dd89bb737d413c826704fe376a6fad3071bee09b41428df5263e37626edd3071bfe4c7c6ed533b80c6097a701c26d1c054ce67068285050e377c716931f80c6199c12f530da61a0f54994530d8b6216bc986839105f24c7c71053378242015c041533597de31c463a889118c54cce08f8220a663097c00e863284b7096c1a550a58baa1da4852531780b24c5a997c063265b19ac12f532b867e0952057c0af0521096602c8258a653) (ReplayFast.packedGroup 6 0x93a867d0cf0389558634f86ccaa4b0f941f084a6890f0c142434eb58ec61e2a73fce7f025a3ad23d2c5250a460c2a3d1c7a50a9e1e8a9b1c4f32a493e962c0819f075a1d348e893630b363e92aafc74d1f49557600e802307c6045426451b5910e3f8c07e81ff03fa15448da53d18afe4f42a4dcb2306aa2cd24ccc57f133132a638b8ca8a77f4d8c0cf857f0e8e4efca4d555b833607429eec50327b95566276952a99d3164c67481d0aaaf11a40625505aa0a1cac31987312a094aae29092aaa5534aa4197555589f217faaa9c4f309f22a92aa8c6790dfd553e25384a308ca144aaa6cf6f1e4a0a9c79c53a986064ea29e9c23727a5552e0488fc6aa93119426555478d921e6a9e8c5c327a148e625184a50a6e48e2aa2cfb90f15550e2e1852ca9eb0e74a7a55418ed254fe35a878aa20f17bc883524589c603f44438fe30b42167492243fb87f614ea920c0fd248154e6051868904d548fea9c84e3247d54ee07e953aa86b0b5ca1a51e580fa4792a9ec46509f654cc25291f58daa47d2a9dd23f2a73154425b553785ae1c12879d0f30ebd54d638f875eaa67119427d9262aa63138c2e285f9114e3f8c443952ea1b718cc35190daaa5f116ca96c0fd24894af640b8fe31116229c95e552b8cf6544aa70c37106be322a0b5c30302d53c462e494e10bf13c1673c8f0504d23c42a94d12d0f85549e33c9394a4e317249389310aa4b13846d755238aca06b486b4417882e15c21bfc37f1f1d54864ca8682aa3f1d7c19181eeaa3b031c0f5551b9f0e03ca305c60b05e9546686085410b163ff2a8bc4f309da36b2a8ac64f2039544e1689434aa230d7c643550f82ce54360268196aa1713cc2ff499991a2266446c55098bea1f0a8bbc67922ed49be0b690b2a36f14ec8db90c0a487102497e88a7110e490a42fd26f10bd52d62f080e90d9252d2a83c04d048d541690495039f361e6aa80c365293d53fe1ac8d82a757060c9d554fd8b26062c02954fba28643024ccd09f216e2662a7cc1af0eaa0f0ca7b92690be21dd428f85df0b1a4dc42b890270cd2107426085bea9ef08dc119834ea9eb0e8468054f39f26429c45a54f1a5d61c0aa77c733208553b638b9042a9d71ca492654e984de4c5aa73c0f71f65539633d82db0e05538e11b82350719442e399910aa83b177ca0e4ca98ebe1d1c65454e19152537e4038764a9bb335c81354db8c9e193485c54d982da1d92a6bc04703252236446881b03f15356880878aa0f713fc83d54d38e2e14faa68c3a721a1533e9598822a99b18843664dc589e613846e254cb91e65326440875ea98f23a485b94a6a98b18b436654c387f61282a60c71f2309434e28483f10941016e869805b11e11cb63969208a1a3171c868406180c200a28acc3cf22b207c2120c031048126664cc91f0a75707949d554bf87961f02a5ec5d301ae07c29a7c049016e0ae49a7829a9fcb3f940fe484d83ba2132a5dc5cd29731c7c85547d182be1f42a5bc73507f21502a5ac46509fe1292a59c861079d0e5614983948fa31f4442154b185a60f3aa43c79d290d52be06781f0a95b1b54a385121873a4482a55c6b50f0d52a684380ee80a70fdc7fb90872526014a40cc81903f54f1635985d501a213c40f8880b101e220c47593c4a19b134c866501f8302407c17b549b914e526c7d254a78afe526287cc5cd21f152961f8858b2066023c22754a382da1852890c76922421e229cbc2df01fa4e5aa50c39d19dd527e1b78b08a93b0fe49c3549b8b3617ea936c73b0b7216a493683f90c9a127aa4cc5c70bf5525e3729268a09714ec82590c0a92b17443c5859d08fd524e88081f0a92317d43e0527b81fa116c93d81f0a91f0b7c51a548da4ee503c372548b97020b645225489a02215c2a43c3cb0f7d52161e587c4a8ff15e4392947ea43b034490e915ca9072e94a40c177161151fe0ea88eea8fb17d43e251b98e4a33f2464c7f5119135d61d691b8995335d41b48ca8a8f719ec33c8c9e8b970fa42e554799b120d7464f5477951251ae1aa8a968b9715e42e5852ca84706b4a114af9a8d62be46bf519d8eae4672a3ac2d918e151ce7fb81d0a8e31d541e19268887717c40d78755206210ec7e3546fa066114aa36c5d1160551ae1888af90e4a3752a2fc7170d5a3eaa309c4110a02163c309844d0ca6517c3cd50f18af243c2a34c74703ba0eac3b591f111e223cc42588810ebe0c5c1bc53b585aa4ed28a8c4e922a151867fe94610801519e35484708237046c75b54658e421c7c67c50438b12410aa31c58f08221404227503387c640caa30c64f058d50ae2c490872855184e28084110b1e184c847545f8c9e1914226545d8ce6423aa2dc6b709093f967f28136a8b3152c43a54578a0a335a7d6c0f71f5951566af91a51ae9514e3228680a0c308ac02c9060a8a31d4c3d9544f8e5e4302a26c7cf10594efe7f1909f277d3ebe2818fae912b222c44a544b873a3472a24c04927e149de30b9276909f213c85554478c3a18bc39c54138c2e504aa22c6250c5e1d649db47818c5e18ac1f28780a88718743128680a8832654340543f8c4a097a9bdc62507c618ac1f2937aa87b187c3138682a87702cc0308114a48f0144923495788b6255c47854398c3218843415437809a0932a1ac6b70e0950ce2258688a86301349fa542f82ce)) (q (ReplayFast.packedGroup 6 0x1d1c2ce8597081d12ce22d84b28aa7075440c83cf0aa6216442d909f100e44d43d052098ee24822581c5d5160557f62e480cf05a657baafdc1770a5d068602b81a1038954be38f8cd4910b22143c5546da97a1684a3647ef83c616fa09ac0d12a5e1fbc09a4053831e014aafcc5cf02ee07b21d7c7cb10a60eba8f4c4df23d1489e913816d038a1d740e055f78bbe16faafac7cb0fd60412af9c0731f8d57be30785fca4f7075406884d924f55296a97880492c314444b050d3abde16ec2d5850920ca434cada81650f4e0384a529118abe315ac22755ef8b7616ac28483f301ce128222fc5e10d92117aaf6c5e119a1423e3da908f0dcd548632a838d06524012a1bc64b2a413f9e32a94369e0b08dc1198344914b078c3bd83c50725183680a88311fce18344524eebabda3bac13b8f04abdb08e41418f04a8a309747019450abd717741f8849eabd33fac34f80f5053922ee33d88baabcf04840e255e58a2242fc28955e3816a03baa66cc5b2999578611b8235072d577e291830cabbb11fc375842ca78f4f1c65c82d105ae2992a66d4cd1869576e05f811898b71c843928c5aa9eb53d4608839b18253fce3448f4681bb3fcc06e54cd8e3e30c28c4c5f123113f660d68fd89e1709d478554658c2e5332482d40b23c119064828a7c8483190412051b9a8ca46e46a455d99a2630541d38d02aa4706a4a9149058e3e241265eccbd2baf3e4457a821b22513e461b88c5e94df29bc7c88f5f0dd63d82537cf631ed21bdc7b6487fabae29bc43f8f14abaf3bcc78082a71ddd462e0f691090192118a87cc71f2356462c87c55d5a1623532a65c74729964f82ae9c31706423bdaae8c091012e4fce014902727e545362e7914cab9f139495344b78db612dc90d553f8e8e568a95cc5d52a7d3ee67dc92b8a56b05d495a4fa18ed23e82872c57f21c9217e42f83cea3bf477c31955cd89fa5522ae5c06f04bd213e3b4884ea39f15fc8e7939a9b7736ec9ba88a6a5434a843d955c99fee46daae3c0e301d600a2ae2c59b0eaa4c2c1a7529187b64a42ae1d3fb0a82430424d858b246557063d886e6ab7f11bc35585bd0189227629085230b6616d444e40af8d2202baadec2a10d9d56ee15082e4ab73164c8ce4f518c96413218dc2bb26790c6618c8ec71e060c7477b431986323b5c18d8ede86330c9418c8f508303057c0c055b78e0e0bda11fc033047e021212cc33d04b124ae0db859b0b7a082244ac593206600a4048844e896724ac44a84b28cdb0be484a83490cda405aa97c8871fc60754a9755b58132164c2ee83f120ca1424a7e844f030a40cc07091ea82ff057c0bf55b38826114aad8c32b1f0956be00c801f023120860b281e8847f208411f49938b924c4440388a90bf917462e88992a4a307542bf85c924a13c462bf8f10ab5b347467d90931a9956ae2bf91d2a6cb07549b2499388b6135435989930bf956a627780d32b4f481c307d2dd026d12fe3bd910708ca158c25284bf24d1096680a883d04b2183c17b47dd8fba0faaad2cfbb231d568e2bf86790bee41c6838875eaad3010c325824ca1db0fa479d44b7a1da12da100c1dd034e0e9c10051c38ba203448e18822a86f0cb4a1b52fb80ae00b40908084845718e411583eb10ce209a8edc0bd053d2266899817d1132203c0f542b5856a55a20dad1db25f606d410441c18b0a15440e08432a247163489140538b16014a995c26d2655561eac38cb4ab431a9c14e559f9ea20c4c78150a1a61e42849cd559da25a087aacdc887213e12d2a76c5d5100e23848c794ed2155566640288df231e46aca76c16d29d9565e7c795959f7246aaac9c69f0d360e4aac8c4c70996106408a558f8da6005c12f52f78152036a15ac2b525ee0abc75142b5856a0ac474755699e0255a497b556da0be471aa96c6a70531495e4438fe32a59413e27d904ea40f171427785fca263179c2e29256a0df41bc9cd47a782ca06422cdc7550f6512d625b84b50a9e481a25cc4e3254e229c2cd956c83ff07fc0fe85510aa6167c2d084b921da1e9a446c45b09b203f42e980d103aa07e44468813102e21ec3f991308c6f00b431b847d08520faaac6c2bb27e923be0ed88ee87430e840d381d51031410634f9040ab170cdcac4cfed0a7d561e1ae8c5ea14f468c85394a6a5534aa419955858b9217eaac1c36918bd560638f9078aaff05b4abec1c3244d01b61a286230ea201b2a9dc1b906914f7e0bb88dca57b07741ce81fca2d3066c2b693de9b7707743b591690bfd368e6d183ab073a36ea6d1cd9b074a368a953c8871fc654ea16cc2d9254d151640b92bd1116151425b556d8bfa17fc2cb956caaf7171c2fe557991522384abbc5c72a814ea60f293a8aa8715d4aa1524d8ea24932495c577125550963549424a1d3160c87452c98a3e4b22907c025241d43f62c190fca3cf15dc8f3525d8b064972447c4d7111d4f962e393e5293155d6194870f0e7d55ce16e867d027210cc07b9235880e153c91a84cea6eb077484f8fe30ed64dd2ab8c66b20b9557e0d3955eaadb1524446459b8b3617f2446c0fd111a12d291fc0fd09c655b42fe8399114e1ecc7f188870daa48faa59d4b3116546d627191b4aadf13d497e556d89c617f48da88a6837706ec8e3556b8caa1cfaab4c2b31d11559e45385fcaacb429c2fe5563809a) (q (ReplayFast.packedGroup 6 0x42e439981911b760d445168977841e25da7b9c35913e536ee1cf836520de0b7c48443518a420f8c3da918913c60d444f94991945a592469f498f89b626dc4df83e1132236ec45a85c91152201c859816d1ee6263c2c59650931f3dcc3c181db0b9222d4454880703e2473c53e836f131d3dce2e488b51152201c859816d11c2270c0ed83e10b16419429f8717235624748ae8a1e9b7715fc4b189010b161384aaa90a1115225a44708dbb12ce30142e390ab0e2e42fc4af4dbb87c20054290802707c6008c00e85df0a7642e43998359032246240454991936e136c4df8015004e008c00e85c31322240427091cf0bfa25a445488e12972259c3b78dbb06b2022a6ddc755137e170c91f894919a3496c90f49918b8614841f181db116a473ca6088a9100e45ec0f88359131e23fc48f8dc5121d263e06383590a420f8c27192dd01a22644714898f19a234fc6e2893e99a30f841f28dbb19a138a629083e3145e25146e2c593231136ee2f089ce93230f841f289f513de57b44c84a13a56645ea46cc5d5231e203c47590aa8dbf596c85c44db937e26dc71484db0bbe0f84509858d21c242e438b86df0afe138446c83591b7619e44f696532142286a6ddc3590ebe0d943a389e72ca6275a46cc015004e008c00e88d111b2427c85b939b116a25a44a9965306a2022a36fce2909b6284c87089b70dbe0d944f14a13936e1b7c71484db139626fc2bf84e10bfe22a44038a1302da0dbc49085c92165284e1b785df07c2150439983651265136e36f84db1426143ca2189bb07c219e47b989bd07d2270a26dc6df0f8626dc36f8e290bc2136c5128dc51b7617cc50a867907c200541f28027004600743b792ab12aa074c45a85c91152201c0f89243244136ee512837512e60e746dd8a290be2582a26dc9bb0dbe26dc71484db26d2170c9cb85e107c20f9433c924322ce129a921c6ad0d92490c9ca53978bc20f8400a83e50046144cb2353698dbe259275ec0fd1d79136e71489b70dbe272c2e781db0bc226fc26d9367018e549435686c92a4e490e16a898ea263138495188ab10f222a443d85c30afa102422d83e92bba490a714c7c50dbf510c4db89bf07c2005401391312cae1ed49cb85270f1a4e1c0c8832d0622597c1b781db07c24da44a28eff1eb638a42ea803d0c860db458286df07dd4e5e3da94430c5e187439b836f127a4da44a0894509ba4e5ab2fc36f124159761f08015004e1e349c3965b8e660642b2bc62f0c3a1ed4b1c87372cad2c163b485e708b62c12b2bc3e30a4216448c4965706b227b2b2bc4dd0cf2595c9cb89c2acaf1ed44e753978e3e3dee3038f7aa26318ac31286e1288626dc4df965b12ee1b6cb2b821906de4da47b44977a26225dc1ce836f272e251c10c891eacb726dc31586250dc2510c4df965b0426595ab2dca1b0cf226fc26e94432cb3181c7af56578db6595c26e86790c0e3de2b2bc39f122a0b7c83756558bba4df2b29c52107c616348c456518bbe14eab27c17721f159363c68a33270d592e2fa822292570f1c495517f8f1223848bf564987c200541f280230bb2141c3df96478942127c36480ecac8b033c968539987ae4e628eac57523a9590e4a2807d1431574e45393f6ab3f574cacf513183ba076c4a4454389c22884517964312d2076c8988c050a863ee23efc7690baa208c8c7878b006a02ac06d87df1bfd590e3b58769145d59063ba963cac7f163429d563d8be6078c955563ba4b651c2a97c57f2a5d58e62eb937cac171dbcb05561f8b1a587a9dbc5f3036e4eda8bcc57d22f158de30785f8ac6b1f2c42956338bbe42e2b18c15301e158be3aa87c284830c841205261915e05d493055758caa55d2b16c691260958ae65a962989f24b72349c40908161a4aa9ac5770cf254d2902c0c7059147068e08adf00fa31a28e0c07b00fe2c42745d1c10e3e4812743ce8b04ce3a1a904c5f50f7944fe8aa913e9dd339641378ee88e231c441855099a13e201c89a909887e7115422883f32065472e20484dd0db6472c900472b8e564822426c76b1099589e2dd849eac4b1d441828348ac471ab4910560fac1e481ab10c0d1240e3eec0f5561f831a14fa8a3c3b9228d58762fd85492119516627294588f47427c44386db09ca1e8a09ac4d9026951661d281fea45b1d8c3a384d708b6486c36d945924592c165828c04a8b35164478561b873e41ba0ffc6db096a03f40ff50a3808e428c0c9561982ee440a217c5cf0b0a10bcafd521588121b6c07e9215250d585e0ea94a5a94a4422b0ad293133955b638b80aca45701f4915501ba03655b2b07cfbb22b93e367c6960f10250e3e1c78396ab631c3cad8521980824862b09c3bd069907e60fc88a70a9217e2b08c5090949583e403915cac1b123c941560b8046009c0f492aaac1307548c353dfa5b247fc123516f8b9e4f7a66ec5d324f5336666c84db22dd336666e84d519b1581e3249232ac0b163485c5601867a095212cc15f04b12f862ee91fe947b005c0764a31ac022f82069ca3d01a6035c5184a3d947a033c560560388fa14ac5ac560181a629f2affc2a10da1547615080f0a5bb17240ed8817819e4b442fe44b5903623e440b888b01fa1b6c25a52ad82da54728ffc051255920661138225035647fa3d0c1b10ae1165e3aa834c85b34b7416c440f8afe) (ReplayFast.packedGroup 6 0x1f044c2c5df2c81254e4a9963d0ec259044e795811385254e26a9491136e0f94290938d12a626f42bf89bf27ee229c44383591356445c07b930325362614498836b134926162c989ba92a7263426a89bf0bea17cc2f18987130a254ca2281ab2cbd254e94d8952930b270c45a88a91f8644cc4c2929b134926162f99445035626124c3c57f0be6281c4ad8a0b27ee22a47e1913313b64a6ca2281ab1277261c49d498d89aa17d41f28521271a1f024c2c9b712bf24c41ab89aa873f0e7c50a44d5a8fa1decb1e83e50a424e342ef84d512be287445a88a91f8644cc4ef929b13de0d744c244d58ef60f140f1862b0c4a135437292a0930f0d7c1b789ea89ab26fc2bf93f711661fd4453888709aa1dec1f28521271a17d407b930319921b54863921f0aba261c501895d13da0d7c7cc893d041624524c3c3e107c6261c0a48143089d261e2888975044d25de17c92a88a874e144bb854292e717b41f285210bb64dba0ffc4e503fd25c627284b492cb02647e34957850e0a0472b49558afa433444395d2929b227c75f492d814a26ca465c1d51386136c49847818cfa455a2a2c9b712a226ac7c984e12ac9150e1f083e50a1617642504513919622a21a8c2d71d1d07e62e481d509c603f42a292a703f106fe011801d0232445a052c951037e02942e489bf0afe13842fc88a7213e223c1a887b713a9136e2e4912486a30d440df85c9137e15fc27085f91152238440384db0a2646ac38f894106e2261a289c5c903b625148928a2689b726fc0df83510b9215fc27085f91152238426d8513180a25c449f45138a86251226dc5c90afe13842fc88a9100e076c26d89450a2607ba2a1c3711319144e2e4857f09c217e4455887912e6286433c81c322f1136e2ee85c90afe17e445488e103b61da4aa0878112ca1e2c49688ff0d5a03a4a924351937e06fc2e4857f09c217e4453909f111e22a4470895506a228bc2a191ab2caa136a1a8c955037e17244df80a50afe13842fc88a71fc614841f1835108e6595428985932312255c8d1820d1299255e4ab89f4930f2634a6089868a2726fc05281bf09c225541a882172caa17d4a2185131ebe19e450c94c114290d464aa81bf0b9226fc052857f09c217e445488e1100e17d410b851112ea076c1a8937d1322457450f94c11439264648e8c05122d0d462fa85e32ca616342e481db07c207bc0b6853f06a21c5c3a591852b4628624bac59307c20f8c6dd4955814a1edc0df89bf0b9215fc27085f9114e427c4ea888f8ed648423c0c8af12ea22a20dfc9cb014a0dd400a8027004600740df821b111e2554b2e87b90bae17b4290802700461e02447c0a5037e223c4c887bb144d26464c880a5043617b41ba8521004e008c2eb965d0f031e0410a81e8911f26fc0df888f13231ee4052488f8ed2076c1f0888f12931e349c3892182da1c5c46c488f8baa179c514921b245a23c450e85d912e906fe05289bf1322223c3b4871f037e24848d588df213e48443dc8946837f223c052964f19a21ee44b481bf234a08544a44cd1a2061ee44b4488f802a149c0138991032602944df8cd11c5225140bb8ee52706510c50c867909ba223c771850b143d3b964df891d09ca1ee472ac9bf0c5618943708a2f0db6181c7724e298f760292668c7bb12cd2c16315862f0c4a18744e64991843602924c7c71f144925de07486cc92eb17541f083e5100e23840f896230f1525ce0b6817720ca289a4b8c371130925962e4857f0bf222a4470880707c20f943b491c3104624fc3c580c70bba493a4b1c58b0dbf177c1f08015004e1b7c29d4957a98227c24a6c97112ea5954a60897292030f8449f893d128a2504269871f07d23dd209ac96314fa285403e81348f47250438f894489b728a438f8a2e873f1c7c50c435187c214ec29f85df0e2e46144fa40a589b626dc4df80150a42009c1f18023003a0d441cf87a309c2240404580a51242164c8c490a112d1029600a8027137e26dc26d8351073e1e8c011801d09c22404045857f07c617fc85088a7115225a47f188e10be21d540528949036e40c44aa85c32972259c3b78cd092030d744a647a3916a22a440387a322f6395449847a3938617240ed88b51152201c0f7816d07c2162c29d853f0bbe1c5c8c289ce873f136c1a8938313950d4626d89b7137e263c1a8839f03b61e8c48c858f12ae24041b788fe92af179c48f96490ed64e6c4ab891692034dc41ac890e8f471e8c16f836f2c36250c516859326e23dca3d1c58f073e076c2e780150c56008c30e82df1bd20dbc3d1890112ca03445829159073627d24b2c35913dd240616f961b002a18ac011861d1c522c144c89371127d1e8e16f961b0f461ed44a347a385be586c3da8976873f259448084e50c5618746f4895f0f460e7c4b386cb0e3e1acc3038f7e873f13941cf47a389ca149c317861d0e6e0e7e3da8969073e1e8c36d88c1117625321a8c98f136e0d444b1896520de58e4b2f506f87c24e1c399895386ca254a1a8c98f09b626dc4df80150c56008c30e835114fa289416f961b145237a450e8b050f6a289a6f4c58f07c20f8c2838dbba7161132582c5d50f06076c23980d10d662c1407786cb1bd10d464db83510f8a0f843c693872c7205b438b88d906de25121a8c4db136e263c4df80150b160f842ef853b004e))))) (q (q (q (ReplayFast.packedGroup 6 0xf8403a8a0d14560d644f98545145a41fc1b28717014a587c4f14075937e06fc0458951004e24b40fb862f0046187400e96390e6e086408b8075141e282c489871f01fa181c2728ec080eb0864b1c807514fa2474a3f871f06b2242483f890f225a247a03ad6390b2201d41ac85d524f601e450e89ef0e3e4dc483f8d3e80f301d41ac862f0c3a58e439b859109ca37a4a21807926e21efa03cc9f113da1c7c46540758b2214841f1945905be28bc1d0918913e9009e0138217011604d403c8027013a25440df81f7137e008c00e811703f228ac48c89e301fa01d20fcc8b5114e07e4135891d22362422135c1d5116a229c2bf9531248a26941bf9115143e595451341f9945e279c48f9245222904d609a808b00f206fc4a881d5160a42c44ea4135925a020c04e89f300f222240df40838c5618bc312861d076a4cc484a4079804e085c4a88079116a229c7f185c9125a1dec01381bf03aa022c0fb89bf0046007408b8083026a0dfc0fc8a7d06aa594c48741f9916a229c7f185c903aa03f491f928700ea1d540d389f4826b242491f92870eaa069c4eb4083916a22ac44088a911c2229c7f185c90afe1dec0ea912d010607e4a98923f250e49143a181a713ea27bc87996550e3e27c2041c90f06ba240a03cc09d139501d61888721288e3aea013c09d12a2022c49680150c5e009c03a819300f225dc041897f0f4502964c78a2a810718bc00a8027032601e44bb89970c3a1cdc041892506ba437c49a4083930e254c1cf4079932e279403c8083144a289c4f085c924c1020e4a9836b13c501e64a1894106fe24ca03ac09d037e07dc110938b07c20f8c03a858b2702055c2294075925a04d41dc879d023e02740df89510796022c05289bf04d6264421787551396138445a88ab10f2229c2bf81d50bce0f643ad8075034e0d7c1ae95ab127a23ec08080ff081210b4219889b0066020c28e906680eb221c7f185e707b227b44fa893511fa1024219819f21a2226c72d807900ea0ec428e80ff2c6912d60b787ca885f2544045892d13221d0c4e5857f20e222d21cfc35f13e509ae33c89ba826b027449b40ad84d626ca04ec21d0c5e022c30e80ad07c21cdc3c6816d2c721c5c0df81f7137e18ac0118625003a045c3dc86e1013a241c07e84e51299027631586250dc225440df801d03ee008c08b81d5011626fc00a84d1026a141c04e839f122a247c2c1867909aa1d1ca64439f81fa10bc1cf86db2c86394a217ca1b128e160c26f439f81fa12dc25a8551250d04d62688951037e075404589bf026a067c1cf92872c2e206c50f8815144223e4901439f8bce247448b891f0baa48b209ac1d511fe529449f40ad87c24e1c0458135270602b43dc821b12bd02b64df81bf12a204d41cf871f003a07dc0119383022e18ac31287b904361b84217891f015a251a217c71f085e586447f442f81fa1b6c762439fa7060f849c381d514fa13943dc821b1452250425a9402826b06fc0458951137e086c1f09387026a24f41cf8a15015a087448a413587c24e1c09a842f16aa19e426e893b143a25040cf8543245629f22a1c62b0c3a150a49dc71f128a05dc26f821d1239232e33c8f7a885f510c33c88ca826b0f849c38b55085e04d4269801507c24e1c013819307d23edc77080d1043a05dc47f442f88e604d438f821d085d04d64a0821d026924de04587bc902b1b6c51044df89be2052465c4dd1ef512e67dd94bc8117022c25c87b513951516896965313c651fc51244b98c56189437088cb011612e449681bf137e151436d8a2d0c0e26fc0df892d0972022c465862b0c4a1b842a286db145a25a40fb8015004e227ca218a1b09ba19e449b82192cba251c0c98a2902ee3b8a49bc1bf03ee26fc011801d022e3af448f454583ee24dc51686070a8a227c50d49378e8e0e94a2c8c0d11ee41dc0fb87c30c0e25cc2a281d322fa227c49e82191229232e04584b9037e07dc4df862b0c4a28343da8a110dc21b6c30385451406227e9c18975043d151620f84dd0cf2510c7bc408b897224b40df81f7137e17d42bf964b0f8613842ff88a91f86022c4ad854513d60d744c14545a25a594c4ed91331415022e49684b90bea1f0c00a8027004600741ac85452c76022a2a2c1bf097217d44df87c30b921514b1d892c8dbf033c09b44b98f76272c3158625125a1edc37081bf137e15fc36f8931042e13842ff88a71fc6221c465891f113e12e2465c4e12482241a36fc57f0f6e06f40cf88cb0dbe258c49b958506d6229c443909f1276279c84e835f13ed24ee44891cb13da42744ee4937a886179c977896912ba1b6c3a3840909aa39142aa48cb92a206f42bf95851152201c4654889935622444ea41bf814a06fc44489fd19a224dc4b6836f042a27ea444c88912da008c00e893b19aa445a217c945123a259c5138a1f1432590c26c840907d210ba4afc015004e064c4df8945123a259c51384e502ee395249dc96d19a2257c10a893a99ab084c08c4cd192da083c444c1bf1395135644488f3239506fe4b684d5041a06fa664d0b9065a14ea503c327065215024efc1910a8126ce15a8c5e932318ac31294970f7925fe4c3871f06be27d20dfc92d126208440df835f06e225fa4c6c3e1002a009c0c894470a7d261e1af89f092a705dc66a44d592da24b42fa84d512a6) (ReplayFast.packedGroup 6 0x382a31fc6951bba1a542b285570c7e07446f980c70b4a0f9c2d984a70a3e38bc0e196028c7f1a5449f80c705920c9c717863f0072381c055847d0d22387438389530fc6036c4adc11f12a1254e1ed864b1c0e08b44ad493f8c9615942ab824b18be01340e8893f12a6257e1398ce71bdd254e28f852b03862c0249fc0c70b4a0f9c2d984a70a3e378c49f8dd6800b1a541f380c70c96381c2d9851f0b4a0b3c1528005094e254c6f1847d240a092c670804d0a56375a4a9c0c71c0e0a9416782c9050a317a002c69512a600141938df2800b1a54118893d1c0e0a944ae8ddd025a00e405583111c66387499283870e0e20d470088410fb2199c0029453083e02124aec2851bb9254e295816d0aae15940e8851f1bba24b41428aec8d2b381c118933d0542254c49e869512ba11e4a198e2692bb02ac810886510624c94719469592a618fc1ed895d08f24cf41508e07015608b44af8695264a20d46f98e27064e112c70e94530e0e196445b495f846224f4719495d92a64cf401c8e07015608c449e82a10c7e0f6c325822d1be638cc19386951c3a0a44383883512b73fc445b83eb0cb24b324a9d33d018e0b240aa895187ae0baa4a6c51f0ac2155c22984550922491a4a2c51f0a4a54324a1c41f0ffd25063c187c4927b198449e493f8a5611f4670422b885208aa36fc5230a3e1b7a49ec5230a42191494a493ba5be097a49bc6070f8924d602b8127010924ce28f8525008224c2129c05d04a5018601f85210a4a02cc03049318396064a496cdf303863772492c55727fd247e2579323105a1fb4082491d9e6a3a3c1568f1492330a841744917848a0cc248ac47d1c7d11ee23d8e40921f09141654909803a008c08a49078bde158426185be920729b476383211dbd1b7e323873c870f1a5498b900305210e161c383848c3b059c0c9450585be29fa26fc8310c1a412478942d983c64a320fec02703fa137c4de84fd07c20f942ec84a107c6131c7e782d90bde148400e813f14461eac2df44df85b207f43da89cf0d66187431584730d9607f40138015004618944a889150a0a140448380ef13761a0406886791d590b6601381fd07c60f9431586250dc6181c26341fd93960b6401386df01ee043c4b68903004e0b6436f810f12da03dc4e584df136e0f941f1895103aa22d40a488a7115a131c4ba8fe3118a1b544dd81fd09e619e41e687028dbf0b6426f89b713960f9401383e30992134426786d523de26ec25b88ad118a245a26fc2d91396009c1f284df12da1b7c28191ef26d603dc481c9310b02067c8e989508dbf0b64312862b004e0f941f186df0dc6227c0a484c68dbf272c4dd84f309be25b416c802707ca0f8c36f84ff0992254407b9251033e085c49846df93760b6401383e507c61edc36f84c70292133a36fc6d5139626f49d988ad118a13cc4e786b32aa1137e10882d985b2137c106893106e225f2317c2d70dbd137e312861d1396241c16c8903137612dc45688c51156200c43c888109f2009c1f283e30046007408a84df099e227c28a86d50f6e273c48486810cf21c0c317890f2caa24c2317c679139e18bc30e89c30e6e1c7c8f381271d8524264e58907096e0f8c01383e5003a008c08a84cf0daa22b446284f92aa1240e483890905b2272c48384f9004e0f8498788b3115a1fd4462895112321edc4e7890301ee04dc06380d1137a13eca9991f509452466013862b0c4a1b8c44f953301ee3e5c4de4903804e0f941f184cf1f661b548de89bc85b3272c4db89510b920b644dd891906de24c216cc9cb120e13e44db930f115a2314481802707ca0f8c33c87030daa133c07b82d912f924664a88903120e009c00a802312ea13ec4de80ef12fa4e2c17580d10cf63a4a48bd4e512f9245601383e307ca131c312861d242626f448a93830d023f6c4dd4915937a254400a8023120e03bc27880d11d51243e2688587004e1acc4de84fb0bba458c4dd490985ba25f2481c9b705be241a480d4f52bb108ae019822a91ff13bc8e148fd805a4cda47dc57512a5165e0d7859691f315ecafd46438b8a475201ec643007902be15380ae91cf0aec811424184fe0902465c13d2875137e1f284de88671df4219489fa6f6009a444c2bf2695206e1618a168187030ca334815a302009a3d1c5e12a09184e2c191e48c133c1480445e78bb6184a2bec5df2471154627292408a8b17149b6454389e250d221dc18d087514760f38fd689bf557401344b78afa542a219c75129d510be2eb942a87df0e946ba403d807a0fba003c00723450fee27795a687b3174c1ec859f0b3a53548ae43d98ba60344242921d11061684473878a85b30b6445f43a183aa52ba1cfc03f24d50a063be924c84eb17741fd426b84d63ea414382851cc109ae136827504e6399a133c26b04ce09b413a8ef484d709ac13c82811e1109ae77382871dd907e612482470c32003c14e41bf9d0a0c5c74041359f06182412b40cd883e1072052c61b232502762e49364811702a4080906880eb173c066817b03d9009e045802728fa022c315862f0c4a18744e68075004e26da03ac1bf0116009c03a8079137e07dc04e862f0c3a1cdc10f8607113e150c1b78900813b06fc4a88359004e01d403c892d07c24e1c38b907f06de24d4b1d894680f307dc1114075837e022c4a88027125a)) (q (ReplayFast.packedGroup 6 0x250a4d9c7ad0f5225fc4af898303b6175449f87770ef21dbc3bd85b50b5217c459189db13b242bc6b789530b12250c0b6942f03de0d7c4078d5511d646ac60287171ad643aca4e81b3135718cc4d2d05f069d05d60ba911516a123be6df88ef230a35c2477c9a50af223ba4d2d1151b79264640788eb21fd261ea538d709307257c4bf85d5127e1ddc3b7877b0ec216a44c18d5f0e421e24474880d112e44cc6ce8987187e264488a8d9e93231dec6af820f06d62cfa4c3cd5f0baa0dac0ea8991167d260e3bd8cef12be25fc2ea87770ede1dec3b085a91306261c10687b9188a1c840ea878911d2203444b91331b4a26468a18866930f260c3bd836b0f722d124c1c761222925fe4c18ba512be25fc5b08bb493071dec5d4497f8f7224fc5d5497d83ba53424afc76f176e261c4af820d12fd257e3b7897d127e257c4c389911a5a07543bb876f0ef61d842d487a90f5a1ee44c181af069250bc43383471ba926463b78c510f7231724bec76f12fa30824c7c6490c8e42e24bec98712be1ddc3b7877b0b521eb44c78755035e0d24a1788670ede15fcac288a9100e07544be498f8efe1ddc3b7877b0ec216a40ea8765229a05b44338da7212236424c3c95f06d61dbc58d49839b5231748488d9292ff24fc3b78d2c92fb45346a449738b924b2a4b6c4f91535257e3b78cfc927f1dbc1b28cfd06ca24fc1ac8cec927f257c1e387550ef60d943b787770b525404107893f12cf219c67d8cef298233e24afc95f06ca2e924afc96d0baa259c19c83650ec2257c403884b11c23e84a5c878912e606f485988230fa3057c01a87d12b6d25ce2ea88e129720f2c1b7822329da2caa4afc96706ca527c45488b510b633ec10c895f079d25b63bd896986ca33ba4b3c77b06ca5284607495f85be29c24aec7210f0d254e3b787c492871624825493f835e2456a17834890cf163482548338baa1d842d4880711c207bc8ba878890630b145358cbe903b216c1e746958a4a577a23dc4fd08ca48348cc422f88f624547214005800a08bc34a8e328fc70cdc3ca9360800b1f8c002881d0f2a0cda40ec645066e1486291851f0e6d098623e8e22800b098411780051c0e15842b1881d054214843ff481d8f9e00147038c5f0576098432f47ff856638ba360c6c11c55148632885210496218c338426184c21f8e1178e2f06371bbc7194261800a381c979847311ce1484333831b0f9e08bc28f87951c0237746f98e331c6e04b401694e900b2209c41688670fb6408413047cf84da38043e7933b12b9148611a85230a421a7c32886328f9f199c1438e2a8cbb09c432e463f8cd6563a130c0851286388a11ec7e5108508be0028e070d4a08d42b18565047a098415091f90f9e18fc967829b0702005c0538df31bda38ac70e932d006a0a1c117815f1c020d2c02e865d067a26a4a26463f800a381c11e8261054216dc2da863f06520e44967463f800a381c13082b30c7d1f3e29185210cc2192c319463f9c5e18fc360c75d1c6d18fe11a893d1c55098611e80051c0e1a9411a85230a4209843358633048a195470190df259d098611e80051c0e1a9411a85230a42098431982450c96095c62f42618cc2095c11e8c5f000a381c15d865e84af09b41438e04847b00147038235059e031c36082a1066e0b3413086590cd6095c19780051c0e0c441c0863f047a37e231fc81d202a38049958e1e84af0b3c0028e07046a1a9419b863f0d82031c16682610cd6099c32c82a106224c4c6fc823d103a40546f682571c011b060028e070d4a08d4167832f066e4b3c17c88a30c7e01541578df88c7f148c290929e80ab099c62f4005818e0014152828f059e0c4402a8337058a37e411e881d106258b471782338d3219343ca86cc80ab01541948233051e38dc3608e230c7e1d7471546c18a3e491c3ff848f0882197e71786f91c5508ce1198e270df638ba23dc47908f508ce7138055046e001449e86fd1c55015602a8e1c800b015470e865f04660ca415280ab051e147c7008e331c6e09b43ae83871c56377400280451c45197e6fc82cf018e0a3c11982c50cbe0a9462f423380aa387418882330d820a940558e331bf24c9481e823c8d830ca471b423384660a3c29185210a3e1d749e48e2b0cce192c002889d0c66388c92386c11fd91c1e1628c5e8cbf0994700405580aa08e4177832e84c3148c290929680ab37e417782a5051e0b3c06385230a4215942ab823100aa09841998e330caa19ac319933b0d32074449682c915e91846103822284c30bbc2b18565069601547008261067a0a9414782cf018e0b2465a4261867a08c418885230a42194471986990c6619643e7882704c220cc98286110e0e0bda02ac2a501564c9441a87cd00aa3804136833d04ab197c12a47cf84da580202ac0ab054a4c9441b86d50fc6091412180550cce1a5202ac23101560a3c11685230a42147c319889d0d8254546f98e23006a057c1ed87cf00aa097a3f1c2a518be0a1c1428e2b267a3772383c15f1be508f601b827904791a563798e2a8c7f001434a863f1c16155c2b2864b0542092c02681d107ce031c2d9851f0b4a1c1c295892d158a033c06b8a7d25762d62383c64b049601346f9463f800a1a54325863f0e0e092c62f804d0fc614ac4af8dd68fc7155c2b281d10a3e0dc458047078582) (ReplayFast.packedGroup 6 0x2bb67068e09054a379a48ec91d15da2c141528ea2960b3c8c576c2b3054e3a32573c01f002203ca546c51f2bed2a2e6638ccb172e33148b58c0283e705f48998fbf03e528be00c800d032d28b60be85cf14573f048994a298b1a2892241c4e907d2120a513d48319f128962ef91272c2a58ca510c5df0a81287e1528ecf062e3b5250eca1d1d9a0c5478c4a1d86460c5c7644a1bac2a42e250cc16903d1285e00881692075285682f899504cd284600f801101d9283e9ba8804941b468414e4a0b8aca158c1a449fd8f6e2ee244cc0cf113127ee1678133024e39fa4fbc61723f527d64d588a893e70ee434188290ea649a24f8c3bd0b2d27be03992da93db19f48b049eb89f24a947c4460f89f2183c7c446398c720d124f3d09528e20be431cc66b0c71262e2da859a931313e43824897a0be4cea427c6791959204e3ba86978bc2551a32dc5bb03ca40b4253463984ba097c3aa953a8bd7186c126452d9df214b4190831f1eae411c76c452d9df20c4c7a542f383b6213a178c1ad2a95080636485e12a9d077613f82851de9016e02d8bee82f705f4298405f8b8e3014276925880b73194631878303ee0bc45c7805b0baa26244c583a700be32bc0ee88dd15de06340bd41dd874e05b40bdc0070e2e468c409884b27d63e8202fc74b0baa0e9c0ee8769034e17ac28b85790e3e43e48d5917f109e05ec0b888df11d20bcc7f188492502226c44b820106f61a5c058805f0cb614b431c91ae85e3429c631405b80b627ac4f3405b80b6320463b8bf118f2077417890b119050bc663b83590f7231ea02dc9ef05e232145fa8b8706b232542ea87210f72502402d8c9c85e30bc45c28bf30baa43fc46f909f27c2324c3dc8365190d0bc68498b6921261c8417881db0baa30244278c0107361ee45fb49e793ce31fa4f5c9eb13da27be1aa8c9093db15fc39093e506aa32124f5cbf1190231e48538c7693cf323c6588c9917f927962ee927493c723849e08cee906713c4359883293c31ba416349dd89da45924edc5c9295e52c4afe81d301ee46ca3c2c52b0f0927660b6955a93af1dec1cb48698cf213dc38146bb8c7a261c43486ba93ab17248b88f8e8c3b065430e8330939f0a6c94e829903ce16fa4e6c36d1709271e7c3905693870a6428e829a937f177ca27454f8e86153c8dd49ab8baa46fa16cc3c505b1264619493f0930f18f401c83ea823302f408c498393063f7c57349839fbe54424bfc2c11fd918ee31d82831f05257e30b930c84ef09dc4af49678bc212924afc02d20c125262ee910682d7409c7d3816a925f192c341488589f2297a419c59f0b42221424247a983b64f123bbc735218108f62b9904b132d05d611e89a112ce08f40ba897f12be260c3bb87b9138d1dde95a892e847b25fc11e877712be260c2ea8991221d1dde0ba87b9047a259c4af89ab130508f611e81750f72259c4c1895f12fe17543bb87a910662cac2bf871f2b2a2ca2419c1db115e22a440384db19f11ea6596964f1af91dde0ba87b919f616a44b3823d02ea25fc4af898303b617543bb8833115e1ea445488ab0b16201c470887903de42ac108816d151613ccabe483392ce05d41088a368eef076c2ea85a9106613e42b9858b0bf222a4455880711c221e40f790ab161205b49ea8cf2847b259c584877702ea25fc4af8983043a252408f81db0baa1d840cf89bf12fa16044c388af23a6229c4548849100e23840f781f12a8242ac3ef817302de02a41be80db047a56da4dfc21d19f525260ed85d50ec216a461985872c9e261c83c94a7186230b438b88a9115642fc4038879185607bc48ac4f32afd1dde2d4876f0eee257c4bf8967122a17546078b09073223748b7914902da33ec4a18cf8922b26fc3aa87770ef616a43b7895f12fe260c0ed8967161207f48578cf90442250c4a484ad122a013c7d349bf92ce4b1a4dec1db0baa524c8d549bb8b1243aa4dbd26b001a3fe24d9c00d242d26ae5b08b1892cf257c4bf898312ce05d2419c4f91065261e2768fb91809259e3b08987222a261c4b382170b521ee43bb876f1356219c39d927d14fa13c427b84e51b9e37244d98dd2930f259c10b87b9041a261c54784f109ee13946bc8d771af626ce3d59532930f16d427984f909c229545458a8d214e164c2089189150920ce2ea85fd106622a24b3c5a90f721dbc3bb820d130e26cc3bd89b71e2205b44b349b78f7233ea4d9c7770ede16a44d588670e7649f45b08d46935717540b68991231d261e0ed85d50b5226ac0b681cd231e26444c349ab90ce1cec4d58c33299a46124d5cc5b1dbe05f45b08c58930f1d84619930f20f222a441994cc927f55dc60287de91df15d48c347a99066333a256c00f23f90d3e80d834e82eb1dbc3bd897f12be260c0ed85d5127e1ddc3bc85b50b5217c43d487ad02ea26cc4ed89d9095a219c2c6883302da50bc40988a903de261c407820f11d630a48d58c0523461c5c6b58d55293a06bc4d544ad93661eac0ed85d50ede16e43b08dbf0e7623bc8558f711c7238d446f8607043221c47b28a89095a13dc6b692631ad126ce2ea87770ede16a487f937711d220348c7816d10ce34a20bac97f12be260c0ed85d5127e1d844d989b702ea26440f749b7936625fc4af8983127e1ddc3b785a90baa43fc9bb88e9101a443c8c78b4f02da))) (q (q (ReplayFast.packedGroup 6 0x3a162eb851f0bda0fc4a7e850722a63e1c44a4e818c0e3a7a733d065255a454a730cc8502b9396e0c293a8903b0e74a76881c8f4b1e9420c902693cf0f0c4f34e578a16175c28f84650f4a515c0f28c852986409a6cec775072a36722f7c7770c65105e2f78757082d3956319872f07f25812729c1af069139163aa83c70b1a3502721c72f1f553906362910a85e71754179438f8d460e3c3194e399c7229f271fc717208938e6b0780689c6b062c13a49d7a04e00a414989d69c53409c3504defab5e3e7a42ccdef16350e8e1d18859079d387e90396212c1e387c454816d0b420f9c47094d30f11387e06892072c1e22a42cf887b1f15382682d86a080d701ac262811890b71a8c8ef43f787ee14fa419c0d110664f1242cc8592132216a702c5ab03a653ea701c51f29b640326f7c97319f937a626480269bcf449c7de4de387ea14fa670c6b319c1375e8328921217d375680586cc9a8f01a46a345e79f6220a42f3447b90261b2423284fd1baa11ec4b391d71f66232c8474dd590261b24a99873108f5374e3648d749b27364c1984dcf85f242b41a2941114160a5482f933084b70a54149863300521d5c12d49178e62245a6e4c295058d36ee0c48243065d134e8c68b0a8967102426984b294f7035c53d49ef89de27ba6d4c1fd0051369e02682cc95432a3c54c8c09154136968e88d008e9b1d347d14d9f92520d2a6ced19d0d891fc600f80ee8d2307541d286908aa70e942a9447b8bb211ea21ac4f10aee01fc33e83e925b61fc421a46918d22575a6c9d141065d364627e8740925315c482f95ca872b06e47d39027072914c649485309afb12ac0824d7b9fc64af26bcc67d08691b1e363931499330f1c64c4d778bb235d627e919890bf0e7442f4c99836e326488b4595804e4edc862859498171d541e38c0a92a71d541e389530f6535c61e281e3072d006600c81a9238d323616394490591322683182b4944f149c5134955991a32244aa8c8a99cf188c6734d4ba742295a6a0c1ab0be235041a64d499c4e38ac37b8e2e9a83350490f892b0b6a417c80b4d41878e06ac335930b04be082403785b72311346e0ac84a29a17076c49f876906f933e688087868e4f05f43934ce78c521b92087c10f20f533961be87df855a1f7a040c4dd0101289e0be8a2699c313b43804801900232b266fc1db03e120661e28818995f13dc26a8879195d33460fb821e995f161c03e9110995b34a4487c90f17652c5e3a88348921f2c5c656890f19a232bc69c8a7d03aa583a66dc1d503e1336695782c699ab1adc65f4cd1962e086c6a34ccf81a20fea288d3d70a210f6635984f107b1332e0db9117076e19b22dcc5b90b760e42663c8e1100e51b2662c3b913cd32ee06b945a9963076ca5e490f921e086c58b4c798de23cca63bc333227a0b2260ec5d52a81165e1ea85969383440495c490f88e620466a380691765151e9ba88a72aaa15242a3911c80d301a4694880186da31ba38ec5c910011a4606782d322b1196663b880086c316a42dc84a0813b076c2e4839d10220f3c1b081f10262048c04e4361900a201c7f188a92c3901a658b820d00d217246578a7d18f232bc53e8069162e30741b083bd20da0bbc78281db0b920a8445a88a7115222b4424880711c223140f880c7019232c43b48b6120f21e2c1be871d0e321ab41478cf9121e13e4348822d138207f46378dff117620d436a88b70b3619648654cb1983a1edc6a44caf842e2c5a1b0c8b5114e3f8c1b08d0a98f322d445488070ff632ea60ec069162e083460e916b1a951fee0ed94ae8b2f0f5c79641818ff606021b0d1a3183901a65d98d1b00d2165c1b04a2385ae57ba40bc0eb27c50d862fa88170f8a0d8494d8c1c86c30d8469449778e2e204a40bcd2906b2342a2cbc069162e165c69485f52a520d8667c836118dd165e69494f31a150ebe1d791f0810713e440b40699a722c5c1068c1d18f20ed478281af0b2e44b417c8475213a42548868a0b071a0d242d7905f0ea2085c0348977010605b40e58a7d0bea15fc93880c7019e32ec14a8633048a1b1c19886470ca6114caa7406994fa0ed417c838d227241742dd8069099e352c45a88a71fc6221c2a88d4080d301a4511459798f232bc67c821714fa1cec0ea83b50b9217d43de94710b2e19ac1eb88b51152201c6a4872103e23ce4096933b1ced32be65787b71a9532be0ea85c9042e29f427c85fd115222ac403888119f215fc3a3951f0cf631ba656c20d1839326617c877b2b8912d6270959a82e705cc25a4b17962e0dc46374c9387ae3b42642c0e122bd31e663c8d0a990752bc2d092b898f30d746374c7785be52ca3e8c1db1f4217548d5918f1046452c3e8415f82be407a3f7c2cd058a536ca0a4781856a01522c2d34d056902062c280810f011e962ec91068e2701ac2b085bf120e576a184c5f306160c243d287130fdd1c1e535870698bb099c1358043282d316e7818f39055e3a9262ccf3905463c92622c51f210e546a602cc051df930c6006801701e530362148276980b3c7c1518f3098070f8c1f284c7004d0bfe17f902497fb1dd4a964bf7816e0a725acc8ed04952d5666c8ce519be139c66d47cd8f9a214a5a8c4ad003e003c2ef90eb1442162c9414b4fa192570a595c02126a52ca69f78c1e960b3ce475282a51e49) (ReplayFast.packedGroup 6 0xe9676183a51d8a082c1b68a5f116a22cc43088a9100e06ac27c89da99170d1c4004c6f8eba3cca542c0cf14fd19b607885dd25910f0694182cc874b3b0c0d580b107963b1445a88a907822a141d2866d18de0f1c3aa94f71a82082c83682fd1816322c6668a809917082c47094bb1915350610588b511523f0c53891331917391453e4c6f9d860d641d2820b14e519b61d2820b14e90e960d580b10796047c336836d19160f1c3aa906d29ee0d3417e8ccd074a22d41b68c8b115223843aa83c71a8231cc2c694bb18dd322e1ac8c62874b19b408f81ab01620f2c64583c70eaa41b4a7b834d05fa0e94666c76f12a619ac17591292616097c1048017003a16ac37486c50f360ca41634c8b9a020d74632466d916a22a47e18ecf1c8a20048998a7887833b0c6458d85222e0f040d5866d06ca33fa645cec51d862a141058c8b14e6330e1ae8a5e99170e9466188a505b243841e5820b0162206407b88b511661fd42e4857f06b20b7c27c8f9906da58dc0638c8b05d2333494e8e0b2719322e1758c8b0d92204c7f082cc99870f2c1058969074a082c1ac83cb0162206407b83c503c622d445987f50b9215fc16f84f91f320d94b1b8d591986031c2f086c9102612fc6bd82d89d9b17748914ec5816238d23bcc98f0d0517be3bc85a92ca616340c685ee9c6b0db46384d85a8e2445c9858c0a9af737bc9804a8581624c9a491d0c31ff91a46058879d264d12d636d84b48bcf1e54165447b96160d7456f43ff816252fa1d2c0b1290906061aa8ad081630dbc1b680b104322b7a058c36d14be2a141b682df2c3631941e5818112462a14a2c836d03aa0e9405888010b9e1a445ea8ead18da0b7c23d82f90eea0bac63580d109e2245c7f280f70bce1a2463483ff0cf243b223dc1f710261cc423d8c6c9a97173c2e98d38950b06043da8e3492470db46a58bef041e0dbc1098923150a06024d2c4dd0cf226926a5c1810f6a352c1078c2299a315e438f85308303521c0c08ec504320e8e1b68a5e830306046c283a31c6a33446bd8ec186da3192668c3cb023e33441b28ead225a29e267cc6b519f20e82756c3591ca70db46314d7b8e3e173ca5d9121137a237c0918d7a9c6b0db463a4d9d8c0e113a6c2cec5041e35c61b68bee9a970dbc58e4c39a8fe20021d1c80101630e8c05890e117ab0d9453cc36d18c1295e2c483e114ae20524d2c6db0e062304443909f239515f6af585bb26ad0e8e1b783a28aa71dcc72043a387462694a8080b129de05b42a9836d15ca076c9cd88f1100e07bc2e98aea8aa70e8c4d280b12a0253bc0b68a790aa61b245ea850b01d215f22a9d5d705aa154cb0d8ad297ab26941d1892294f30e8c4d282131247523cb0d8b0c8747175c2c480b12a021ccc85c8fab134a53bc0c7816d2cba147c2f683a325063f7c39582f910de08c46ce93cd0aa62f5456643a397aa2694058950129de05b4399965d1026575c16a83a30aa62b444918a7897ab02c4542d50125363b0253cc72b29de063c39985890bae147c2f68fab1d5a3e6c0f390270eae106ca13487390e60e4a52bc7952c65269605887b51639261e26c961692d3394ca3b490d9806426a485c7552c25096618a825891f30ef483646478ef635c231dc0310c750e7e23e8986827b04f41cf45218c8e1482469c32927f921de2e788f890bb243c5ea484f8b1a38d240ec583244d2026a7195d08efb167c8c5469387be1a4a396c4e52429184e27b86128ad315a4a91425984e60962350c0731dd50e862ea83a0887719ec4274431a0661152203c70f10cd0f3e7c394a8871f1df439642818bae16242f6851f223e26ec140949d03ca06cc1c7434f8bae17b43c69043069e0fe493b940f079d0e3e1c7875713490f3e0f3846921b50d3e2eb85890bda147c821894304ea1d443878fa7069d0bce0d781d081630f2c3df80b103030db463940b19d8a083c10c81bd0bae162429385d50d420f3cacc94ed11a621dc1ac840708620c44891818d0e2e02c416f8833103a30ec6eb8c390cf213dc87440b191b226f401a8fe30baa295c485890d1a9642349c892bd05e6068c0d280b1030110c61ac8a8505be20741b28c24880f53b443b820f0432162428f9189080e20240c6878d24960f9c21d8073086229e460b82df103910c633c858308612026107880905be20741b28c0e901308641b28a70879f1a842ea8ec5041e08642eb8809224606343c683e712d23b3441983cf20ca0d646c243cf85be1c5ca7f867909ee497442e94f5079d3b361ac8a9492d33b14404818d0f1a175c89186a10432162428f91890876499c53a8d150cf2230e27b9658901325a4350c5d51d8a58e41e586a11d9a20cc76a880906b2341a404c18d0f1a0f9c2eb91230e6a1c5c16f877b0baa41941ac8d050cf213dc92e885d1012230c47283cf0e0a1c0c3c483990d5a1b542d0926903e2181c06384a50b76119caf090ee9dab0f2c76286a11d9f0d641b28cec9d9b3b141e586a104320d645394e5386b22a161b28a848d431dec10782192c72175c2c485ed0a3e5674a3883c30eaa46240d7866929ee394c182904b03160d3403790270b7e1a849c94ec9931e5102762c36f1d870db456f4ec186b22c2a75ed1272c993aee37e8f609d5b1dd428f85ed0e66442c24c93869d27263c3404e8d831e09d2733c5071ccd)) (q (ReplayFast.packedGroup 6 0x3dc6b286d52b9a358a140c1d521621d8c2ea81bd0a0207bc46e880f073223ac45c878b0f0633b48dc82810d6633d2280c1d5216217543c181bd02da05dc487821d20861c5c45c88df11d23f8c4068c0703e20e646768a710502034467a44d599fe11ae1b58020885f217c010440783aa575468643ef8b1a388477c85970cda0c7c74d8ed9025a072c735437995422ab2010c021068f33ec1b48c7083ff163420390c080430ffc1a387bb0041046e1d6955e8043575c0ff896501160e94010811b072a0de4a3f8c2e872b08645444379872a07540458219153a2a9c9f0876b0756174c478884b06f24f844788807062a42ca1cac51f035e16442f681d501160864364881512222a743a393e10ed60eac47888f3109622041bc8d59072a2a9208dc5db03aa022c08d8c391abe35bc3a393750b9e48dc40281f11ada45740638dd31ad5046e0d785910bb60754045811b1abe4dd4402915d1ad60d3e7338e451ad1046e1f78747023610bc26a411b835e046c1a793c303aa022c895850127d225d43a8846b22ba20149ba8d1288d728146cc8633118e11ac7d644d583aa022c6d687a51b2d10be04585830cf251a468943ef8d9206bc2c885db01160fbc21784fd08ca35d4af580c71c8a365c1d59375109a201418a81ea885f1d1c0458d9b1b464dd442688d1100a35647338dae87df1d1c0ea808b12e21b6c91b92870aa2573c2a4888b11a2201447a8e672422365c89a867906461d7a1a7c1d50116366c3d28db28237022c66e92371b31008666f95d703aa0084645834f08661dd40d785910bb617b404582191222244c553811b07de4f0c362879b0e5e18cc14a82cb252609321f7c2191552135c36d860710e50f3e28f85ed083e38a21a7c4330eea06bc2ed808b04321b2440a881312221c5c3978747069e2a942c186790ebe220426a83ef155100860ea8c8b0042575a08dc51f079d00860d785910bb63914217811f035e16442ed811b0ad24f0c38594fd0a024fa44ba857d046e008411882352952179cacf457da25610cc3ba85ed0c6650b414a846b151a578c17582c88ad3022c693411b89ca181c08d442f8d92181c217411b823e07dc25580fd023510be2be81af0b22176c0458e451a450fbe6ba93c3289218cc1758dc883ff25942ed81d501161a441f78d55075a08645448f8d212e557c6b588050b321b240f881ff018e35d46b643ef8d22259421783ef187110be10c896887df0754045842f07de07fc345872d0ad2362c6c087a5941e45722b4c1d5011615a2396c08b0d921cb46c48d8d0a0e20ca396c08b1812425c6cb88051ccd1a2e2c1867928d20d546c0456998123e346cc442f8a3e08642c885db0bda022c3ba8569085e1cb46c58d890d16034427885011af51cb60ea808b1f1a3492217c4f7083e16442ed808b1c8a071c1aa842f1b16034474045698eea176c36486070afa1c2c0ea808b0ad115f640a87750afa0d3a385c08b1a4515a642788150b220d544f48e45033615a43968d751b191a46045949a872b44ac52a834f9d0a0614832434787fe1efc657821b16121efc57a8347043a28d21a3cb1b03aa0d1c4878c2d161a07541a3890f19a20ed40ea8281023e1a42140c5d50bae1624907898d0a3e17b41408717117223a440681ef02da250c83282750e1a1c2c182834f072a1e92668c4d306aa2cea657c7bf04362c7261ac67921d130be10c8a7c8f4b1e942b84c2da6ea5662345c08b1b1633746c643ff87fe35c43dd868a94ab46743b948738dce3d8a419c4652bd5161e0458d1287ff0ffc6b885870d171a2c67d43678d4621ca1a9c36706a6323a345c36b07fd161e10a836b186a30dc2ea8cd10e8e1d8c2ea85870b12087452a868b106630b485f83f120ca1c5c0b689ab22fe23c4339921b209e30ba345c21d14aa1d1c3b185d50b0e06f4615807d0d1645fc4198caf09ee1c5c6168c2f208613f47294cd1921e05dc6684ec5868e243a761c90f032a49fa730c08b1a59394e90c8e6e9ae30ffc42fc36b19bd0ffe42f83ff1ae234bc42f83ff19a535c642f8b1907ff0ffc6b84e458a3e17b420f84f71c5319e476496589af70f3c74f43ff8f760ffa6b8c7bb074935662c18679062e1d7a6a0c58d035e219c86087510e1e0d2266fc08b19e10ffe10783fe90bf337c42f8b191a5f083460f4cdf90be334e0458d2a97ab1c842ea908092cb022c697485f8f7e1ba610a821b15991a4658d8b1307b228d21ffc08b18290e960458b0e86df012c24f41fb8dd20b22058c7170e6623ec400408b86de022a04ec7170e3e448c400408b874a3b142e4857f079602c4045912906da0b5442f8c6481173b0c5ea83ff21c220040588cd3035e0e9476288b51152201c4538fe30b920a84760809d073a337c85992bd06da00d40b6817112f225ec52f896503f631a4898808a81633b0c5ea8cd3035e02c41e590f50f850ffe76288b5114e3f8c1d28f9311522384403884907fe0db4639869118c90ffe6698ec317aa06bc87a83fe99a73b1445a88a71fc60e947c98e528cb3119427f8cd71cc10e961d28d7083f7075445a88a71fc607ec0d281a31152201c2e4861503e2196401a80a92be91a461ce8690999b20842df49db835e147c2f887550b1a24a41e1834c8fa338a43724691a9761f421d2c69107490bee0c182fb19a5218673281211d65) (q (ReplayFast.packedGroup 6 0x3792430c775139d1e263208e0a8e9b3a0c74e852b1d49049e0938e651d1e04bc79840f19cba3e6c07842a99df23c6c1548e9a84cb1e241328f068ba7174c799828b1cc915f62be8ef31cca0a0c79945498a921d34732485f801a28f23a8c2a10535048e091875090b70fc408e484d816e0ae43b6483f86be2cb23a6c74d1e610e8e1d18a769067010c9f840ed854203b240ac5ab2c4d1e2613287891de5016602c8684901f0924123861911d9202e2d492248fe716ac92a47a783560822353ce351a55019e35380668f4b1e947ad842b1cd91e9621284271ce10c7e18f8ef7062a3b1a18fc313063e3b5a3d0c55d2be11e261348e648ea32184747474d82523aca396c66120b91a7600b800f0141049e34e81268e1b17744c7429985420a62374c64b10511a9e2f987a0836306c4104469d826604b474f45498a9239bc0958e508137010c04d46919f4e0d2a345c04900a2129a342c02d010919060028de4824f39340988e6e8247049c72681231ca1049e093812d1cf9179e71b8e230a5637ca2e9c287050a39c22ccc2b11ecd15f62be8e5905123bfa2bec27d04f639c2132cee904f6099472f457b883e109cb038f5c8a9304cc0938eb6822b047c08a45318cc24cea282c10509561b921f5c65105824ce206ec03901ba0faa280c6610d0912b6327923281b302a409080d888d711aca3a82dd194911ae2828aaa87372eac5d4839b174d10cea458baa885f1a9c8ed43ff9b86371c2748dcc83e707cc6a743ef87de575c35b8be487df1ad45ce43cf879e33546e843cf8d6a1acc67143798c3618a436643518116174c2ea8db68237008408d8cfb0f76337a1a7c2a11f561e6cad0887e864306443d3941a82370dac08d41ff87ae089a010c02102361ef442f821d10be0dac0de81ff032a243c2bd85cf02ee0d3c19041ff90be06f415085d70b123af41a884ad241607fc1eb81ea83ff0a840de885f06a212b490582a11d7a16242f683d70c0e07fc15a8a6b293a55821a8c2a11d7a16242eb851f0bda410c825940f0e1a478496489cf25ad0d3e16b8c92864319045498531152107ce36d8d428237046c0f98217069d0ba696c8de7048d0a066ed892883d70a841ff419b8f2a2d3a08dc19b19f610bc1e781f303d60a0448785df02350a060ea8a2c823700841a782a1072a0d3c010819b03e60f3c217811b03d60a041ea93ef0a590a0653f83b505420a0407883d706a10a060ea8ec50bc21dd41508395109e0a0407680b7016a0e4a140ce8907ae0c8415a879518b507ae0cd8a850041046e21781d503360a0401081eb151e046c6ad41eb885e07541e7834f03e6066c140802108d60ba41bc8d950a02361c3b593e126ea23c4402884b256207aa174c43308d61dd41f785df05d10fbe150947f05ae243c1ca858d0a9236ac1e983ee8a9338343368e8e88d7033c219c355153110be0cd81f31a5e0d3a1e7c19b0f790e562c691272c2a58121a7c19b16310bb627f846529ba441a0f9ccd3033700840cd87bb0dd2086c0f942e9a8fe243a0f9cb0905d20a8410e80f101a61b440f98ea285d30754762858905423af410e85d90bda0f5c30381ff223e567a0ffc2a1281e49b48f0866d056907ce35a86b716b5066e140802103fe1efc0ea819b05d2352c40081f304320754045846b05da0e546b582d70d6e33748ae84f11ada202c3f98883118a4b6c241854300e651746b442ed88d607540be8a2a83e7022c59181f316950ba617482190542162428f85db03aa17b40458b4b0d6e174c06b81f1100a4dd459f8775188a3a8c3ca94db0d9e402c0f289ba85d311ac15080f10b12176c04586071d3e0ba455386b709d2135c7518aa51552536c91d86cf0d3a498a174c46b054203c4174419b8336022c61c8cf083371efc150808b1d7a066c10c8b2305da039c07083cf167e1dd41a743cf8e8e022c1d59375109a23444028d591cce2d221a7c5890116086449c8a570a3e176c2f68e57169a1b6c3a68b3508663e9c1a78b492256434c8ce885a869f162426e83ce85db086449c850b14ae454c5a485830cf251a459f87751cae2d344d284dd1d3e0abc77e419b854207dc3df808b043e0bb41ca80cf011616242ed85ed085e19b43ba8d5f28aa4dd40cd8805069d10be30391531d3e13dc6b442ed8f7e15242c482a10bda10bc0fb808b043e0a8475e8969035e162428f85ed0c0e454c1768aa50f2a1b0c33c94411ed60c8477f4549819e0a8475e85890bda10bc74482ed0f2a0c8475242ed85420bb415a450183aa046e84b811b100a1664a5744d58d6a1adc6db41ff850200841d281ff09a911ae045846a85d30b5c1748e8e89ab022c10782191852296c44c8c4e88d7033c06b8aa687ff0ad453594db107d07fe150808b041e086452d80cf03fe1644107808b0432296c61485ed0c0e10bc74f83ff09e23132217ca25142219b43b887750f1e0c34acf43ff9d3e454c27b8c4a83ff022c61485d718a217543b18bd50e4226f43c48399187e23a440681eb03e205b40e981ff10ce410c3868390850300841408d4f12ca086c4b287bb166225945b38721043a33e451f428192ca2c741068c22804332f421783ff004213542358cfb05021eec67e4281850214044718cee8a03067c0ea816d02ee243c10e8c2d20862a1c38b88b911be23a47f1909f101a4764943920322ba) (ReplayFast.packedGroup 6 0x28a447880770bea0e9445780b1115a23141e08107044d0f0647889270ede1a5c1e387550f661b540db94f70e5601dc88586ad07820f9472043c18116258ca8b95511405041e1d288af1152201c4788a2901620f1c0db875529ee1dbc3d981db0e56249c2fa88012bf2031c1e083e50d8a45cc08343e58cd6302a1e0c3e50b2907ee7fe83c0820f08243d98107028e07ea1f4c5c9238a0fa42738643081610340b884810e361c8c22e4a2980ee5422493c92711e201dc1d2929b06be27a60458371190d0e9603b83a4924f23c403b83a505ca022c65c85f50f861dbc4f488af1152201c4938cb100d222c488549e986e23252493c8af1152201c2e481db196201a40f881ef0e66031c0b68a6b1fda2882478c07728f9212e0fe91188f530bf458b477d9fda281a004c0091151152e45494a686f713bc96d41378ed247c44788807109623841bd4077826e01dc3db854b0d270dc4639454b8f6e2c6a09cc735031e0cda09bc13700ee04e44f383ae86930d7c63141398a9604dc1b88c64826f152c1a4807709f204e4abd88b30fea22b4462813708f510be32289f2826f0efc3aa81b721ea2b9416e867b11761c1436a86ad0f6624ac1eb80f7026e031c21782c88a970d2427c957b1152238440388a7109204e42e481db1046463c8d587690f16031c0b687170d5a10b69cc8332827301dc1a4842d0272152c3db837119361c242a9c35f0ef9152e1b88a2518bd04e608f87b702721c242a58553197d152e5128af4885b0d2438e88ab10f222a44708807114e01dc27c811f0f6e1724b148cbf0f521da441191ab0f16031c06486ad0d621abc7c885f50bca249c57f857f29821c645808dd70bba2bf4aa7867907ce10b42a5869313d11e7e31990cb0b361a9434c82c6869301dc3cf82110692295464c8a74869301dc3cf8a29042229541df87b70eaa06dc1a48a8103b622bc45488e1114e21242e494cf0ed2031c3c586ad2731184e3098a9494531e7c1088a2914ab29541af8a6094ab0d745394a298f3e084403b87b7228e28a41b88a62945322bc45488e106e2299c60e8c5e942f1c5c0b6833680ef17d403b49e98baa27a24e6c5c714a925ee2c689cc917302d445c45778aee4542436c52710d925e61f190dc81b300b406c4965921e25924a1d0e1145112b624d84ac84b708d412d487d803e285a32dc5ab0cb510d616e84348033149400c47138d2a38222b3c5670e251aee23e86ba90eb175c4a144238e2e1ccc59141c1915e22ac401887911523f0c45385810bca13cc33c81c108451df61b88c908c270d745314553960628940ecc35d15e104e65a38a2515f501de3de813900ee08440ec837118e907660ec83af86be2cd20ecc37107aa4a6c0db8c651e0a0dc445788a7213e076c3b5888f24021b5c36c872b03fa22bc4558a5f12f225ec63681d9121e177c3098c6927d244ac3ab855283b322bc45488070b92179428b817711f61c8c38d88750efa21f203bc8af1152201c2e4821100ee330455f8d212536075e1af8d1080ef0f5445788b30fea22ac40188a9100e229c84f85810be607dc0458b4916622d2c0f1877507264a74546890f06be05dc65a8a731352269c06782d709f257e4307813b0b42075c0ec81a100ee0eba5a5c35f1a012cc62c085c906ea45b4b158b3096934a6c1b88c6506e2297cb148c5e82731ef409c8211167e28d23cfc211146904e658e847b0e8e084451a871d114e427c1ea929b036e2c343b5888f0f3e2c5436a871d115a231445987f51156220427c857f15be04e433d80f70ebe1c1410487170d5a45ca59fc2dd15bd0dee3b181db1f4241ac75a837b05de1c5c356828f18ed2cd61b88c62966329d48738a728273333c09c8b132a664702596c4f909e62a7a3b3c0eb0ecd2c8e47d890e96072cec5128a38958f119427d8fb3225e4662562c5750b022b120c4c5930311102627085750cf21024216852b2b45108e28b817710ee226c21181c489c7138c6d94abf97721fec5414aad9cc22eda4fcd5a52931191e11b82350c8e27e23b3c2350ece115a034c4db00d12a96abc958489b7076c26d4aa189e6348a54ed0bf157d0f7e1ef851913d12a4e2708bb095231ae406b85d50bf222a443d88e124be2c0a547c35d194128ae0c68a2a950b1c5c38f8a84947b3f8c51e4a258baa2892542cecd121d296e2ea9645294d0fde0c7858b07ed295ea60890e94ab5514a534a3da346343a516c58b1bc528ae2ee94b68c2713dc03e888110f2200c3094a258e3a22a440388e11905283e48a81c321aa568a40ed4a7230a13d403e88ab10f2200c40e4613903a184a502d4c72aed06260d78189012e07424f4c76903b621c24e6c1cb2b9126ee0458a76934b022c17049838cf651a2348d3a526421a424b8c359139925a654b835d14c92596627808b16f524e6625808b16e9244e3da8d2c8013238400448f397860dac56348ed8116522a475c3e710f62384a4a48a181162eba098c12b02623922097c12f1cf5173645089828013173400448e381162e0246fc08b175918ee215931d0c7523762768aa6910712ac28747a58f4a220a468c69f057619445ac44d989b213bc6dc48b9942207a244ccf1d1d9614ac79248839ebe39bc2148f5887ff37041ff4873854a3a7a1f1c3e307ca37a2430c69f10c222c2433c08b1b710abe6fc8e0b055e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a0a088c077042e0034529407780ee243c839811082331e44af44111a2d62c7203bc90f1f1e22a4403800d09b62b32013cc13001b01dc006858d0c56041c2ca85f50312082c40c80f70356044404586470b9216840138cb9019e044e27c8a22804f1dec0f185f3151a177c28f8567114a15c435487530e9e05ea006c00d020e18ac27c88010aea17240cc85f8801b022c08385950bea01dc0c4820b103203dc0d5862b09f220042ba85c90bf222cc3fa862f19724eac89688a507ca00343e281130cee4064667400d8b260b64452877b2756082c1e280270232202400684150f8a1024409896088130cac17843e58b2a062404581070bea01dc105881901ee06ac31584f9100215d42e485f911661fd43178cb9114a4eac455887907ca51f428a859d0227044c1e281e30bc21b24b208767097d0f960c4808b020e16542fa80770416206407b862b09f215d42e485f911661fd43178cb90ef622ac43c88a7110e0f143e285690a9e1c2c20495a312ee0f92315c07704161aea2cec107011634a469288cf18cd15de312862b0dc6300a259c07f1af10f966938d2309663492004c5c9001217ea0f0c5c91c3d062604581071a2604462bf81db020e01dc2e4808b03c216742bb83e5022217e44548807031219f437f960f06aa362a37fc1070b3a15dc045946b031119f62e4914320c9062604581070aee06246aa835d18f50f960c4810701160f9440045778b3a076c33e8577020e022c37f960f06d2328237fc36914c915de33e85c90afe022c03b810703c216742bb8801022217e445688c5115622040c481db0bea2a2463d8d6b0cf622ec47f819d0daa35cc0b68953195214f233ec5c90afe022c03b810703c216742bb8801022217e4454880724de4192088c4f90cfa41944278185022115de0c4810701160f961f28cf08a3713b42708a092b6a36ca1f4c3e90aed145604581071a450bee2c6851483c317d40838189011651ec3e285c90afe1674aa985f9115621e444088a9100e01dc0d581e1100216342ef82fb24de14560e890e912f50bee0838189011635a41b48c9e83c3022c08385c90afe554c2fc81070333022c4548fc3226633c20c4c59d00ee076c2d090e103320622088c91109c219f40888aa902263eca0c4c1070116078404581070b3a01dc0d58515031222d4455888112d258a465c88ad118a22cc3fa88a91f863f1c03985a121c220043c1841f2a121dbc17d87170d2e319c45a88b30fea022c1ae82dd06f6362a17dc4f90afe550c3af874b190e22ec16e851b02750626083808b0312078633d8c668313022c03b81070a2a167417d818905e24f4c08888b5115a23142d083750bea07843e146d985ba0dea35dc1071375044626884f909c219f44ba8aa9005204447d9467d89f2237233bca8f1b151686083947c8a2b17242bf808b020e1674aa985f9115a23144558879110216541ba80770bea1a24a3d87c50ede078428a87170ebe1d2ca3c8a9721fa321a28ac5a10a2a3d7a2d0c5e10d2e1e6c9e3925283c306ac1e3875512a641b41a6930b041216ac0f086d50ede1c0c37f82cf278e1ab43cd832913c1167610580768b2b041ca84458780fe49e228dc7050d1a1aea28cc23722a906660b6819889cf336416641998b9207bc0cc8e38890317dc279867d29e10f663b183d888bb1a242c99436876f1bac7a04107841a01de2fa810700ee089a034c8af1aa635746eb80691ab902c62ae874f209501de058836b00ed0e967cf830c82f726142ef86c51c8618ca03bc0b100ee03261b88c6080f701ec16e89ea816303240f1845d00ee02c40ba83b70f6e041c240871d09f222a447083a502f60b64273851916364f041aa8b368a33147c4a444e79bde1c42240c45d00ee041c51b8355147111760648d85016302c403b92c681632c74240845d0192078c88b80f7074a22d44548fc32266243c2ef87750a3e1724058910716262cfc667445d874a139c22e941889cf0e9406481e3020e445c07b845d147e2d9c39388b5222a1c8448788a7115216842ce87611356147c443960f02da2d742ee9065220e2d5c8f48b5e88bb2c6c88d83a487b3002445a429186aa2cca064c107074a03243db82910b9217d422e8a3b168e4afc88a83d9116a13e42d08b43115222ac2ee880711c226ac0f8878702da031c35690652a9e2d04231c3e725f1117606487b709cd0a46487817d10da2332064cb0d08ba139c2ef83a503b6041c2e485f50902583c0648b5d116a22a445588070ff642cc0f88b0702da031c36490652a9e2d5c1f384f506464be2064c48108ba139c1d285870ed60e940ed960f0bbe17242f296290e3a229c45488ab1092427c4038881216607c40b680c921821c5c2bf8747111e48043af86d90dae0c5433b837d0a3608b41488835106e22dc231851910e1161e2e485730bf622a440390b30b162c44191953e89cf0e945b08b1a8903041c51a445d874a10361bf890e87cb05f44ea410787ca0dac083440b82ae11321f2c0770422337a034c473115621e445488071aa6355c0349185231e177448a43c189c213cc5a9417b921e05ec7e292a282f717242fa890f132e21b40bd43a580ee2c22083c08b04222c3a058cb1509c212d4ab34077874a0d7c47880b1074a4a6c03b89e881630e941af8077016227a41d24087a0ce021a058c0770b0e) (ReplayFast.packedGroup 6 0x33bc8b58cfe847353c42fd4009921e0024939890f00121c9c0d0400987b233f41f280090b3a243c00181d50a8a13e41ec82390aea17242fd88ad118a22ac4408cf50c5633b40d3856923a6539c679462ba8e21b5445d8c608b3b243c2ba85c907b217ec45488ab11022384453909f0e3e4a2c67f4009921e15d42e4800307b217ec1f288a719ee491400443e583560f661ec83e506ba31ca1f2c2390a9e0f9489683d91a1d0f96487857507b20f9400685c91842118668791d11aa10f961ec854f04720be41da81af0f524aa40b683b5215a000c08f800d05f216e423a890f0aea17242fd88cd11521c5c7e183310a5e234442683e7094e30840ea819d1a790f662ce82390a9e0f64896877b07724eac001890f0aea13e451292a31156220423081fd2b0e18ac40483e48c57000c4878575034e474c07c80fb09f24a8c4538fe303aa4a1c454880700ea22ac44085170bca54bc38f88570e9615a40b883db0ebe226c4dc87f68bf319d41ee44618006243c2ce81d509f24a8c454880700ea229c2a282390a9e0f64896877b07721e749d5808b0bf218aca97885702da0f6c1f3859306ea07f44d38d0710121184925844f09f63422315c003144a561a2fcc90f00061c7c27c92a3115621e44408d0521fa318a2cec00d04720f642a7912d0223167408843e5aa5e1c7c42b874b02da0f9c1f2875e8b3b0d745f745698e9654d21f2c67319d10f662b4854f04720f641f2454589f215d42e485fb115221ec2a244619fc646d492b928708c20ec40d281a32c690f962fa85c9121e15d400185fb11523f0c1f2887b114e3f8c0ea84f90b3a34440d391d3250e03dc6a28fb31a7e151606886b324be15122cec90f0aea17242fd88ab110234443a595351a690f661ec890e8a8b15d42e485fb1152238406886b30a8a1e140ce4569921e00341ec8c22874301fcab9428da2d6372a11cc23919fa295c67782398742347c1d085690a9e0f5c48785750b92000c2fd88a71fc6468c687916b1aa227c412883bd035e1ea447c81fd1152201c3fd8cbf1bea07547e18189115620bc2d0823902da07341939271033a031c69e82cd0d8e417c335898a84730cdc11c8c7305ba19ec146807300fe3f1c69943a1921e00341d094c10bea34041ae805a874315a42a7890f14ae0f6469083a1121e000c52b82cf0aea17242fd88a9100e075403a88ad118a22ac43c888109f215d44d68c650e3e215c33d90fd0ebe1c143a487450d661ac435792908743243c00181af14ae0e841de87a911f216840d785f12a5e1c7c0b6859c8b43502c39b8fe126e5167619b8c6505ba19ec70d845d1e8d16566d28d20874315d42e485fb1152201c1d08cb68ad30034610800d14ae304a2b3c8ab100622a440388a71fc607540bb819f23b2579cafc454f800614562fa800d2665000e487837f0005009e2f095028007009c0018a7089b733b41ae8c60804f085c487802724e6243c0138f8f1152537c0019481121d05ae07280df02d64eba25fccff081b4c24676417b8bee314a013c003081a06aa001c0031986009c001890f14e605ec2ba85c90bea44b484183e4884708841f2c2f9076a427484a85af08ea42b40d78a0b1b26417c3de83c591a24cec7d5832d05e505ee00680778bea0882001c217004e05ec001835d06be2b7a001c00300ee1edc4878f8f11523f0c58590f70aa501de0eb8b3c800701dc10b83b5212a42b448785751f1e22a47e185c905f2364c2dc84751e0a22b446288ab1102229c7f181d50bea022c66287bd2ae2453c89c842315e6251c38b879503ce19ecaa1875f07ce41d48b48fa716be090c02484e10006129ca898b5c80ef085c1e2890f001a12fc1f280770f6e0d7460043e5801a1c7c47d83e4897f0034568840986e22fca1e2c217001a279c17acc0106e22b720bdc027078a085c17a890f06220dd40bd41c18086010419b417b8aea4c244d389a9161605ec3a381c0878b085c1e243e586ba2b221e2c02705ea0034566835f022101de006807685eb1e7448785750bea0ed410b8f8f115622043de914f0e2e108c3a3875f0cf62b7a0ccc5f52635062611b82311b2504460068c10804f009c3db890f03320444013818905ea07541e288ef19dd0bd6006821714b106263db818903aa0bd41e2c37f1acd0bd647792c1164106260068c270e4e311a088c1990222009c3db82f50332243c18883c513fe28045a3818902f50f164878f8f11523f0c87b8b0c85eb243c0cc800d004e2b4c0bb952f0f6e311a0d5c00d181d066601387b70356243c7c788a71fc6468c0cc821705ea530454d42f5804e066410b890f1f1e22a440388a71092238447c82ef1a162a020d5c0270f6e0664487800d042e530452e41a1801a30820ccc0270f6e243c509890f29822c6a03bcadb06be30f2013c90f00ee009c1bf8cee804f01dc0138d2082f73e3c455880311523f0c40388a71fc607542ba817711f6067c8ec95f910ee0d7c1b8817a831323ec3ad81c0804f01dc0138111842e29d2013c90f00ee009c1888111083e06220bdc71b038a0684054817b25f506267c788a70aea4c24455880311523f0c4038fe303aa2c344d689b102ee23ec0cf91d906e257e443b871b038a0684054868502f700e43ea883d0f8e0bd43e94111921e01dc3a38b0d03823452013c02700ef01dc088821722d6)) (q (ReplayFast.packedGroup 6 0x57c2c69123031a14ec38b906507ce05c40ce8da082e31724006803500d2000c0af85dd22461c5c0c690650b1a14ec1f3817b27a6047c0b88189116a229c4558fe3234625b497c8d8e82e31724006817b051a05c445f417b98a605c40bd4069806a000c0af858d00d222d445580030b1a06342ee912320ca14ec1f3871709f24be468a419d916a05c627c867924ba22aa0afc515006b057c68f857f02e2561445588a9100e057c01a80030bba085c0ce8a8706aa446c3b28a95154605b41de8d40833b16342ee8a85031a419429d8a9f165a118a0b8c15f006a003452c8c47001a000c4b795b5188216342e485f70cf213cc45488ab110221e4874816d031a309c39089aa82bf000c01a858d0afe17240af916b2b0a05c445388a91fc6201c8d182170bba2abc48d8a9b077a06249378d40831327c42c6851f231219bc0d788f9077a17c4b2a85dd1456448c3d485ef11a60f5c3cf866d0b364b3c418416f82da43a20afc00d1842000c01a81118b1a01a62bf8170806b00d468f815f006a4824001819d06d60624088835f00d104460ea8175116a229c7f191d901ee45241cc88ab10f222a440385dd0b92166c0d5816f022106ae85f8fb3291906260ce818900b700342fa837100b506260af819d006a22d445588791152201c00185dd0b9206240d5816f153d06ae00194d920c906268a48399033e22d445588030afe000c0d581891a2906ae45a88ab10f222a44038765000617742e481aa833b00d4586415f801a00d4569800d06e22fd201ac57f033a5614453803502be25cc51e8cfd033a057c01a8a8122920e640cf857f2b0a22ac4018003040206262c5906507e242fc284816d031108062bf9585115621e44548807000617742e48d3302df06ac3b2415f963600d60ce857f2b0a229c7f191a311522384403884903b611cc00185270ed2208c5b0918513f2273401a871902be47640b787df06fa0bdc42187e5154a4bda0afc0350ed222a44708807114e21240ed87df02be0df20cec00d033a2b6c006837117fd06ae27986790afe283a0cec57f0006177400681ab116a2d846eb819d230906ae2bf8473230a27e438b816d27d6076c2e488b51152201c0f888e1114e21243b48ce5139906764fc88ab159e30ac43c8914831307141958073233505c69f28e3f13f1044e1598f30822335845a08da101fb144c4574087a6ea33ba001c0090f6e243c2ba85c90bf622a47e18087226633fc001890f0aea17242fd88a9100e0024043811103aa01d47e19133114e12fc2b380fd0eea22cc3fa88ab10f221ec4438fe30e8e15444cf8b09134633dc0d7811319ea03440ce83e902da33cc7e3837b18c1044e2ba85c90bf622a47e19133115622040898cb30d2e1c5cad1875f2a8633cc33983e70b26413a089c5e109f217242fd88ad118a22ac44080cf02260fec07b86791f6633ca088c5750b9217ec4548fc3226606aa07ec5750b9217ec4548fc3001a44cc1ec8c0e810f243c2ba80030b9217ec08885f5001a047c0c480090f6e22a47e18423010e03f48e8835d18e903f600181d52c1e341a043c90f0aea1724001818900121edc2fd8111114e021c0ea8fe301fa47440d3874b1982474c943881301ee351438b8fb32b4634d207ec0090bc2243c2ba85f50b920034001811f03121edc2fd88a91f86108c08888a7010e13e40ea8807196a204c36487172a860f9c66d80c70402128c25384fb08b2495c68440878006243c2ba85c90bf622a408885f5001a047c0c480090f6e3f0c2118575019e49c40b885c9022603e407d80fd01ee17ec45987f509f20b5c09d81d51152201c03a8567115a231443d88ab0a2e17941ee808723a2069c3a589d113a634fc2aa87c90a861adc24185f8810f341c4d489a72a561adc241808687bb0b5c27c85fb115a231445588810eea17942f083e523a2069c3a589d113a615541fd87c90cea19e41ee43e58bc2344468483e51f6634121fdc75f279e54da1f2d52728be54fa088c90f0bea172400685750006047c0c480090f6e17ec4548fc30846003408841898012000c48785750b9217ec4548fc307ca07540c488cd24e214bc0ce8717018e033c1f383fb018e345c22f8cb687f700248b587b71a7e117c6604189921e000c00483e503121edc2a78d210aea17242fd88a7110e3f8c3ce85510b2a34640d78c6509f205b42ba85c90bf622b446288b30fea22ac43c888105ba22ec1fd86d51a2a54cc7e389ef1a2d0fee2ba84f521fa19fc2c3418987ca153c001890f0aea17242fd88a71fc6468c45488070ff645ac0ea807500121edc0c4437b80e61b620c4c00902da243c2ba85c9000617ec45688c511661fd44558879110222a47e18d11035e062469f8c7505ba10d41bd95f31a6906266608575031231d423989d109f215d416e88bb0cf6262434683fb2a8643f43af863d0e921d1494843fb835e37d40fe816d0e2e14ac19b8697096609142da87732b7234d21f2c00d182600243db800d07ca0fec61143e98cf20fa21fdc00303b6243c2ba85c90bf6229c84f811f0a2e00342fa85e50ed6223c60c88712402306c06884590daa4f5c07b83fb05ba2fba1f2c0090f6e000c0ed890f0aea172428b800d184613e42fd88b30fea22ac43c88a7213e17943b5888f10e2480460d84590daa54cc60b83a117dd0ece1d98b0687b3) (ReplayFast.packedGroup 6 0xbe423a82f3065e1ddc99c4101a75606342c691232c3e0cdc19985a907c2090c0b782f1010103fe00d8003031a163407f920901aa000cac58717294e22a447094ab2b0d03fe00d9209006a0ee410b800301aa1dec9d5818d0b1a07542e49451294e229c4558fe3110221e407f81a70e9656ac0fe80f706ba297c442928718da04040e4880918d219e4ad182fb0e2e43ec0b7833682031dec0c693d32756163492581d1274e15bc04092691b76090c09c83010db903fe00194a7115a2314455888101aa318c00180d501fd016e34489f30c2e016a07fc67b0afe0ee453982dd09f21c0c4c486d50d6649a46838743150a1d7a068c64b13e5006e2fa800d0036088204ac49b2bc50206a7193f280b727cc8158a2c8037016c0ea803500360e641dc80fe80a74a7436984ce80370f5c01a805b24121deca2880030036014c040811104d6099c34e93390c320a6c871877d071902063bd82ff28a2538c28f858b02be055c0a5808f012a4e0401490270a3a0e442ee86d10f022644040405380061a244f9858b0c32192c4c7864521c60a6c05b82b52b0d006e2fa803500b648243bd945100060404068838d0b720e4414a8053022209ac13381570296010c050824511ce006c66b87f324d20ffc36a937f02f64e7a029d0fb0ef60bfca2894e300a6057c0ab808f2702275a068c77b28a203442b99499114e22ac7f1880302c2234c133811082c3157493486d50b1615cc2af855b0ef60bfca2894e30a3e061c19b826702da063c2998adf0a3a067c0e2807302c1061e3bd82ff28a2538c28f8327048606242ee851d140e05841f0815705da0ebc56f83c1030d0626a7185f52a32169c871829302c2055c0508cd707fe05ec56f8187a73e4dfa0bdc371030d05861358adf23b203dc0388da881a30c043bd82ff28a217c4a71851f02c21cd4ad888d304ce05ec56f81890bba3a34074853b058a0e240684189833e16048e980f729c656c40bd877b28a2099c0b980e502a6037c8db83e30052169c2d58cd706ce1d4c20d86710daa061e1af895482f741940b980e502a6037c819814b08a905ce16282cd052a1b2a0b0c77b28a217240b0816f066e05b40af826700e62b7c2c0819f219e3fa20b7c327124614fa0b0c77b05fe538c85f83f702c20cdc0b781570296023c1628293270244620b7c16f02a6037c218416f858a1fbc149853528dd05861fb90bf0ef60bfca2894e3064e546429f90e307c20a4c014808f02bf09ac088c34915bd04063bd82ff29c61a244f9858b048a04e44c786490c8a438c166829302a6052c819844e81ff43442698b1c81f7227c0a4857681a310040748499059902061939588803b0be41a28081003a50fa040d0ad052a0a4c17c838f00d20cbc198818f030e1cd43044069a15a0a4c2d794e3048609147d38dce80bf127c9aa84a080b700d46629208806b016c02f8069042e076c01a8d3d2c1e2a02034c05b1636016c349405f9a3e016e02f808100b600345b08c0e80bf020402d803500d2017c0068c3b06ba2fea034c081294e22a44038823018e229c424857f13f205b43b489cd0d5a461438b81db006a000c19b80690b1a587c1798ffd07ea10b499c40698102016c01a806900be00341b88bfa81030034609805b8102016c01a8b6119ea017c040c0030102163402d8035294e22a447080d1042e07849e08a8681a3358c1b48c96810300d402d81d5022222d44f188a880b700d4040805b00be429c683405b8102016c001858d03aa17240bd94a71152201c10b861309de034488486b311c221ec92f900102bd020602d81d5006a000c10b80d50102429407d960f150503ee852800301aa34fa040c00300b6020406ac18d0b1a0bcc0d7851f0be21d544f88fdd20be097a040c17b00b6000c2c68217294e22ac44088a911c2201c453909f0afe07542e48a751a4213b4359910902de4a2a02dc05b00be00d402d8b130ed207542e485e50b02533c0cf88af13f24f948e988a7115205b438b80a910920f7c40388e106661e2c177837d045a0ab46ff883502e603ec49f405b961a016c58688b502f6482400685f504420ce43ce83110006047c4538fe323b203dc8a488ad118a22a466385270b92022c35989b1076226b442988511072020468c837105c23384a9386d51f5e3452040c7d90d66229c7f191d9033e160445588030b92022c2e880ff020202040b982e1038a549c34240819fe2210435984ed114e3f8c8ec819f115621e4454887b03aa172422d85d1010203fc080847f01aa05cc3e583ed0c1605820bdc0351a2d05c627689dd25d655ea0b7c71702bf05b4475853e8223358c07e8b4280d3003402f8ad6806b044468f811102e207540348035000633bc07e815f0522163445a872106aa22a445589ab110221e40b684f920ca30d46c1415f80d2057c0888171000617741de8b0d294635020afc1111a3e04440af911b06d232720afc11100d233ba088c00302f61634088817100d200d42e48cfd02be05bc832816d2166201c454871c82df047c45a83551156363c4b6888110f219e40b78f1082bf01a40af817b000617742e483bd1a8205b43bf90b282f701a4088885882bf04440b8916b1aa10446001811102bd05c60068c13001a30840b88111000505c60348035000617740068dd716c230ac40e8ace80d301a401a80030bba))) (q (q (ReplayFast.packedGroup 6 0x63eacf90b51205062655c835f177505c6351902700520e44183836682730bec529413786d62c6207ecec301ab20fc6ad4095866e059c198406d8a8e2ea2034c0690ada106422b40699f6a133c2dd81b0804300846398021012a04dc07e87b9042a086c0b58adf14be01a45f78c7511ae3192034c3b500d230041b5961901aa2fc2034c3b500da01a40cf41378272008409b413981fa02540108c7102de2fba04ac02118e600846318095004203f409c821517de463463a41398f7202560108095037a088409bc0fd020e31c204ac021012a086c56f4095804203f409b8021012a2fba09bc20d020e2bba04ac02118e2318c07f809481fb00845c0406784d620cc133402186e2019c10d8b1b0042019c10a821b038a03f45868acd185a0eac745890e81fb019c10d80fd163901a617c801d00d2243cab6833081fb1ee403340d5803a243a010c067038a03541da87b9042a086c036816b004201a417c801d212a0cc41ec92a881ab019c0e287b9043608541b88b1b075a2c2a033c0670f7902c61068b1880cf02c40e28107041a019c1b88b6480cf0f5c0e280b1020e078406a83bf041a17cc03380fd036e1d5460592290f5204dc28f89290b16028c0c74137921e16840e740fd86e20d7459c406783c20efc10685f32352229416c8ccb05ee1deca7182ff036a0a5418089cb01fa147c09b89f306ce43bc1358267218e028c12186690b16019c0d84137848a1cd409c953904ce42fc32284e681fb243c38f80fd13e61cdc7858f4681fb09141338fd50c8a535c16640d5820e08349f640b187ae05c40e2818901622ca408d8d1d1a9a04dc6a740b1831205c4058822111f203f406a82fd121e16840f08d4d039f1c7c79c40fd91f21a5407e81cf0b26063e34485d2831302c411081710f7a27c48969471020219ac0f0873b265a4cec51782f115f21a24734828b1e8d05c611080b1038a000c0808035076a000c00e818902e20da461b4189806a0ed4001801d02de0da467e417182e23082080c58d0a3e03f2058c0b1038a063c0e280b106ba0da42bf8c11031233b2058c1c5016200d40778597006a0782077c2911a3902c61eb83b90ef6514411081c5016200241ae8d0c8163163428f83b929c61dec2f880b10202063439a805b04d6099c121952111a60a5487d839126fa409c8778fd881630ee417b858d01de02c41958266838b0d6c0e24239977a4f845b741c584720d240e2820d16da2edc1de83af21ca2ed21decbb50b8e07f4a53857f11523f0c1bd836917490ebe1d58ba8838b07145dc437b876a01b400e82f900d2364c487434986920d6e10d823886932e9c1a4835b156d0d2610681c506922db20e2c7b9038a08e61b88ab6838b0dec0e283af148a0f5c47c823901aa0bf448785a1077a1c7c5db43bd9c3603f42c980891fe508e61de81750b361b5411c43af838a44b4a3886d5075e08e65db823917690f664fb893a878354f45d843af86d2291a11cc67b04710eb658e918d15990ea60068ac901922bc21c7cd0d006a2e9a1bec0351a9908e62bf85c7047104de2ea813686f70d745d34349830e2ed2195c70d13e50c163bd902707250bee1d68a7285ef0ee43bd802285df2d145b28ad921262ce211ec23d05de0d545b08bc885df0d545e242ad8f721eec010429b95664f2c5b442919a1a0e9c60f428d8f6e046a13ac3ab07522dc211cc4f9047108f65be8bed178e2f3c8498bc0845b16ec2d584a10586127a0fdc7750d2e177cb02853d1f5612b4027c04f03f508065c18b8f171a4f9c5c541e185ba29fa0eccab306d62e0a0e2c2dd148906ae0018c70833f0dac630419d8bea046a010c5f50041061e0c38bb8831f307c2038d4e8313172407f8460830f22445d34171a236303a020c041064102060ec8b3a8047008c04040ef8b1a06240b84081802e003c00f8080816302c4077818682f70d545c2417382e6000c04a8b8482e731fc1aa8c8e812b0d546304065a23e4094875405f82de00d400180c90b1a03fc2e485f5042e025438b818901de01940b685372b620e342dc82930162017c26889f50bf902c6a5487ee80cb085c2c6818901de538c28f853b07c205cc149817b20ca09d40c781ad03a201943de85f1016215c20c7c029013e06a40e8417383120e3464682c52602421c24d87f081df177487d90e326020a4c00880ef09ce19340b94189a0263f9c9f8853b00224c0487d4095a9c6163428f809505260a540b881872c0a4304027817b030a071c90483e100520fe42f890ef0ae249a420d84190dc9061e2c685dd21f605ec29f818b1f0a4fe4273417b82f60ff4025817282f703bc273864f02e505c62c690132c0a14fc87d818b0bd63e1204ad0e30b1a58148609013009e40fc1628095058d05be00180c902c317d40b0416b9212227a0b0c58d0a3e1ef407ec1af0be21d5449489f080db0c1403640c9801a17d411080fd01fe032423d40fd806a03fc90483b905c6538c0ea85c90bea51c431c830502c203f4a239277281e4f648e486e5059a031c0a9816b19ae169c11e92d1293105860b68765100e152a07ec035000603fc904947105c6016c06480fd12062c2207ec6d50006404c2a0853f0bba157c2b9858b12165264335933b1152238407e85d327822baa07ecb2718fa05c2064c1d501fa03220afc6f70df63cca088c18d0b1a) (ReplayFast.packedGroup 6 0xad482a887e80cf1e0c00585f500ce05ac09b816e82d7019c3c185f5026e00d40b594a6826f002c09b41998816114a0bdc58510fd05ce7f68cc8826f451c3de4067801605ec0338b948163234c0d2406782f604dc03380b1140a2ef2033c3b502f6171c00581730ae6162c2549499115223840cc94710daa18fc03383d7039e002c48e92d510fd073e356895c82e704dc0cc83d728e2002c3c183b51e0a05ca0d2d1ff13bd068e8938a1a82f7002c09b817b0303317c1b48af682f704dc3c18035076a171c005819902ea51c41eb817b0ae612a4a4c863f1152438c1c9880703a607c40f780c702da29ac48e93fb049105ee01a947107ae0ed4782800b02e70ba40b98c8910fd05ce36885dd131a0de4a3291c929b6447c87586330d46079434f839682df00d45ca416b91522384abb8ba882c32e4ca9f8b8a826f1e0c0b040fd831651ca07dc00b1729019e5cb8b83177e0b44240401d85362e1a00dc7950661002e005801b0f76019ca008b188017002c1088067003a2b341b8800b04222fba00ec0fb01fa0074033916b161a0dc407d801d01fa45ac63240fd8016006c3db821100ce0bd407e80fb00361edc033816a81fb006c3db8067003a2c7400582110f6e0dc498c40fb826e019c0058211003a03ec5b98ab106e20a6a07dc0fb026e019c005801b042215fc00e93bf15764f849ba88f5114e222c95b8ac1296a0a6c561867b09c21b6ca65840f25461c5c2588a9d121d03ee09b800b0422007402dc3af1bee2dca00ec05b000603ec1da801d02de019c6308371161103ee07d805b0006006c39988130bbe46c40b6817300ce185407e8acc81f705bc02d80fb02e615fc2068c0e81f7006c3db806703ae2c7202dc0fb00b60ed400e817a81f715fc00d87b70016243c2e1805b1f1e22a47e1817b01f60dea0bdc16f1749016e09b817300ce016a0b9c211001505be1b5806706d22b7a0b5d149163904e62ef877507aa019209bc9fd0035032613a8bcb074e2dfa040c5dd2c09006e00582110035016e55b8b6d1f4a2e9a00dc00b043a1ef409b805b0036020406487b9280104de02d801b01021ee400582171632032666280348037006c06487b906be3432064c7b90016085c58c401b80b60204064801b01fb0d7c204401b8016085c00d85528193016c040800b042e2b3400d8b1a8103019c0b58ab680b7016c10e800a80b7020402d40b196c20dac55d4081810233ec5d28cfd02de303a040c0810016085c9f640818102002c10b836906d60ea2040c00b042e04e202fc3691565016e02d805f0102356cad68c328103002c01a8bc316de2eec5de897d042e2ae202fc05b00be019c1b582ee80cf085c005405f806a08f202dc00b042e016c02f8cfb174a02041af80b080bf002c10b813700be002c171927720560974033817a816330940648d5c81032cbc0648ace80bf0dac00582170101016e00582170f7a060402f8d7f178231fc02d80fc80bf002c10b87bd077205cc0d2805f00b7002c1718217077205d4a28805b0082068c217826a80b70ee40ba945100160b8c02d8c5d04d6099c05881570286052c02190132a320b24126853f0b4e0a5430b855b0aba1324918405f80160b8c640805f17e106965dd835d170506060c0800b042e0d4ca034173839e05ca0c0c00b042e0dac55b80818302032404041a3864203946d3413986d62ada058c00b05c6085c07482cd2026128c0ab85090d1209ac0b985dd23fe0c842a0402182722a0a005c0210f76002c0d194008017002c05881a38016061e10682f7020e05ae1b88b8081f3041c4fe4087a05624bc19b40758b1a404c94993f12c0901b62bf9555114e427c0368369047101b65c3937516d1008e5208a4b11aa2942005c06d004608840c3808702d629fc0108221183e1d1c2f481bd0f6e0ce41e581d51392271468e937527c246943b588c7246e201446088f70a9a068c0d280f701f2350c08d831121c2243c2e780750b46002c3e48459108a07ec69d93d709e21b5445d837283f7350c2398fb30ff20a44698416b80421edc011822100da353c043c021000643843db816b010e303c1b48bee810f22d445390e122d6021c1b48c6482d722d44558879110222a440380030b1a1724541816b189213e40ed90b32c1e05b462b9065186a31520b5c5c9000622d44548807150622ac43c88810b1a075469084f92166583c0b68d3f20ca30d469a406d804600843db8bb5177229140368b6c8047061c11080210f6e0ed40b5825b0046090c1a3402387ae00840018e5b0b1a177c1da8243035e58943ba802303f61e5439782f10c120a5464642f1a526421c16641fb9cb6177c0d796250eea008c0fd8fab225653f435f860884b708840108187076a1edc0b58243174a0da45c04243835e589417c90ad2756245c6dd825a830f0bc41218187042a30420c3c243030e34340838ba685f729240068a98830f061c110424384860d7c0c3822116320bde0838ab685e3061c01087bb25110a4634786d709ee55420c3c18700421eec686818700421eec1ae8c70830f0834010818716da304400190e106aa303a0c3c0210f6e061c8708290830f000c0c3429180421edc10687bb266a0da426d42438f7600820f0c5cb142e47120e7c37125da0d7458f41c58d4239ba0dac37d176d06c60018bb6833f3b1c77d852b1e05)) (q (ReplayFast.packedGroup 6 0x8c0d7858d21c2147c027894300fa0d341a580ad233a26542b88055083602c41c08a0c8163189c312858d0bbe147c535887f095a581429d8793030a435a056c757035e147c2c6807d06960d342f685f1015a1f0c004c009197902b69a193511bf60e04828407d8eae417c14088bd18bd013e00593290046147c2c681af0eae15c420d804f0c4e1894310807d059a0b1c05b80291cb64bd203ed0e10bbe01d203dc00d0d4d01de03b8f3d1e861bb47a2407780ee1bdc3788f4880ef0edc79f406f9eee1bd437d8f8080db1bcc37e8f7c809f1b240058023035e16342ef851f009e0af43ca960500ce5182027c7950d92002c0d7858d0bbe147c29e9605009e019e994919c80b7163428f81af082e030c3ab86270c4a46742b885bf236e106c060910480a71884165829f28e21f0a011c5df035e03f200ac7950a3e58bc49482e501590026033800b020e2e54106821100460eec0db8107001217d400a82090b762ea455b8a450ed616047c484f9114e22ac84f8879111e48045d886d5246a4f5ca999113175900561088107148a03dc00a820d0046041c16b95a909f22adc5d78f8913d6183c2f088a7115a01f425a88c5018e0f045d6402381f2005200ec187002a1edc00480530046085c036857f003a1d1c33d8ba900b637848f989990b8a170c47b83710ebe2b0448790b70e2e12dc54e406d80a627f400a402380ce014c00a87b7001201bc03b8bb9004615fc3b5806d21c2243c2e18f8f11aa229c45588b3115a13e45b4909f10f21fd446288bb2a56223c36a8b7716f254cc23283a116e9008e2bf802314a2290452185c30cf6243ca3490e1148d01de0378053002a1edc5dc80530012007403b8371156101de9e58ab680df014c0048ba880cf002c0298b6b00122e6400a87b71746317c2fa88d50b862e7c2bf93cb156a43844c18a8a80a70f5400a80670b921edc004800b00a6317c1b8807680a7005403780670006177c004800b07ae01ec078873302de025404180b100a60ad2078c5df27be020c7f58053056a054c07095eb053a1a243528a6e80a7177c28f879120a2014a041c5df0a3e29ac43f8dfb01c21e543c8848d199a570a03dc5df116a22a44568807118a01ec9ef808315ce02c40cd887e81633fac05b905103d256849a88a8c81070ad4535879516a2508203dc5df0a3e05bca0e90a902da01ec06382b5023229aa03dc5c9262207b40ed8c432ab22fd203bc3b3159501be03b8067842e0f5400a80030bbe06bc07e858d21c2002c3db80090bea01ec0378067151501ee05287790eae199ca02406f802a000c2ef81af01fa002c004958300cf0f5c2c690e10016177c1ca851f01e2068409b86290ee21ca42be85392c6612b43838053a68657a2020cf3b1da614ac7a34015801200d40c540098082002c8a387b7002a019c02982170011014e1eb806700821edc00591470202020ca3883b500a63fb49ce907d016218fc13540538f6e020c0058cbf00a6017e1b88b2e80830ed490480150016010402f8217213a42b484a847502e6453c39888630495017e02083b52412002c96c92c51f56203c8714041a412010417c832f066205b438b8733119a243a020c06f0082000c487819500be2e0c1b88ab880bf240c38b88cd02f2017a020c06f0016060490485df0a3e01bc3ba801504220ed400583d700f64a7408886890272010407d857d170104e63448c6118fa376c13381dd139e416473840fb81f601ea088c3d70bbe1dd4005858b02721e5415a935102a657ac62240fb8bbe1a2407d8795056a054c8318a6e81f71a242e4959f223e240c53683030ae606442fd804711524b9c40387651fa501063ba814b00820ad43ca890280f7177c1c68a6b10fe0c0c3ca90352b8501be10b801480a701bc11d82d11de5002600488f2802b00546c285f50442019c00a87b7001632fc00591470f6e040417381a4802b002c2fa80150e12014c11083b505f2282c23a85af212a42b484e90e1035e243c82f85750b863e3c4548fc3078a364a029c01500161c242fa82210016005403381110361005602980150bea088488b80f701f6291c5c1807b157103ee00a805306d2076200ac3b5039e538c3ba8053001617d40d7962501f605844a192d9273a091c124907d2a0e243c1eb8fc7002a185c01385d3040103ee02980fa82c3002c17383b5035e58940e7805301e22e944878f8f11523f0c2e1800b27a21c940b689030f2a0ad409b803f1f8e0da40b041cf80a6062e0338bb681073204037c36b15e1014e00685f50442000c2fa808303160f5c00583b5035e177c4a187750b1a147c62f8ddb0cda28543bc805504be0a0480b8897002e01bc1a181d10b720e341c8886120ba014c7d585370cb648f42888b5525ca077473c40fd8b1a03f20c5c0830006002c1da81af2c4a0b9c078c5df0016250c782858d035e147c0d081d1031604dc3ca960507c203c44af875709360d349a1892881e3177c0788f9b03d506862ef89430b1a072c7fb853d0f2a04da041c00b00ce32fc0d081d50b92020c54040678f06019c004800b172a019c487871f1f1e22a447094aa834b0ed439d947102ea002c0d7906d13e20c0c31f866b0726079c0d292c50eda24720d2c87f14d640bc0fa913725d2240c7e38c7c82df05cc3be941081630e348718303016105ae0678a7a826f) (q (ReplayFast.packedGroup 6 0x3a3c7418e4d07aa070c1428e9b02ff0cec1b988450ffa05fc0d5824c80230f5c0058fed00221944125804d1442003c40d8009121e3ffc13a401187ae002c00480112692186430b861b03f22fdc9a5801984b6553400c82478eba3d9a0fcc2310eea3eac01392f107aa438a008d1730022002c7f6800907ae0f540fc877522164d7412e41f980160f5c9ad80748023002c96292d5002207e41eb80748023002c1238011001e092430d8619258a45cc3ba828106160ed49c442818eea002c9ac4275960a4e8c3a682a51d9614ac78e425d847a243a12dcc6f2a9906ae87081aa849b2bbc00e800d15c62b243db889115e5090e1399316847b4e8c3a682b31dba3d742958f6e83fb3d8477e82b11e6105c60fe817080d307f4034423b83fa571a013c1fd004d08e60fe8690840307f417641fb83fa19620fac1fd190907c60fe90d283d707f444a41e783fa1e8a0eec1fd090d076e0fe93ae83b307f422341d783fa409a0e9c1fd0ee5073e0fe90ee838b07f436241b18cf63cca0d2c61f298906860fe83048337053468d418b8c9202fa0c3ceff0b323cca0bdc00b02f600220c2c56d0abe465a0c0c311023505e6369805282e7002c367416f989a022c5bb4169a6c636c426e8db882c328741918106827305d43de41199c1e46446f841118bba47242a04107943e06fa080c2bf1fd903f6005934c8187030c07dc08b129d030e06189b481f308d4118941f14d60022078c2c710fe0022061c00b001203e411a823701f618b4118861f01fa030c0788ef705561b349dc40fb81f2268400580090c6208d4118823707a621fc8e4959e81f303ec4d083d30016002411a823110fe08c411b80f881f703ec07ec235046e0e344d740fb9342002c0048235046208dc06180f11dee0aac9dc80f98f2a567a078c0c3134208d411b838d04620ddc29640c3934208d411882371e2e0c4c77740c18c2e47da05fc5a919d502ee66f8ba4813f0f5c43f4075923a01b6164800880b70af48d3405385964b5c004404f88ce402c24f402993e21ef2004d587172a022c0048cb880470b3c036806e80330a9c790875d1e4900563db801500a600641b689588033022c4da40158bbe147c2c691890eaa17c40d7801500320f0c1e387b1004600a4410853d0a761e54222843714dd00a601180190f621d540d7801527d2594c02787b50f6e4ec405d80c1013e42fc0618019078e1ed43db82250a3e16348c480150bbe594c0278023018200643d880bb2762027cb0284370eaa06bc9f4938f0be21114053841f0f6e05746cf811f21c2177c1a0805a804700643d883c707861d540d7801527d244ac20f858d2ca6013c3da876f0f6e008c87085df0a3e46242f88a8d284a00a481980a7276211a405f846f013e18ccb028715088a4e3c21b8341044a047c0ae80f100b739bc0de807505ca0a840e2800100b61f543eb84df103e3bc41208f2681e303c407b84d710ce2f9a07bcdb501162f8a078c4e10a3613b40458bde81871a9c03ec4e109da34da014c04f0bbe06bc2c681850a764e3c0e840198eaa17c400a9423035e4fa4b29804f0ede008c2ef851f0b361f443aa8015035e4fa43b7859b009e43842ef85f10dca1c4c83640158b1a594c02787b50ede1edc01190e10bbe147c8c485f1035e3a4c00c841929f203c400a87b1097613042df906d005205a403e40298be2147c3b785df0b7e43840c28821276203047f7942f2c0a186c84285df094a0fe406189430052022c07b80f909e62f3449c8b9b073a0aa207cc08b16fa2e84a2582a881ef4b8c7af8679173500a665c92e3154234aa00ac019035e594c28f858d2312008c3db804f0f6a106407880f70ede177c2f88015030a00a448693b108da16fc060809f2c0a58342ef9653009e00640d7851f0b1a462401187b70f6a106407880f7002a061401493b10be21dbc23685bf01821e6c04fc72f0e521e54adf8632802b00640d796530a3e16348c480230f6e013c3da841901e203dc2ef8e9321c217c429e853b236e1e5403a954909fe124404f82eb059a005207bc0230a3e16348c4841929f21dbc02785df2ca6131425e84c3120e4bfc05d95910a7a26fc8db87290f2a52d431982970d5503c64a983c72022115a00cc51f0b1a1d542f881af2036302c00c407d9fde14f200cc9db0a3e16348c4804f083a005c2f887550032594c3b785df03d22a3403e84711caa147c2c69189009e107400b85f10ede1d5400c81e9151a177c03e84710e52581424c879a80fb17c43aa858d0a3e013c0d7901b00324384314830d0695014e4c0808b1295013e0278053042e019e00582e680a7147c2c681af00ce01f402982eb009d02c635380ad801a2e9203ec04f07a200743dd90e10bbe01d4029858d0a3e06bc3ab8023069a417c33393db1bb231c202dceb11d5e0e1c75f4053842e43842ef80750c4e1894027858d0a3e008c029853d236e05443ca805b0836056c03e89670052396c17294250595016e10c91890f85014e0c290e10bbe01d43ab8617004606bc2c6851f0162030c02d821901d24ca42b880ad0cd214dc4f2805280b7008c30b80c321c2177c03a87570c4e18940d7858d0a3e1004b02878f2652016c2b882cb08364eba061c5df0f2a1b24200960481630b9402740ada3da1e6a03ec0e108d2259a02ac8e318cd013e3ab86230c42) (ReplayFast.packedGroup 6 0x1c4326879507ae002c12c829b1bf60694aff8407066204e40768f9d03e20d9a076c3d70536121c0388795001657fc24b8c05046603b209cc3d700160a6c24380710f2a57fc24b8c0506861a6c2038499046609646fd83bb06ce41947ce80ed81124ba2038c3d70016096414d8dfb090e1ab4038849904ba0f64a8e84970936020448782a308d203b432286c31f0e4ba43b08139066e05b40e58451245e10ea151c3d700160a6c24c804705450f66038825d04410cc624c900b07c256f43c8903884bb121c038825c853f0cdc056425d80160f5c14d84990f7657fc10d849b270e0ebca6b82a2833f570c14d94d7033d020e19b848080e30f5c14d8487001601c424c82a280e3085c1eb829b008e18740058153180a087412c8dfb090e01c404184992bfe1e441ec408384b20a6c6fd80e1217e020c41083df0f7a40e497487ab01131bc437e8f3680e3002c24383d70536126410b80470c3a122404a8331053e04fc0a5816d043a031c12c8dfb060209742548791077a126c85f81f5004e42e42b980710cce0222254c00b090e0f5c14d8499043a085c06395ff080e126c85f90b928a615cc044d2e91fa6022433d817e811349c40444489891202b224cc799093a57fa151c29b2b86067e14d800b121e10149d188990546067a244c21707ae0a6c188c3112b3e40dc481448787ae03c2240c903015911fe19880ac825f04bc056447b8d6e34ea23ac01111cd01c62ad855f00e111c61458e7288df555c6d44469aa3a03b424e80b51f0e1e441f043f58ca20134125438586920e1414b40d3aa3a379449680d2852f0d241a780f5052d0f7e2039452875b1a7c15842b5892e5472156c3f50c363e1205dc3df001e5632056c0bb015a33ec1568ba4815b0ad40568c0e856b0eb415a8cfe875b002c00e8ba519da07543db8cfd14b629c410b835f16110ad6448801d19d9076630c81d8831f0c440c740ff8f0603fa158c75100150a6e535829a853f146406141778a4a0eb20b3c2b5053d04c67038e0b054e38ba051c193066901fe7c383b480bf028c02f813102ee28dc5708b250e3e01fc73b41318e3e3b7a02fc05f190104be481959f032a059c8d641259bf238bc1588e0a824304847378131024a393a090c121025d118e7398e6505623962230c281094504c609889fb1cdd117e1a485be88b3384c70a85be826327ec098445785f20cba223caab001a2932095c38102b904a60e58226824b04ac0928e4a824304a4090412f9cfe04cc097444589261222216c4ed09e22aaa0b4c169011610b221bc00b00a904864fd8e7f02423a4214ec6a5053910d6328829488631ed4353442f8ca2103a037c21100dd10b62168be709ba2f72216c4f309c22f6a211c70500ef4bac2ff406f84261f0a011c07700461be403741d98c42119c0ec441d8092010c0ae441b86ee127a20ccf2d1d360a9478d42a1a106550a124c2a1049105e61508178882f0a845fe440f854240a20d2c2a10349068e15092d482e30a840d14137854204da004c171001108b61168008847708ec004440d902e0022205c2a12b15002e005800888130a84563440785425192200c2a1226d0ff6150885e87f70a8443043f7854222e21e7c2a1079d0de6150837887eb0a84ab143ef8542250a1f6c2a124150fa615090a287cb0a841f743e385423af21f0c2a11ba90f7e1508ffe87bb0a845ac43d98542546a1e9c2a123b90f461508ae6878b0a8459543c1854230c21dfc2a112bd0ef615089c687770a8496943b7854259321dac2a10ed90ece15089ce827b0a8409e43af854228421d6c2a110f90eae15089c287530a84af443a1854242f21cfc2a1269908ce1508232873b0a844db439785424f1a1cac2a128410e46150963087030a84820437d854248ea1bdc2a126710dde150912686e7117c0044369854241f21b3c2a112090d6e150929886a70a84ad0434f854254b21a4c2a125390d1e150899c86870a848f0434185424f3219cd46100110cae15093f486430a84a184313854222c2183c2a116c5076e0ed8008860b0a849d642fd85424cf217bc2a126950bd615092ce85e30a848fc42ef85421b4a176c2a124d50ba6150939c85cf0a8451942e5854244fa171c2a121910b36150905685970a8445142c98542418a163c2a11fd90b161508fea85870a8480342c185423f2a0e2c1c500110afe1618008857b0b04004424f8542093a15cc2b900110aee15f800881d703ac00442b785760022155c2b70011038e071800884970a8412542a985420b9a14bc2a1052d03ce15080f2853b0a8414e429f859a0022122c24500110a6e1628008852b0a8436640df81be0022072c0e500110a4e149800885231a5c00442818d920022074c0e9001109761da90ac84b7002c004853f04b909667038e0b054637e2126c34f016e03c2124ccc9034506aea708aea82ff2bbc1af8c8e8057002c00480c700220abc53582b526821e644304011801600241e580111466195496c87331fc2092c99c831100561eec3ca83d7035609241598f4f1dba39cc1ea81c3050a05fc7aa424980163fb41e585971e523b447978e650676070c124886510d609644238f0706e63d442e942499e6a18dc1cf8f3303f3107c34441ab8022002c32a934925b21ccc7f08e970022002c32a934907ae1eec125802b25b20c4499c8a330796))))) (q (q (q (ReplayFast.packedGroup 6 0x115449e81da8073001428f8039008a0b1c036800b0cae382c6ee904d1c0209bc02a4039800a0b1c01c82b90a3e491c1188525047603a400586570b6e15944a6806100c602447d980dd015d00e600282c7001602ac3c1851f007101b600282c70016147c92385b30b4a25fc080806c815f15842b1830c815702bc07180ab0a420014220851f248e0a04069822e81c702bc00280510a3e491c11885b30a4a15842b185650aae071422a81450156002c14089670476038c0488991047217320a2c005058e001428f81c5028a10146a44145815e001432b85230a3e1cfc1968145038b02bc00284430aca07141968fc7000a147c92384910a0e14240ff8788838b0014292902d000a0ddc005851f248e141c28484430aca3f1c113414581a61e2206ec21f2b820822069c51f248e16cc2d2897f05761292062c4050f1102be28f8005248e16d4055829100162ab201cd2470b66169401c40ab858e001204dc6ed1c3101b6b0882ea80730f64252400581a6382c3e7806d052602bc0058005065a147c130809b07a201b401c808b0d662e3204dc005015e01b4005809b194e022c5c8409b850a24cc6ee406d8b6a0a4c0028327015e0cb42d2879b056e0afc11880d300da158c2b2834b1c0e002c055893d01360372055c00b0ac2155c229809b83961732036c5b505260014057832d0b4a1e6c15b82bf0462148c0e2804d0ac2155c333809a807302bc01c80ab1c0d00e60698e0b05260014193828f0ac61594036834b015e013420f82310ac2155c71782bf0072026e229844d028a072c04d4039851e158c2b2834b0b6e16cc292893d0cce405c0628239007101b605782451c0e01b415f8e2e848b02bc055c2b71c5d01b611883d10526001419680af01a60914147806d0ac2155c9a284532826098a01cce231bca37747198ded007202ac1429325267e24d2122c00b048a3ab470582570a3e09869af8e36848b0a3c036893d01ba112c0edce0b1c661bd471340dd9c1637947008ddd1c6602ac137838681a70a4c05782450016001419383d1083e08c415d82ab057a381c06981db01ba38ba0edc5610aae199c44e932f04c1037600585630aca0d2c7118e1d1bca380431e80ab08fa0cf406e808b1b15034e2b08557089a114c0ac83dd015f0a4c002832d064e1b0432582e4807737943ff8e0a800b02bc2b2803b1f8e155c2b0844f000a0f44705815b01a502be2b2803b1f8e155c2b0844f000a002c705815b244500ee0ed865506f600140058e0b02aa0baa002c41f046200141748e070636018440d831d089637cc7118ded1c5e389c01d863d015e11dc9428834863b206c32f431b8c820a4a174c293059e0ba2002c293059e0014174c31d0f11001614981db0aca3f1c2ab856108a60b3c1e8892d000a04c40768341161d00160028de5059e0afc117d1d70635076e0ed822f07a215842ab88890576114c0a6951c83b7382c11785e705d2054c11885250ac2155c227844d05fa076a174c51f14fa0c741e882e902620b4c0768d2885d3147c00582e8863b0f44978430d8ce222720edc08f03b50ba616e82df194508be14987890bce147c48785570ac208bc130c46b089d08be149822f07d61e22117c29307a20ba4005851f0bce34e41308deb000a08bc21d8e1684c309846f242e98b6a16943cd82e90bce147c69c8beb0d7238ba174c51f0bce34e406b8de485270c741748292828b16dc2d98525011e05140628da88527148c28f82930caa1cf2149c31d0086505c1e983e9128a1694005831d008608c42da851f0a4a01d43cd8487012236a4149830c890f002c2b08557063a55a4226815724451206111850d043d0c762ab856108a6251428f86df0bce2002186ce371b7e1494291830d06390fa62b0855707d2114c2278369001611ae0ad82ea863b0c7453c443b82b20baa1f4c2e90ac2155cab4844d02b20f7600582ea87a715842ab83d311120aec174845287a70f4c0d1800a87a725ac2b0855707a6114c227864b0a3e148c39e85b50b4a1e6c49b43d38ac2155cab4844d029e382c4b594491c5616d42d2879b07ba147c1e943dd8df2391a1e9c8ed1b7d0f461e983d10a1216cc2d2843b094e0aa432883e91c0e1a7c1ee4447909a04c218dce2f0636382a21dc3d1092e0f4c28482a9269e04c220dce0707d337941528e0a87a716cc2d283d3094e0a0400583d107b3141c3e2431d9be638dc18e8e1c87a70f4428385090016089415d800b1c1623b42358447001a0b745c443d18b6615842d28557093e1284227844d05fa0afa189c313001505ce79082a51e6505861918e82820f058450e810702e60a9418a8f2a837f13b427c8a4e82e705840df83151d3103b600595ff002203b2010ca4514fe0074006802081db05cc07683d7053505ce34f80ed02e61944322864d077b0f5c1bec00b18b61d7497343079e3e21cc79841f18536002c8ff8051009a067e13a890e81db002caff819f0ca225ac1df837d0f6e1e541e281d32b7a0c1ca8e821d009203cc05a80b907a6085c1e8839104220f54265959301da0074187833307d207c454640ed801607cc0768e3d1c760cc20cfd355001657fca8e821707a20f5c6fd82590f321e443ca83bd033d0e661dc838c85470c64056428b8656106a0f8c99b1c4106960c6963e82730a2c4ab40ed8732564c5944071890e) (ReplayFast.packedGroup 6 0x5247398eb90152015c0ec8f0d048620b43ed87ed00b2041420f888283b30f5c7a8816680430f547aa83d71e6a002c23980211d4601d40b3811d00da3db40b986f50c963d8428490d9004204741eb8f3500160f547aa84731d4601d40b3806d1eda1bd47b084ff00c63c3419f81f3003a342436d8d1080db3cd416882d705e255c43528eb91e1a02a402e833f04a620b43f6810509561b843308f670dfa3d840ab8e73058e01b208ec3d71e6a002c16b806307aa0792010c06300160f5c79a82d707aa3d5408e8f6d0dea008208ec06300160f5c79a82d707aa3d5408e8f670dfa00867b0815300410476373866100c60f5c005811d092a13ec3de8f9d0a02093208ec66100c604742f087bc823b002c232849f0c92047409f91ef0d010476232811d093d018e1eb8f35001638bc7188601043a085430393bb0dea00ac7b68f670cc207c4104806323060476204811c80c70ff40e28fc90dc20fdc0eb81d900c508266bb87f31f9107c61eb93bb00563d9c79a86f51eda002c16b821d043628d4168951d1d4601d40b382f12ae2140417e835f1d723c3420f8e7304a6209402c41e580423d520e0c1c11edd020e3da8224809f0b9c0278083053505166fd8259077501c605b80b51bf6096481c404f8f2a0b9c32693552bfe0d0c20781451bf6096424d849d0d36013c1dd8f8703ca01c43e241e5843a086410987bf104251c42e64071842201c20b8c5df151a24946fa81711bf5065eacf847e83230f5cadd4081832202040cb41bb844601bc11340e3806218ea02fcf3118f23cda020c7bb0016017c1f185d70082038a00fc01f06920a5c16081e50b7d038e10a821d00160f5c30383d501c5062600583ad0479017e10d8195121e0854020821d00160f5c30387bb0c020f5439d805f01c701c4001818901c603f634f829480bf002c127835b01fa239c0f84041843a002c02083e30ca219541eb86070c02086c487819501f9010602f864d01da1914327949d0d86176410e800b01860f5c302860700060f5410a821b2b3e01c448781950376062425083af08020fcc020405f843a002c1eb8607000618041ea80f10312038a020cc7d00be010416b8a4683c7246414d41d988ce1a2a0e1c6eb1e6d070679c82b31d4906262dc82c4830f01d40788049068e0da400c410b81660bb40858da882bf057c7af86f91e6105ce79a8f670de63db209cc1731d41043e2f9849d0936147cae190b90776156c087412f8092194423440d581aa243c0059575058e08f207ec377047a01241da951d01720a2a06ac3272a1d009e013881b0005009e01380110005009e001800b058e03540018327001603b401380fd07ae002c48788e704e903f62ee8a0681ab03b4001800b004e0cac5f0832106ee0f5c0cf80bb8176002a013c2e70e1e0ca43ca956b06ee0442001c3d70016000c01380958536059c041c69f0f2a0d0a015c6f70dfa3cd2013c00b004e0f5c07680f1016e03cc025951d07220254a1c8750804f000c387823707ae002c01380f126a2049405b808307160e240158750812b002c1eb818703fa031c10e82170422052c2318451085604e45c58cab15d22fe42c081c324e100ae233802a81070f5c01380fd01e100ae30c85bf03b2177439b402780061c3c1eb800b0f2a193424e802720a237ec038825904220ebc18783e120a201c410a800b04661e541ea85bd0b361ef2013c00b004e04bc0f18070804f000c3ca83d50016564c1a14003810603b41eb800b0006147c2ee83d5004e17cc108802b0536126cae18047077642e417685bd23c500ae01383d5010603b400185dd001604bc01590b90abe0822013c003010601c4013802b801604bc07685dd0a3e0f5c24d848b268616fc1c58312804f01c400582610006020c07685dd2172156400580710d3e147c1d940038382025404180ed046e0f5c005825d0d3e4d5406a833725c20e541c5830105f20df41d080270cce00ac0c4817f0006098e5c2835f156506261688e8681ab0f5c0058c5b032a240c06a801d17820a3457c40d581aa000c0c442098702082212ec1c107ae002c038829b04220c441d794d7053d070604180ed07ae002c0e08799093a0a6c34f83a1077907061eb800b03820a6c12e826187160d3a12ec08303820f5c14d869f00164d0c15783b28383020c9aa81c083a3085c005840107da07420e0c20d00e104be2de85b10b6e16ac097409584360252097c3890751025604a812e837702dc8f540958f76002c041840706f203b42ec87b90bda0f5c19b8095042a181c302825d0d3e0a541d094db0c9e4b8430e92df29ae0e540e082af09420be422884650eb206ea12bc3251da109163bd835281070f5c078824507120e2c0b380b7001604949a88083008e0fb416682170c3a177422f424587ae05ea11ccea91d4e1bac755422f8f5e5222115cd2b001a2eaa0ffc36506d62af2051d117074900962ae8248802708dc00980250145076e18b8f28838b08c411a80f0828b125caff410189aa022c1f240e382ce04dc1b7951c81bb139427b8dae81a7164417940c5863e0cbc05640af8eea0d4a055c4d901ed01b67b3822b1eb9018e352869901e101160a8891880730f5c0ad8918800b001402880450072147c292893080730014809806d0a3e031401c4045800a00e428f92470462123c03685610aae)) (q (ReplayFast.packedGroup 6 0x1b0c0e7803700a2015c3ca80ad01ce126c2f89039018601740f4808104020c641c19249061501760bb81650631015e01b808280a300dc0418033053600b4078876f00e2039c01b86bd0d8609642f8903900a20f0c0ee838c80a303c44108a190f2a0a8a01bc033053603c401682590be21dbc81c8497018617840ef8037078e487c3da80b10f2a014410580e7206a042c4bc831919ce028a028c0b1053605144814037805a00cc12c80f10be21dbc14d903903be12342f08309006e05143da80b10f2a0c6201bc03301e2229410980b10f2a063a019d5bb005900c648c802c805f03a4005821e805b002c140805301d20bac078402b80f60e6a014c04901d60bc40784001804201540008f35005239cc143826d1ece4c7c7864029850a3cd2004c04b05d900064a880311ce6002475c802b00523d9c000815b1ec2015c0168f01023e0084add80e2805700a47b3802d1e020004141802e805300b478080511ce609fc0198001001200a401680511ce619247ae86351d463c0401b8eb90056109c23c87dd25f5014602e80511ed901760048eb900024c7c786805d02b23d84019864903363d7431a80291d4600b4780803700a6047c060872d095611e405481050fd61fa47f887e11f2a036c69d87b92b75014601986491eba00a4751800102b23d8423c819b00123ae436a84af1a6e3ebc3444033800200bc0048eb900024134786802d1e0200a475180a9023e09a44148f6d0056017448f403182aa0002016c02100aa0004016802f82aa39ca016c02d1ece3d441398f0c805b01cc238402b82b63d82014c151000300040b98f3500023db40168f0d005200ac739402980123ae402e8f3500023db4039826f262e20b437a87db0fda00a47b0402d9e6a199c12f904d26763d4400b86191ce63c04078875104f610da015c6f528663d82014c1531ce6002475c811f1d4602a447e80212776040c0de80788003000478680291ea200a40008f0d1e6a002475c811f1ece00849978e7300ae0a240158ea302ba01d48cf850309fe3ff47ae84290d0a348c16a802e80533cd478080f102ce0b240148f6704fa002475c811f0296054c7398f6100ae038a014c0011e1a03c40b382c901d23c0479a80091d72047c2988e7300ae09ec0a98f610af608fc7ae864920990006014866100123ae402e811f0002054c751807501521a9401687d50fce1412016c0290002054c0b38ea302ae39cc0168f3504de002475c8935083e1402017c7d70fb61f8441d89a501b100060148661000224bc0b340019ec200a40048eb91e6a09440e2811f029639cc137805101d2039406f857b00623c0415c864b1e4618343ea8839000224d41708033005e022c7ae8edd067240741b1835714f2212c5c281b926f100c6137805d006202143ea87d7202a207c09a405180a20b24078405185ee00a67b380291ce63cd40ab8eba80533cd40048eb90cba20b43f687db04e2017408f807300563a8c0ae816701524bec60688fd0206107c7ae81bd03ee3ff428580288057054c75d400982923d8409f8ea300123d7423c84a30042051c79a8d2505b631aa004c147027e01d405e81671ec23cd40e280510cae1bd40158f6d1ece198417886a526263f34807810d001101660458bd88053088c010c3cb00160f5c1ea80210f3a00a40318ea300ea059c7aa8f351eda0b5c16881731ea20bf47868e73067e0954415882d10aa1f6c1d8805906ea107c844829880c70f541eb8f3500421edc3dc81c50016018c078804900fe0ff40d082d714fe00d4522407f87ae3cd40148f6d02a61bd47b0406380160f547aa807f06763d3c0018029004202dc122859b05863dbc3ce83d70796018c7a8824680ff00a401083d5001602dc12287b30aba15bc0e8859b1eda1ee41eb8f3505ae1bd47b0815305f60882031cf551e6a3db4786826d067e09541cf882b06ea21541d8402980421e741ea8f5507ae3cd400583cb00c63c34136833f00fe00a405b82f1053a3ae41ba82530f9a0ec2014c02900fe0f547aa80631e1a0cfc1eb80210f6e1ee40e2800b01e2012406583b504222e9c6868d0f182203fc0c340cb8f72005c0d0838e805301fc1eb83d500c600843d787b70f720714014801d18160d141a68221000615b40d981b902a601240fa8da91ec20424053cd4309ae34ea03fc3d51eaa018c786833f07ae3cd413680210f3a002c1e5807505e23ae4129882b10aa0ec41ba82f480db0dd40058035140a2f22031c0210f561edc1ea83d7001638bc718806300da01d40b386a505ea0ecc2ee80d521f501b603180210f560f5c79a800b1c5e38c416480f11ea23d9c37e8f61092a054c03f406380421ee41eb800b00c63a8c03a82cb003a34ec06b8bb480c70f5c005839105923d84078802b1ea23d9a010c3d7001600840ec80632ae201d407883911ec200ac17b8f6680c70764010800b07ae3cd416882d707aa3d54786833f00c654741c8813f02963d8475c8e73005601741298f67104e20b440f87ed00da3c0412091d71edd01b602480f3014e35f4373406387aa3d5419f81d90042018c00583d71e6a0b4416b8ea300ea059c08e82f10d4a01b475c80cb00ba094c41687ed020a12ac26b86e11ec219840ab850f1ece39cc20f827683b30084031800b07ae3cd416882d71eda05cc37a8f6107223a8c0b3811d05fa) (q (ReplayFast.packedGroup 6 0x3f44390873b1c6d019e02e802500c6022c1078ab706be2e9a031c003041e2c3c1b5835f015a3264681405f80063b04689405d800617d44a0405980060e8a02bc8df0006348a02ac003044d014e001805480a33cc473284271e5d013e001822a808700fc0218166808f000c3e0404580064d1a020c003015613bc271403ba84a01d201bc0031a0500ce0018bd1001a03da016c0031a59009e001951709da13cc02c402580061a9a011c0030f85007e001801f012a0b1c01085e10f2a0d24253402180061f1200fc0750f2a1f1200dc0030445005e001822480233ccc0e18e94801f000c5d5400b8792000e1ea801f0006008400b80110036002c87d838d0b72003c16388e7094d007637786eb1e65003e00583d7004203b401d801f0036000c00b85b9071a43ec008801d0f7a1dec28e82ff004a003c17880d10045003e00f80ed0042002c01880030462003c0ae841d1b52335c04783fe804b007c00d80030042005c87d800b01da0f5c01d80110f7a14742dc838d05de003c0a4801f00361dec2f8800b058e1ecc2ae856f0ad650dc26781990a1d0086001934f004a007c01087bc804b00440014021803e006c1cc80270016007c00d83b90006012411881a107821dec1c9800f02a60b1c40a4003803e0f5c001401f843a003a001c3d5001e00940b38153001604940788021016e006c854800f042e002c00190fb0b720cbc166849f10de007ca6b40258016000c062804f032d00861ea801b015a003c10b800b000643ec2dc802d2b3e0c7c0b381950a6e459c171400f801e000c00583d7018a065c0278167008e04da007c00b058e0094007881b076a547405c85d90c0e127a007c02500160b1c1db890f0022003c03382c700ea0fd41b38274801f009410d800b058e0edc00888e70552243c00582c7001e08f402692e104961864010400f8022002c32a940b0496003c0104025804a002c1638011003600cc00b803708ea0f5c1ea87bd007643ec16c851d044206943a8861928160b9201bc01b07aa0e32019c01b002208c40058049109a0ff41ea81a10f790096005804103460072010c2b100e9005e008801b07ae009c03a838b0016007401d83270f7a17c401086a50766005c2ee82c70089005e1eb802700ea002c01087bd05de003c00b803b0be21a9400d838b0766007417c82cb0bc6009412584d106520c9c00d82f90016192c32b8a2d0816587c050857304d605fc0d58263152231ca012c3d7004e01d400582ef001e0d24178801d06520c9c01284c90ab6102a012c00b0182092a010c01b003a0f5c013807507aa0e2c3de87b30aba0c9c194825b058e002a00ec3d700220074010890f00160ddcaba950f04ea02ec11e402180160044056801d121e0ddc019800b00421cec012403386420cac007873b00160624083401d80a200440058377003600dc0108053003a0c0c05688d3079e00cc5f0808080a70144010803700160b0c15680ad00670704191803305663b4201bc0510016008401b80ad004a0c541738ed105663a0a028c01100160ddc076832106f20442022c00b121e3f8411e403585660002019c161038100c600081131d3d006e00d8031008a00d40198d4c808b006c0188033176d00de74b82b31e5100ce00586b5004100c600883d7003605ea012c1c103b60c5c1598e968037002c01283d7004e00b4008801a805b0c7c027959e804b00b4018801b81da006c019849b093a1ef400584350d3610bc1ea87b3004a0d9a019c01b001610d434d865101fa101c21783d507ae03b43de87b306ce15742ee8249091e216c183805f0dfa04e200dc02707ae206c00d8651001603f41bc80ed06660ddc088819e8037194400580fd103610d434d842f0462013400d87bd00160f5c32880fd07aa0c1c0b684350d3610bc07687b30ad61d04019401b87ae002c20d8aed07aa03b42228165003608441068203032601a4af2401b87ae002c1ea84190036166c0778035175201b41d38b6c80372ca401a801d003500ce00581b5006634745da87691382463a019c035152500c601383d7001611fc02780c4805b03b400585e107ae1e44008801320a20e5416282af268603d200dc0c91751004e0098031005a009c00d402d806e004e01986c3006200b402287950f22014c02b84970936039c070805100ba42fc2288099011e004c6d4405d805a00c401986c30f2a1e4402b805d008a17840314051a1521494028833080c7038407384972152054409f8259180a0cc40288063041608140b48497021e004c4bc406383d205a410095491ff6538a02ec04500ae00cc24d849700a61e443ca86c3006242a401682190f6a4e1c0098151027e052c12c8c0525d20224198805103f61b9a02bc02d2b760a6a029c02d2b7600cc3c88045006242a4016829b04b2017403890390d121e54073943d0f22014424d90bf00a6535c3f14051a15205940284053a15207ac0c1805182ee0cd2022c02d03c600cc3c88795006200b42f08919028a570c3f1403381e2014c022802c806300c405680510066015c2fa8219030207fa018c0ad00a200b42f080630f2a1e44018807b072e3bcc12b8c5880f7051414d406381e200c6028803080bb0a6c24b80f080af014401987c280a302b401b8795004e567a01bc09f005900ce3db876f018600b42f08033053603c403882590d7a) (ReplayFast.packedGroup 6 0x11ec35b803301c2027c69c81d526cd020606d8e8e8023178400880592a3a0b4c74782a9002300440a8801105aa054c798406fa38a190c0b6871700dd00462ed85e105aa004423d807f8f323a540ad8ea8802301f42ba808b002217845d7407d8bb6177c03b816d00fa177c5d9407d8116028c006899312c901de2ed85df00ee01f403f808b001a028a03fc07d0416177c2f080771a72176c5f4885d158a00462e085fd115a231435b82d5276a0044211407d8bbe178403b8d390bb6170403e8be910ba17f445688c50d6e0b549da870500231b5433987990472056c008407d8bbe25942f08d390bb6170404581d5014612e42fe40778f2e01bc0ad8e9e80df177c2f0879902ce491c11e406b81ce2eda033c21900b1018e2c9805680b7199433084cc80a3170c8e6404b840e01ac3d9404982a20aa2023cbb1011601fa00ec11f0551002638f8800800706440018009003a012c24d864f080a0f14079805b016a02e4aff83bf03a605c200ec047003900a603e80a6803b000c02c801d0a9201dc004864500520b5c7068e0b02260cc2014c003003a01dc1fe80090c8a01642a480b30bda036c0288e0b00ae518c1988203022d007600482b50005002600480030052012402382ec8013018c0578003005201bc04082f701fe015c0048047000202f424a84fb0a0e0ed400b8055016a3e1c03385930f5a56cc7e4801c817b011ca8e8002815f0024023800309225472040c029008e111c001406f808e016416b8e0c80c7011c06d4029820a014a004c04700b2000c2a480092a3a0bb40149533073901362d68df505150026001804700b21524059805700120ed40fe4009808e002402c80030a9202cc09983b508c5002602c85490006002402840478202000a00fc0011e6207f415392f11e3d000e0238003009a018c405801f004217843cd40638006000435b802a808f181c023404d80060b1c0b34047800601d4000808102ba0bc40834003808e000c09c800b8cf6014a001c0bd0102052405e808100c61434011804705363d4422084490a1257fc3cc824915da02bc20d900b0f2a1a6421e800b1256229410280030831002e20d829b01f203946e293a71002002c13a804d03ad018e05e804705360f7c33984d10ca21ab4040806300de15cc3018795211256f4247801b004a0fbc0e6842304ea0b54656406f8102011c05e83df0f320a6c031865108362bb484494412b7a11cc285848f003e092400d81c704ea2042031c21300c601ba05ec04705360b1c04080d1008e042c02b80bd05362bb420d815d030a035c497829a81af0d8433086630cca117408480ef01ae1eca085c30700a2042c2138e4d054a398a085ce9d054a3c72068c305017b01dc02382c70535002e068800b0831011e040812b017a02040888493091e142402b804711ce042c1fd8e2d1c4a10a46ef410b9bba388c2148e2a808f181c08882af023a011c34f84932686042a08ec49301f90446aff92f3021f1e6407e40bd8d3e02040fc8057025602be32285092b79020602c8127010202bc087811d0246181c1c08aed017a1e440898444817b01640938607004102be02c81270c0e048c03a80bd0102007c01085e1015e1e6a040c08100b250a4015408180b2048c0408059021e047408895fe823b382c0968de482230164093865102464bcc57695bd0f32044480541138406005a088c2030c0e005a087c2d71cc903b616f80ec821b1dbc3cd401d803a3cdc37c8f6881ff399407f8f3282170e141d541098c0a3672083c10b0df60422080c15100a6052c083800102a6057c086815100a6052c08381531ea21ba400080530216043c73a81011e6d043e37680008217042c798410d82a2014c0a5810482171bbc7b141098dda3cda083c81b04ca4c1c2be4105820a399413f8ef2820b0a1413c8e5882073b6c7ad852b1ed504061378f0e81ff10a479740fd85364d0c15783fa81bf104402b40b18b1e015a055c0df016213e405540f78bea0bcc0b6818d2a5e351a07ac37100a500ae45080988007000c01540ef800606ea076c003203103ae001810081cf000c73040dd80060372072c0030901038e001812881c3000c0b740df800610b206dc003072d036600180f680f3000c03c40d78006184206ac00306a1034600189008197000c6df40c980064ca2062c003136902ee001821e8163000c6da40ab80062a9a054c00317a5028e0018dbc8143000c5eb409f80062f4204cc0031a4902560018d2a811f000c587408980063052042c0031851020e0018ad481030e0414d407f8006349a03dc09900ad01de3d2807188a2015a036c0030f7d01a6133805280c7000c03187c480cf000c3d3822680c71ed4027800300ae018c3da806906ea019c1e6806d22ee1b544a9802a80db13cc2c1807680cf019c03686891ea501b604583c712e101a6001843080cf19e402b406380c61ed400180690d4d018e033808b00c62eda034c06900da082c0338d851fbd01b600180670bea01a402b808b00da19e427992fd086622b446283590e0652b417d406d80ae019c001808b086655bc45688c50bea21a41ac86d512a62e9a034cec100cf000c0338a770426013a033c06300ce083c0274067823e000c489822680c7000c0318d131d82018e02e802500c6019c3c185f1036e1d5488b8c9928e218148088a79045e)))) (q (q (ReplayFast.packedGroup 6 0x144005800700d601840208015009e014c16e867b1e7a1394023800b0162037c04e8d771196015a003c0070082013c02980ed0361001e0208015008a003402885d900f6001c02f93ab0ce600842ea87830016013c05885ed011601b4004912d0ef600dc3a58039007e069402a88010396008c07691950232451201fc3e7009a43c44004023807e008a01cc0350072012c11d902f0945001e045801501121e0c0208045001a01ec02780b100da002446c89bd000e05b4063803701a61e24021918880a30034303808b008200342f680450162013c02982dd002e01640e581c90cf6014470880871e79016600b800d008a02c402c800d008a02c406f805700aa1924341800d008a02c406f8057002e010400a85ed0cc6198402d84c70b6611b4009811480b3010400a808b01120264023898713b22232028c4f10131013e4ad8040808b010400680530cfe07e44614041801a019c00b403b801a01f403a403180620032016c04d270d0096026878c804701046d4401b8d06062c03f40178116005a00ac08b002a005e07a808e802b083c0064013835a01da006c08b012a0054045809f0116013c0098045004a022c04a804f0112006c04c8013001a023c00b81d5004602b402e8083010a008404681cb01020244251802d0076092c11688d11bfa11ba01dc33708ae1c5cacb805e805b185c3228651267601a2012c08b009e006c04c80130a4e0034047806b00c200b400b808d012201640418079004a059a016c08b012a013c04481d51f1e22a440385c92175008e7c788a9100e17240be872703da01ac06380508027022c02780170116013c04a8f8f1156220445385750a2e006c04c85e5001a023c044802d0abe018c1bf80ad0046004c15083e7012600dc01d8003012d024e0d3874b0842226a01dd0f500be530403580610bc201e42538093007500b6050808b012a15d4016908b015a006c006808f01ee027a050c08b012a0034047801b0132001404b805102da0bcc04fc03706ba014a02ec3e710ad009632b805c8037022c04a84ed00a6022c04a85c90bfa006c039808b012a013c044800d011e005445488070eca05b40ea8fc308e6022c293914d015a0d7433d803705e6018c2e581e103f21c5c92381028037022c02780170116025400d8015802a32b200dc08b012a013c04485c90bfa22a4403876502da22ac43c857513da022c006808f00c60164179835d006d003601281bd001a006a043c995010d0276232809c80f3001404b807880eb01d40004077807215c2028c8cd00a21c5c1f38076813b037c2644017823e005a03dc11f0175016603d8058812f03a402c409382b60162048c15500b102360ab8058810b023402c408381260162040c14300b101fe00f81e680a315d4028407d800a03aa00ac00d002901e6002846080ef00141b94075800a57fa037c00506f10186002828080bb107c201405788aa015a02ac44f00ad01361f88056809710e402b4043887e015a020c09100ad00fe04b80568073105402b40358826015a010c0fb0189005600a808b006e00841aa80ac8043022c044805d00d643842fa8078802b17d40108035002a17d401140158bea005403c403581160222004c027001100ce045808506d6020a018c21300b100a63da806a804f175c04e80198e4202b2009c7170e3e01ac00285e105020432008c6491051002e2838056800b000c0c880050016059c021824b000a064400581670caa00140c880270017004405b800300161002008c0c9000600140c880f105fa04c4005801100321e3c7c38400800b000c0148191021e4d54001803f001601640c880110062007c009849709361234026812f05fa158400280610992015c01982d301ba389a019c5b70b6a383c708842508b100c6a8e800b80620644019801101fa002a019c00b000600a6328837a801706440188029001601ba014c191006200e40b3402780ea004420b879a803f08c411a80128023169c2f085db002200cc0138029003e051c8f740278f32177c2f08027248e0044020804b00aa015c03784251d3a00d4797406f9e6600d475040558bc2004400180330b4e176c0a191ef0051012e001814b00650106013803985fa000a019c7990bbe17840139247002213442ed85a900b2547401980570552015403a859300720bf409087a1089e005c025802280730164019805709a2491c02a8593089a1044029836d008100ce27a84eb01b1009e3cc80110bb617840138059015613c404581bf01b1009e00885db0bc2169c01381670063052c001402789a200a400f926323de4f740a08178803f015c01384e901b1004600880c7003e1e64018803902cd00c600f80390bbe178492380110f32007c2ed80030f2e055c063816b1462038c11e401f8f3200440638191006100462f080112a3a1e64001814d029e007a008c033055200cc16780110bb6177c2f085c10b4e01bc42e809f01424a8c35b88a9115a21ec462848509061c0422d80570daa4994054406f80660b3c03f85db0bbe178423d86b71a7217842e08575014605b403b403381021e642ef85e1006200442ed85c1006601f442e809f014201bc95180571152140c43d915b015101f6040807d0f3217842ef85db0022059c9238e9d0f2e07042e085290a560254051c00d254649c446d88a901c2167c43d8cba8067) (ReplayFast.packedGroup 4 0x2403585890a3e17642f68019259a2654311927710ea05b40b190eb004e236200cc0110cf201ac02f8007015a1c847b590051e9a0c5446c4011800e00440064015801a004e003819c801300340038009002317d43da811a8013003400485d70b12001c2f6806b01aa00ac35980ad278200044748e03281a20347024009800e02b4004808b100244cc44988e527820262004c00d000e17d4014811a800b582404440038076001403585d5000e003435a800100de000c01880670066075400488e9101a07bc0b68a2710ea2002004c005000e01ac00c94aa8007001403586b5000601cc0678009001a0b5c0678005000e01ac35a800100de4724045802d01963ce40248ea480130b5c27b867902762324a9b4007801a0104003800905ae13dc00e93bc8013001c01d800700060104067800d00160b5c00e93bd1d1e139409e809d008d001e0208015008a013c028807b000e01ac030840d0012006c00f8061001a1ed400585d9016217b40299439014a0b749618011227600840098023035208ec7fa8da8804701844ca8687205602fc3cd401181be3644008918280370024028800700d600343da80450016010400a807b009e02c42f681af00a650e400d82dd006a19843a080612276006c4ca80219c22026c70b401b80c2006a004c00d008a)) (q (ReplayFast.packedGroup 3 0x4400680090bb2000c00380c3281e49dc8298739200a073c16c802109fa119401784a08043001c4d9800b0002005400685890a3e17b4066857114d2339ca38401f801a002c33c801d9186019a00dc00b0a3e003400485d90bda001c0088589259a265493b8163038e43aa005c00d0012176400380110b1200b493b8779000e00340048025009a002c045807103960066056836b011d00060068009002201ac02f8001005a24840124001802201ac02f87690baa003400485890a4e176423986790b06006431a94db293a1c341fc865500021c5c7ad8eff0d5e45fc1ed8229007a1d243a2928e8033001c008805f001a) (q (ReplayFast.packedGroup 2 0x1ed4107880100d615e400280ac8003004400680070116002c00090430f1a49dc32992cd003e0062000c00d0012002c33c858900061c3400e800900060fe400685890bb2536c8c18001002a001c0609471258d000e00680090002001c00a81750b12176400d801f000601941e192c68007006c00f8001002a) (ReplayFast.packedGroup 0 0x41b680528003003c0068013001a005c00080070116)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31382 : (runProg 6 (evenMask 217) (s31382,get4 s31382 0) p31382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h23 h28 h30 h56 h60 h64 h78 h80 h84 h87 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31382 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3433,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z750,Z4547,Z750,Z750⟩,⟨Z1780,(R Z5207 u84 84),Z1780,Z1780⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z6366 u30 30) u94 94),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩⟩,⟨⟨Z161,Z3672,Z161,Z161⟩,⟨(R u28 Z1004 28),(R (R Z4824 u23 23) u87 87),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1965,(R Z5350 u84 84),Z1965,Z1965⟩,⟨(R (R Z2675 u120 120) u124 124),Z6906,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z318,(R Z3980 u78 78),Z318,Z318⟩,⟨Z1287,Z4960,Z1287,Z1287⟩,⟨Z2080,(R (R Z5521 u23 23) u87 87),Z2080,Z2080⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7457 u30 30) u94 94),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z483,(R Z4274 u84 84),Z483,Z483⟩,⟨Z1503,(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),Z1503,Z1503⟩,⟨(R u43 Z2249 43),Z5653,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3153,Z7843,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u80 (R Z825 u78 78) 80),Z4648,(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨Z1840,(R (R Z5233 u23 23) u87 87),Z1840,Z1840⟩,⟨(R u113 Z2511 113),(R (R Z6572 u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3735,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1095,Z4854,Z1095,Z1095⟩,⟨Z1991,(R Z5374 u84 84),Z1991,Z1991⟩,⟨(R u113 Z2718 113),(R (R Z7004 u30 30) u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z354,(R Z4052 u78 78),Z354,Z354⟩,⟨(R u28 Z1322 28),Z4980,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5541 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u60 Z2959 60),(R (R Z7600 u30 30) u94 94),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4370 u23 23) u87 87),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1578,(R Z5097 u78 78),Z1578,Z1578⟩,⟨(R u45 Z2311 45),Z5723,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3557,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z907,(R Z4751 u78 78),Z907,Z907⟩,⟨Z1875,Z5259,Z1875,Z1875⟩,⟨(R u49 Z2531 49),Z6638,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3826,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1134,(R Z4913 u78 78),Z1134,Z1134⟩,⟨Z2034,(R (R Z5430 u23 23) u87 87),Z2034,Z2034⟩,⟨Z2770,Z7161,Z2770,Z2770⟩⟩,⟨⟨Z382,Z4100,Z382,Z382⟩,⟨Z1397,Z5003,Z1397,Z1397⟩,⟨Z2206,(R (R Z5566 u23 23) u87 87),Z2206,Z2206⟩,⟨(R Z2998 u124 124),Z7675,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u28 Z573 28),(R (R Z4399 u23 23) u87 87),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1610,(R Z5122 u78 78),Z1610,Z1610⟩,⟨Z2329,Z5789,Z2329,Z2329⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z986 u84 84),(R Z4787 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u45 Z1905 45),(R (R (R Z5327 u23 23) u84 84) u87 87),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2602 113),Z6801,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z277,Z3874,Z277,Z277⟩,⟨(R Z1222 u23 23),(R Z4939 u84 84),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u56 Z2057 56),Z5482,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R Z2834 u120 120),Z7276,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z429,(R Z4166 u78 78),Z429,Z429⟩,⟨(R u28 Z1424 28),Z5042,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u107 Z2232 107),Z5599,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3105,(R (R Z7783 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u109 Z659 109),Z4448,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5166 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2363 109),Z6012,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3454,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z776,Z4562,Z776,Z776⟩,⟨(R u43 Z1789 43),Z5217,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2490 49),(R (R Z6416 u30 30) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z166,Z3683,Z166,Z166⟩,⟨Z1008,Z4828,Z1008,Z1008⟩,⟨Z1972,(R Z5354 u84 84),Z1972,Z1972⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R Z6937 u30 30) u94 94),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z330,Z4000,Z330,Z330⟩,⟨Z1301,(R (R Z4966 u23 23) u87 87),Z1301,Z1301⟩,⟨Z2088,(R (R Z5525 u23 23) u87 87),Z2088,Z2088⟩,⟨Z2916,Z7507,Z2916,Z2916⟩⟩,⟨⟨Z499,(R Z4293 u84 84),Z499,Z499⟩,⟨Z1509,(R (R Z5078 u78 78) u84 84),Z1509,Z1509⟩,⟨(R u107 Z2269 107),Z5663,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3501,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4692,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1853,Z5237,Z1853,Z1853⟩,⟨(R u113 Z2515 113),(R (R Z6581 u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3759,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1101,Z4861,Z1101,Z1101⟩,⟨Z1995,(R Z5381 u84 84),Z1995,Z1995⟩,⟨(R u113 Z2726 113),Z7023,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z360,Z4062,Z360,Z360⟩,⟨Z1342,Z4984,Z1342,Z1342⟩,⟨Z2169,(R (R Z5545 u23 23) u87 87),Z2169,Z2169⟩,⟨Z2978,(R (R Z7634 u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4375 u23 23) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1585,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1585,Z1585⟩,⟨(R u109 Z2316 109),Z5745,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u128 Z3238 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z931 u84 84),(R Z4756 u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1880,Z5267,Z1880,Z1880⟩,⟨(R u113 Z2551 113),Z6713,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z249,Z3832,Z249,Z249⟩,⟨(R Z1145 u94 94),(R Z4921 u84 84),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2044,Z5441,Z2044,Z2044⟩,⟨Z2780,Z7216,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z388 80),(R Z4124 u78 78),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1409 u92 92),Z5012,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2214 43),(R (R Z5575 u23 23) u87 87),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u60 (R u43 Z3007 43) 60),Z7682,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u80 Z596 80),(R (R Z4403 u23 23) u87 87),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1619 u87 87),(R Z5136 u78 78),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u45 Z2333 45),Z5802,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3635,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z992,Z4801,Z992,Z992⟩,⟨(R u109 Z1925 109),(R (R (R Z5331 u23 23) u84 84) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2613 113),Z6827,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z289,Z3878,Z289,Z289⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z4943 u84 84),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u56 Z2061 56),Z5501,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R Z7402 u30 30) u94 94),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4188 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u60 (R u28 Z1428 28) 60),(R (R Z5057 u78 78) u84 84),(R u60 (R u28 Z1428 28) 60),(R u60 (R u28 Z1428 28) 60)⟩,⟨(R u107 Z2237 107),Z5608,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3115 45),(R (R Z7788 u30 30) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z665 u78 78),Z4474,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1742,(R Z5178 u78 78),Z1742,Z1742⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6085,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 Z811 80),Z4588,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u107 Z1815 107),(R (R Z5223 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2499 49),Z6470,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z176,Z3708,Z176,Z176⟩,⟨(R Z1065 u23 23),Z4836,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1982,(R Z5361 u84 84),Z1982,Z1982⟩,⟨(R u49 Z2688 49),Z6976,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z341,Z4010,Z341,Z341⟩,⟨Z1307,(R (R Z4970 u23 23) u87 87),Z1307,Z1307⟩,⟨(R Z2099 u120 120),(R (R Z5531 u23 23) u87 87),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u113 Z2934 113),Z7552,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z506 u78 78),Z4324,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1515 u94 94),(R (R Z5086 u78 78) u84 84),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2275 107),Z5696,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3517,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4733 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1861,Z5241,Z1861,Z1861⟩,⟨(R u113 Z2519 113),(R (R Z6588 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3763,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1108,(R Z4904 u78 78),Z1108,Z1108⟩,⟨Z2017,(R Z5410 u84 84),Z2017,Z2017⟩,⟨(R u56 Z2745 56),Z7101,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z369,(R (R Z4068 u23 23) u87 87),Z369,Z369⟩,⟨(R (R Z1355 u92 92) u94 94),Z4990,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨Z2178,(R (R Z5554 u23 23) u87 87),Z2178,Z2178⟩,⟨Z2990,(R (R Z7654 u30 30) u94 94),Z2990,Z2990⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4379 u23 23) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1594 u23 23),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2321 109),Z5756,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3606,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z936,(R Z4767 u78 78),Z936,Z936⟩,⟨Z1886,Z5275,Z1886,Z1886⟩,⟨(R u113 Z2555 113),(R (R Z6739 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z262,Z3858,Z262,Z262⟩,⟨(R u56 Z1214 56),Z4925,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2049,Z5452,Z2049,Z2049⟩,⟨(R Z2784 u120 120),(R (R Z7229 u30 30) u94 94),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u80 Z393 80),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u28 Z1414 28),Z5016,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u43 Z2223 43),(R (R Z5586 u23 23) u87 87),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3041 107),(R (R Z7703 u30 30) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4417 u23 23) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u80 Z1659 80),(R Z5149 u78 78),(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨(R u45 Z2337 45),Z5830,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3326⟩⟩,⟨⟨⟨Z139,Z3644,Z139,Z139⟩,⟨Z996,(R (R Z4813 u23 23) u87 87),Z996,Z996⟩,⟨Z1939,(R (R (R Z5335 u23 23) u84 84) u87 87),Z1939,Z1939⟩,⟨Z2626,(R (R Z6851 u30 30) u94 94),Z2626,Z2626⟩⟩,⟨⟨(R Z297 u78 78),Z3882,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1255,(R Z4950 u84 84),Z1255,Z1255⟩,⟨(R u56 Z2065 56),(R (R Z5511 u23 23) u87 87),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u56 Z2846 56),Z7417,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z466,Z4224,Z466,Z466⟩,⟨(R u60 (R u28 Z1433 28) 60),(R Z5061 u78 78),(R u60 (R u28 Z1433 28) 60),(R u60 (R u28 Z1433 28) 60)⟩,⟨(R u107 Z2241 107),Z5612,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3137 109),(R (R Z7794 u30 30) u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4492,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1768,(R Z5195 u84 84),Z1768,Z1768⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6186,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u80 Z821 80),Z4616,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u107 Z1828 107),(R (R Z5227 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2507 113),Z6482,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z185,Z3715,Z185,Z185⟩,⟨(R Z1090 u87 87),Z4844,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1986,(R Z5368 u84 84),Z1986,Z1986⟩,⟨(R u113 Z2708 113),Z6990,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4032,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1315,(R (R Z4974 u23 23) u87 87),Z1315,Z1315⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z5535 u23 23) u87 87),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u60 Z2947 60),Z7586,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z511 u78 78),Z4363,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1572,(R Z5091 u78 78),Z1572,Z1572⟩,⟨(R u45 Z2300 45),Z5709,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3545,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z883,Z4739,Z883,Z883⟩,⟨Z1866,Z5249,Z1866,Z1866⟩,⟨(R u49 Z2525 49),(R (R Z6595 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3773,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1127,(R Z4908 u78 78),Z1127,Z1127⟩,⟨Z2022,(R (R Z5421 u23 23) u87 87),Z2022,Z2022⟩,⟨Z2754,(R (R Z7141 u30 30) u94 94),Z2754,Z2754⟩⟩,⟨⟨(R Z378 u16 16),Z4082,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1360,Z4997,Z1360,Z1360⟩,⟨Z2202,(R (R Z5560 u23 23) u87 87),Z2202,Z2202⟩,⟨(R Z2994 u124 124),(R (R Z7658 u30 30) u94 94),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4385 u23 23) u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1602,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1602,Z1602⟩,⟨(R u109 Z2325 109),Z5769,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z960,Z4773,Z960,Z960⟩,⟨Z1890,Z5298,Z1890,Z1890⟩,⟨Z2575,(R (R Z6784 u30 30) u94 94),Z2575,Z2575⟩⟩,⟨⟨Z268,Z3863,Z268,Z268⟩,⟨Z1218,Z4932,Z1218,Z1218⟩,⟨Z2053,Z5473,Z2053,Z2053⟩,⟨(R u56 Z2792 56),(R (R Z7257 u30 30) u94 94),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z398,(R Z4150 u78 78),Z398,Z398⟩,⟨(R u60 (R u28 Z1420 28) 60),Z5030,(R u60 (R u28 Z1420 28) 60),(R u60 (R u28 Z1420 28) 60)⟩,⟨(R u107 Z2227 107),Z5590,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3047 u124 124),(R (R Z7776 u30 30) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u45 Z627 45),Z4430,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1678,(R Z5157 u78 78),Z1678,Z1678⟩,⟨(R u109 Z2357 109),Z5972,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3353⟩⟩,⟨⟨⟨Z156,Z3654,Z156,Z156⟩,⟨(R u28 Z1000 28),(R (R Z4817 u23 23) u87 87),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1956,(R Z5341 u84 84),Z1956,Z1956⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6869,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z302,Z3886,Z302,Z302⟩,⟨Z1281,Z4954,Z1281,Z1281⟩,⟨(R u56 Z2069 56),(R (R Z5515 u23 23) u87 87),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u56 Z2853 56),(R (R Z7453 u30 30) u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z475,(R (R (R Z4257 u23 23) u84 84) u87 87),Z475,Z475⟩,⟨(R Z1489 u30 30),(R Z5066 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z5627,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u109 Z3145 109),Z7834,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z746 u16 16),Z4514,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1774,(R Z5199 u84 84),Z1774,Z1774⟩,⟨(R Z2457 u16 16),(R (R Z6314 u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3434,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z752 80),Z4556,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1781,Z5209,Z1781,Z1781⟩,⟨(R u80 Z2479 80),(R (R Z6368 u30 30) u94 94),(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z162,Z3675,Z162,Z162⟩,⟨Z1005,(R (R Z4825 u23 23) u87 87),Z1005,Z1005⟩,⟨Z1966,(R Z5351 u84 84),Z1966,Z1966⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R Z6908 u30 30) u94 94),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R Z321 u23 23),(R Z3988 u84 84),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1292,Z4961,Z1292,Z1292⟩,⟨Z2082,(R (R Z5522 u23 23) u87 87),Z2082,Z2082⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7459 u30 30) u94 94),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z488,(R Z4276 u84 84),Z488,Z488⟩,⟨Z1504,(R (R Z5075 u78 78) u84 84),Z1504,Z1504⟩,⟨(R u60 (R u43 Z2250 43) 60),Z5654,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3496,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u80 (R Z826 u78 78) 80),Z4656,(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1841,(R (R Z5234 u23 23) u87 87),Z1841,Z1841⟩,⟨(R u113 Z2512 113),(R (R Z6574 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3739,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1096,Z4858,Z1096,Z1096⟩,⟨Z1992,(R Z5376 u84 84),Z1992,Z1992⟩,⟨(R u113 Z2719 113),(R (R Z7005 u30 30) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z356,Z4054,Z356,Z356⟩,⟨(R u28 Z1323 28),Z4981,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5542 u23 23) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u60 Z2960 60),(R (R Z7601 u30 30) u94 94),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4371 u23 23) u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1579,(R Z5101 u78 78),Z1579,Z1579⟩,⟨(R u45 Z2312 45),Z5737,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3560,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z926,(R (R Z4752 u78 78) u84 84),Z926,Z926⟩,⟨Z1876,Z5260,Z1876,Z1876⟩,⟨(R u49 Z2532 49),Z6658,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3828,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1140,(R Z4914 u78 78),Z1140,Z1140⟩,⟨Z2035,Z5431,Z2035,Z2035⟩,⟨Z2777,Z7165,Z2777,Z2777⟩⟩,⟨⟨(R u80 Z384 80),Z4104,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1401,Z5004,Z1401,Z1401⟩,⟨(R u43 Z2210 43),(R (R Z5567 u23 23) u87 87),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2999,Z7678,Z2999,Z2999⟩⟩,⟨⟨(R u28 Z579 28),(R (R Z4400 u23 23) u87 87),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1611,(R Z5125 u78 78),Z1611,Z1611⟩,⟨(R u45 Z2330 45),Z5791,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z988 u87 87),(R Z4788 u84 84),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1913,(R (R (R Z5328 u23 23) u84 84) u87 87),Z1913,Z1913⟩,⟨(R u113 Z2603 113),(R (R Z6809 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z283,Z3875,Z283,Z283⟩,⟨Z1241,(R Z4940 u84 84),Z1241,Z1241⟩,⟨Z2058,Z5483,Z2058,Z2058⟩,⟨(R (R Z2835 u87 87) u120 120),Z7278,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4168 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1425 28),Z5045,(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R u107 Z2233 107),Z5600,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3108 45),(R (R Z7784 u30 30) u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u109 Z660 109),Z4452,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5167 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2381 u78 78),Z6014,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3455,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z808 80),Z4568,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u43 Z1792 43),Z5220,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2492 49),(R (R Z6458 u30 30) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z167,Z3684,Z167,Z167⟩,⟨(R u28 Z1009 28),Z4829,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1975,(R Z5355 u84 84),Z1975,Z1975⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6947,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z331,Z4001,Z331,Z331⟩,⟨Z1304,(R (R Z4967 u23 23) u87 87),Z1304,Z1304⟩,⟨Z2090,(R (R Z5526 u23 23) u87 87),Z2090,Z2090⟩,⟨(R u113 Z2921 113),Z7510,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z500,(R Z4295 u84 84),Z500,Z500⟩,⟨Z1510,(R (R Z5079 u78 78) u84 84),Z1510,Z1510⟩,⟨(R u107 Z2270 107),Z5664,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨Z35,Z3503,Z35,Z35⟩,⟨(R u49 (R u1 Z846 1) 49),Z4704,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1856,Z5238,Z1856,Z1856⟩,⟨(R u113 Z2516 113),(R (R Z6582 u30 30) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3760,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1102,Z4863,Z1102,Z1102⟩,⟨Z1996,(R Z5385 u84 84),Z1996,Z1996⟩,⟨Z2731,Z7024,Z2731,Z2731⟩⟩,⟨⟨Z363,Z4063,Z363,Z363⟩,⟨Z1343,Z4985,Z1343,Z1343⟩,⟨Z2175,(R (R Z5546 u23 23) u87 87),Z2175,Z2175⟩,⟨Z2979,Z7641,Z2979,Z2979⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4376 u23 23) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1588,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1588,Z1588⟩,⟨(R u109 Z2317 109),Z5746,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z932 u84 84),(R Z4757 u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1882,Z5268,Z1882,Z1882⟩,⟨(R u113 Z2552 113),Z6719,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z257,Z3833,Z257,Z257⟩,⟨(R Z1146 u94 94),Z4922,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2046,Z5442,Z2046,Z2046⟩,⟨(R Z2781 u120 120),(R (R Z7218 u30 30) u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4126 u78 78) u84 84),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1410 u92 92),Z5013,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2216 43),(R (R Z5576 u23 23) u87 87),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u60 (R u43 Z3009 43) 60),(R (R Z7697 u30 30) u94 94),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u80 Z602 80),(R (R Z4404 u23 23) u87 87),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1625,(R Z5137 u78 78),Z1625,Z1625⟩,⟨(R u45 Z2334 45),Z5816,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3637,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z993,Z4802,Z993,Z993⟩,⟨(R u109 Z1930 109),(R (R (R Z5332 u23 23) u84 84) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2614 113),(R (R Z6848 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z292,Z3879,Z292,Z292⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R Z4944 u84 84),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨Z2062,Z5508,Z2062,Z2062⟩,⟨(R u56 Z2841 56),Z7405,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z455,Z4193,Z455,Z455⟩,⟨(R u60 (R u28 Z1429 28) 60),(R Z5058 u78 78),(R u60 (R u28 Z1429 28) 60),(R u60 (R u28 Z1429 28) 60)⟩,⟨(R u107 Z2238 107),Z5609,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3121 45),(R (R Z7789 u30 30) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4476,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1754,(R Z5181 u78 78),Z1754,Z1754⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6086,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u80 Z812 80),Z4592,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u107 Z1818 107),(R (R Z5224 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2501 49),Z6474,(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z178,Z3710,Z178,Z178⟩,⟨Z1076,Z4837,Z1076,Z1076⟩,⟨Z1983,(R Z5362 u84 84),Z1983,Z1983⟩,⟨(R u49 Z2693 49),Z6977,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z344,Z4012,Z344,Z344⟩,⟨(R u28 Z1309 28),(R (R Z4971 u23 23) u87 87),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R Z2100 u120 120),(R (R Z5532 u23 23) u87 87),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u113 Z2937 113),Z7554,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4325,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1516 u94 94),(R (R Z5087 u78 78) u84 84),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2277 107),Z5700,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3189⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3519,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4736,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1862,Z5242,Z1862,Z1862⟩,⟨(R u113 Z2521 113),(R (R Z6590 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3764,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1111,(R (R Z4905 u78 78) u84 84),Z1111,Z1111⟩,⟨Z2018,(R (R Z5418 u23 23) u87 87),Z2018,Z2018⟩,⟨(R u56 Z2748 56),(R (R Z7109 u30 30) u94 94),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z372,Z4072,Z372,Z372⟩,⟨(R (R Z1356 u92 92) u94 94),Z4991,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2194,(R (R Z5557 u23 23) u87 87),Z2194,Z2194⟩,⟨Z2991,(R (R Z7655 u30 30) u94 94),Z2991,Z2991⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4380 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1597 u23 23),(R (R (R Z5109 u23 23) u78 78) u87 87),(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u109 Z2322 109),Z5761,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3263⟩⟩,⟨⟨⟨Z87,Z3609,Z87,Z87⟩,⟨(R Z957 u23 23),(R (R Z4770 u23 23) u87 87),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1887,Z5283,Z1887,Z1887⟩,⟨(R u113 Z2556 113),Z6745,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z263,Z3859,Z263,Z263⟩,⟨Z1215,Z4926,Z1215,Z1215⟩,⟨Z2050,Z5459,Z2050,Z2050⟩,⟨(R Z2786 u120 120),Z7233,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u80 Z394 80),(R Z4140 u78 78),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u28 Z1416 28),Z5022,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u43 Z2224 43),Z5587,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3042 107),(R (R Z7771 u30 30) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z618,(R (R Z4419 u23 23) u87 87),Z618,Z618⟩,⟨(R u128 Z1660 128),(R Z5150 u78 78),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u45 Z2338 45),Z5838,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3327⟩⟩,⟨⟨⟨Z141,Z3645,Z141,Z141⟩,⟨(R u28 Z997 28),(R (R Z4814 u23 23) u87 87),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1943,(R (R (R Z5338 u23 23) u84 84) u87 87),Z1943,Z1943⟩,⟨Z2628,(R (R Z6852 u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨(R Z298 u78 78),Z3883,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1267,(R Z4951 u84 84),Z1267,Z1267⟩,⟨(R u56 Z2066 56),(R (R Z5512 u23 23) u87 87),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u56 Z2847 56),(R (R Z7425 u30 30) u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z470,Z4232,Z470,Z470⟩,⟨(R u28 Z1434 28),(R Z5062 u78 78),(R u28 Z1434 28),(R u28 Z1434 28)⟩,⟨Z2242,Z5615,Z2242,Z2242⟩,⟨(R u109 Z3139 109),Z7818,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z696 u30 30),Z4496,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1770,(R Z5196 u84 84),Z1770,Z1770⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6198 u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u80 Z822 80),Z4620,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u107 Z1830 107),(R (R Z5228 u23 23) u87 87),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2508 113),Z6486,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3716,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1091 u87 87),Z4847,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1988,(R Z5371 u84 84),Z1988,Z1988⟩,⟨(R u113 Z2712 113),(R (R Z7001 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4042,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1316,(R (R Z4977 u23 23) u87 87),Z1316,Z1316⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5536 u23 23) u87 87),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u60 Z2949 60),(R (R Z7597 u30 30) u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z512,Z4364,Z512,Z512⟩,⟨Z1573,(R Z5093 u78 78),Z1573,Z1573⟩,⟨(R u45 Z2301 45),Z5710,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3550,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z894,Z4740,Z894,Z894⟩,⟨Z1867,Z5250,Z1867,Z1867⟩,⟨(R u49 Z2526 49),Z6618,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3813,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1128,(R Z4910 u78 78),Z1128,Z1128⟩,⟨Z2028,(R (R Z5425 u23 23) u87 87),Z2028,Z2028⟩,⟨Z2759,(R (R Z7143 u30 30) u94 94),Z2759,Z2759⟩⟩,⟨⟨(R Z379 u16 16),Z4084,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u28 Z1361 28),Z5000,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨Z2203,(R (R Z5561 u23 23) u87 87),Z2203,Z2203⟩,⟨(R Z2995 u124 124),Z7668,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z559,(R (R Z4388 u23 23) u87 87),Z559,Z559⟩,⟨Z1604,(R Z5115 u78 78),Z1604,Z1604⟩,⟨(R u109 Z2326 109),Z5773,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3615,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z982,Z4774,Z982,Z982⟩,⟨(R u45 Z1892 45),Z5301,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2578 49),Z6788,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z270,Z3866,Z270,Z270⟩,⟨(R u56 Z1219 56),Z4935,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2054,Z5474,Z2054,Z2054⟩,⟨(R u56 Z2795 56),(R (R Z7260 u30 30) u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u80 Z399 80),(R Z4152 u78 78),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u28 Z1421 28),Z5034,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u107 Z2228 107),Z5593,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u60 (R u28 Z3056 28) 60),(R (R Z7777 u30 30) u94 94),(R u60 (R u28 Z3056 28) 60),(R u60 (R u28 Z3056 28) 60)⟩⟩,⟨⟨(R u45 Z628 45),Z4432,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5158 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2358 109),Z5984,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3357⟩⟩,⟨⟨⟨Z158,Z3665,Z158,Z158⟩,⟨Z1001,(R (R Z4818 u23 23) u87 87),Z1001,Z1001⟩,⟨Z1959,(R Z5342 u84 84),Z1959,Z1959⟩,⟨(R u60 (R u56 Z2646 56) 60),Z6889,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z305,Z3898,Z305,Z305⟩,⟨Z1283,Z4955,Z1283,Z1283⟩,⟨Z2076,(R (R Z5516 u23 23) u87 87),Z2076,Z2076⟩,⟨(R u56 Z2856 56),(R (R Z7454 u30 30) u94 94),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z477,(R (R (R Z4259 u23 23) u84 84) u87 87),Z477,Z477⟩,⟨(R Z1490 u30 30),(R Z5067 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2246 43),Z5633,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3147 109),Z7835,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z747 u16 16),Z4516,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1775,(R Z5200 u84 84),Z1775,Z1775⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6316 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3451,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 Z753 80),Z4558,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1782,Z5210,Z1782,Z1782⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6382,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩⟩,⟨⟨Z164,Z3677,Z164,Z164⟩,⟨(R u28 Z1006 28),Z4826,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1967,(R Z5352 u84 84),Z1967,Z1967⟩,⟨(R (R Z2677 u84 84) u120 120),Z6915,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z323 u23 23),Z3989,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1293,Z4964,Z1293,Z1293⟩,⟨Z2084,(R (R Z5523 u23 23) u87 87),Z2084,Z2084⟩,⟨(R (R u56 Z2866 56) u64 64),Z7474,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z489,(R Z4284 u84 84),Z489,Z489⟩,⟨Z1506,(R (R Z5076 u78 78) u84 84),Z1506,Z1506⟩,⟨(R u43 Z2251 43),Z5655,(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3498,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u80 (R Z827 u78 78) 80),Z4676,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1849,Z5235,Z1849,Z1849⟩,⟨(R u113 Z2513 113),(R (R Z6576 u30 30) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3756,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1098,Z4859,Z1098,Z1098⟩,⟨Z1993,(R Z5377 u84 84),Z1993,Z1993⟩,⟨(R u113 Z2720 113),(R (R Z7007 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z357,(R Z4060 u84 84),Z357,Z357⟩,⟨Z1327,Z4982,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5543 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u60 Z2962 60),(R (R Z7603 u30 30) u94 94),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4372 u23 23) u87 87),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1582,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1582,Z1582⟩,⟨(R u109 Z2314 109),Z5738,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3582,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z927,(R (R (R Z4754 u23 23) u78 78) u87 87),Z927,Z927⟩,⟨Z1877,Z5263,Z1877,Z1877⟩,⟨(R u113 Z2549 113),Z6677,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z244,Z3829,Z244,Z244⟩,⟨(R Z1142 u94 94),(R Z4915 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2041,Z5432,Z2041,Z2041⟩,⟨Z2778,Z7170,Z2778,Z2778⟩⟩,⟨⟨Z386,Z4116,Z386,Z386⟩,⟨(R Z1407 u92 92),Z5007,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2212 43),(R (R Z5571 u23 23) u87 87),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u60 (R u43 Z3002 43) 60),Z7679,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4401 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1614,(R Z5127 u78 78),Z1614,Z1614⟩,⟨(R u45 Z2331 45),Z5796,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3632,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z990,(R Z4789 u84 84),Z990,Z990⟩,⟨(R u109 Z1918 109),(R (R (R Z5329 u23 23) u84 84) u87 87),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2604 113),(R (R Z6820 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z285,Z3876,Z285,Z285⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),(R Z4941 u84 84),(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨(R u56 Z2059 56),Z5489,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R (R Z2836 u87 87) u120 120),Z7280,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4172 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u60 (R u28 Z1426 28) 60),Z5049,(R u60 (R u28 Z1426 28) 60),(R u60 (R u28 Z1426 28) 60)⟩,⟨(R u107 Z2234 107),Z5601,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3111 45),(R (R Z7785 u30 30) u94 94),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u109 Z663 109),Z4464,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5170 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6066 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3456,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z809 80),Z4572,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u43 Z1793 43),Z5221,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2495 49),(R (R Z6460 u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z172,Z3688,Z172,Z172⟩,⟨Z1012,Z4831,Z1012,Z1012⟩,⟨Z1979,(R Z5356 u84 84),Z1979,Z1979⟩,⟨(R u49 Z2682 49),(R (R Z6962 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z333,Z4003,Z333,Z333⟩,⟨Z1305,(R (R Z4968 u23 23) u87 87),Z1305,Z1305⟩,⟨Z2093,(R (R Z5527 u23 23) u87 87),Z2093,Z2093⟩,⟨(R u113 Z2924 113),(R (R Z7535 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z501,(R Z4308 u84 84),Z501,Z501⟩,⟨(R Z1513 u94 94),(R (R Z5080 u78 78) u84 84),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2272 107),Z5665,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3505,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4708,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1858,Z5239,Z1858,Z1858⟩,⟨(R u113 Z2517 113),(R (R Z6584 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3761,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1105,Z4897,Z1105,Z1105⟩,⟨Z1999,(R Z5388 u84 84),Z1999,Z1999⟩,⟨Z2734,Z7027,Z2734,Z2734⟩⟩,⟨⟨Z365,Z4064,Z365,Z365⟩,⟨Z1353,Z4986,Z1353,Z1353⟩,⟨Z2176,(R (R Z5549 u23 23) u87 87),Z2176,Z2176⟩,⟨Z2982,(R (R Z7652 u30 30) u94 94),Z2982,Z2982⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4377 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1591,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1591,Z1591⟩,⟨(R u109 Z2319 109),Z5753,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z933 u84 84),(R Z4758 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1884,Z5269,Z1884,Z1884⟩,⟨(R u113 Z2553 113),(R (R Z6722 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z258,Z3835,Z258,Z258⟩,⟨(R Z1147 u94 94),(R (R Z4923 u23 23) u87 87),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2047,Z5446,Z2047,Z2047⟩,⟨(R Z2782 u120 120),Z7225,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z391,(R (R Z4128 u78 78) u84 84),Z391,Z391⟩,⟨(R Z1411 u92 92),Z5014,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2218 43),(R (R Z5579 u23 23) u87 87),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3018 43),(R (R Z7700 u30 30) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u80 Z604 80),(R (R Z4414 u23 23) u87 87),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u28 Z1630 28),(R Z5139 u78 78),(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u45 Z2335 45),Z5818,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3639,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u28 Z994 28),Z4811,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨(R u109 Z1931 109),(R (R (R Z5333 u23 23) u84 84) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2616 113),(R (R Z6849 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3880,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z4946 u84 84),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u56 Z2063 56),(R (R Z5509 u23 23) u87 87),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u56 Z2843 56),Z7406,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z459,(R (R Z4200 u23 23) u87 87),Z459,Z459⟩,⟨(R u60 (R u28 Z1431 28) 60),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u60 (R u28 Z1431 28) 60),(R u60 (R u28 Z1431 28) 60)⟩,⟨(R u107 Z2239 107),Z5610,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3125 45),(R (R Z7791 u30 30) u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z693 u16 16),Z4480,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1755,(R Z5185 u78 78),Z1755,Z1755⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6134 u30 30) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u80 Z813 80),Z4600,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u107 Z1819 107),(R (R Z5225 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2505 49),Z6476,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z180,Z3712,Z180,Z180⟩,⟨Z1077,Z4838,Z1077,Z1077⟩,⟨Z1984,(R Z5363 u84 84),Z1984,Z1984⟩,⟨(R u49 Z2694 49),Z6978,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z347 u87 87),Z4016,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u28 Z1310 28),(R (R Z4972 u23 23) u87 87),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R Z2101 u120 120),(R (R Z5533 u23 23) u87 87),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2942,(R (R Z7569 u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R Z508 u78 78),Z4361,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1517 u94 94),(R (R (R Z5088 u23 23) u78 78) u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R Z2294 u124 124),Z5701,(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3521,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4737 u23 23) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1863,Z5245,Z1863,Z1863⟩,⟨Z2522,(R (R Z6593 u30 30) u94 94),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z225 65),Z3765,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1114,(R Z4906 u78 78),Z1114,Z1114⟩,⟨Z2020,(R (R Z5419 u23 23) u87 87),Z2020,Z2020⟩,⟨(R u56 Z2749 56),Z7112,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z375 u16 16),Z4076,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1358 u94 94),Z4992,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2199,(R (R Z5558 u23 23) u87 87),Z2199,Z2199⟩,⟨Z2992,(R (R Z7656 u30 30) u94 94),Z2992,Z2992⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4382 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1599,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1599,Z1599⟩,⟨(R u109 Z2323 109),Z5763,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨Z88,Z3610,Z88,Z88⟩,⟨(R Z958 u23 23),Z4771,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1888,Z5284,Z1888,Z1888⟩,⟨(R u113 Z2557 113),Z6779,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z265,Z3860,Z265,Z265⟩,⟨(R u56 Z1216 56),Z4927,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2051,Z5462,Z2051,Z2051⟩,⟨Z2787,Z7236,Z2787,Z2787⟩⟩,⟨⟨(R u80 Z396 80),(R Z4142 u78 78),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u60 (R u28 Z1417 28) 60),Z5023,(R u60 (R u28 Z1417 28) 60),(R u60 (R u28 Z1417 28) 60)⟩,⟨(R u43 Z2225 43),Z5588,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3044 107),(R (R Z7772 u30 30) u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4420 u23 23) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u128 (R u80 Z1661 80) 128),(R Z5151 u78 78),(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,⟨(R u45 Z2339 45),Z5855,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3351⟩⟩,⟨⟨⟨Z150,Z3651,Z150,Z150⟩,⟨(R u28 Z998 28),(R (R Z4815 u23 23) u87 87),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1950,(R (R (R Z5339 u23 23) u84 84) u87 87),Z1950,Z1950⟩,⟨(R u60 (R u56 Z2633 56) 60),(R (R Z6853 u30 30) u94 94),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R Z299 u78 78),Z3884,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1276,(R (R Z4952 u23 23) u87 87),Z1276,Z1276⟩,⟨Z2067,(R (R Z5513 u23 23) u87 87),Z2067,Z2067⟩,⟨(R u56 Z2850 56),Z7429,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z471,Z4248,Z471,Z471⟩,⟨Z1466,(R Z5064 u78 78),Z1466,Z1466⟩,⟨(R u43 Z2243 43),Z5616,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3141 109),Z7821,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4508,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1771,(R Z5197 u84 84),Z1771,Z1771⟩,⟨Z2435,Z6296,Z2435,Z2435⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3488,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u80 Z823 80),Z4628,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1833,(R (R Z5229 u23 23) u87 87),Z1833,Z1833⟩,⟨(R u113 Z2509 113),(R (R Z6498 u30 30) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z189,Z3719,Z189,Z189⟩,⟨Z1093,Z4849,Z1093,Z1093⟩,⟨Z1989,(R Z5372 u84 84),Z1989,Z1989⟩,⟨(R u113 Z2713 113),(R (R Z7002 u30 30) u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4044,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1317,(R (R Z4978 u23 23) u87 87),Z1317,Z1317⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5537 u23 23) u87 87),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u60 Z2957 60),(R (R Z7598 u30 30) u94 94),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u43 Z516 43),Z4365,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1575,(R Z5094 u78 78),Z1575,Z1575⟩,⟨(R u45 Z2309 45),Z5711,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3553,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z904,Z4743,Z904,Z904⟩,⟨Z1869,Z5256,Z1869,Z1869⟩,⟨(R u49 Z2528 49),Z6620,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3816,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,(R Z4911 u78 78),Z1131,Z1131⟩,⟨Z2029,(R (R Z5426 u23 23) u87 87),Z2029,Z2029⟩,⟨Z2768,Z7158,Z2768,Z2768⟩⟩,⟨⟨Z380,Z4088,Z380,Z380⟩,⟨(R u28 Z1362 28),Z5001,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨Z2204,(R (R Z5564 u23 23) u87 87),Z2204,Z2204⟩,⟨(R Z2996 u124 124),Z7673,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z565,(R (R Z4392 u23 23) u87 87),Z565,Z565⟩,⟨Z1605,(R Z5116 u78 78),Z1605,Z1605⟩,⟨(R u109 Z2327 109),Z5774,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3616,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z984 u84 84) u87 87),Z4782,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u45 Z1898 45),Z5305,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2579 49),Z6794,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z272,Z3868,Z272,Z272⟩,⟨(R u56 Z1220 56),Z4936,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u56 Z2055 56),Z5476,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2827,(R (R Z7261 u30 30) u94 94),Z2827,Z2827⟩⟩,⟨⟨Z402,(R Z4156 u78 78),Z402,Z402⟩,⟨(R u60 (R u28 Z1422 28) 60),Z5035,(R u60 (R u28 Z1422 28) 60),(R u60 (R u28 Z1422 28) 60)⟩,⟨(R u107 Z2229 107),Z5596,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u60 (R u28 Z3067 28) 60),(R (R Z7778 u30 30) u94 94),(R u60 (R u28 Z3067 28) 60),(R u60 (R u28 Z3067 28) 60)⟩⟩,⟨⟨(R u45 Z634 45),Z4436,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5160 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2360 109),(R (R Z5994 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3359⟩⟩,⟨⟨⟨Z159,Z3668,Z159,Z159⟩,⟨Z1002,(R (R Z4820 u23 23) u87 87),Z1002,Z1002⟩,⟨Z1962,(R Z5343 u84 84),Z1962,Z1962⟩,⟨(R u56 Z2647 56),(R (R Z6892 u30 30) u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z309,Z3926,Z309,Z309⟩,⟨Z1284,Z4957,Z1284,Z1284⟩,⟨Z2077,(R (R Z5519 u23 23) u87 87),Z2077,Z2077⟩,⟨(R u56 Z2859 56),(R (R Z7455 u30 30) u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z478,(R (R (R Z4260 u23 23) u84 84) u87 87),Z478,Z478⟩,⟨(R Z1491 u30 30),(R Z5068 u78 78),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u43 Z2247 43),Z5638,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3150 109),Z7837,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z748 u16 16),Z4536,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1777,(R Z5203 u84 84),Z1777,Z1777⟩,⟨(R (R Z2459 u16 16) u64 64),Z6332,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3452,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 Z758 80),Z4560,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1784,Z5211,Z1784,Z1784⟩,⟨(R u128 (R u80 Z2481 80) 128),(R (R Z6414 u30 30) u94 94),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩⟩,⟨⟨Z165,Z3680,Z165,Z165⟩,⟨(R u28 Z1007 28),Z4827,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1969,(R Z5353 u84 84),Z1969,Z1969⟩,⟨(R (R Z2678 u84 84) u124 124),Z6934,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z328,(R (R Z3996 u23 23) u87 87),Z328,Z328⟩,⟨Z1299,Z4965,Z1299,Z1299⟩,⟨Z2086,(R (R Z5524 u23 23) u87 87),Z2086,Z2086⟩,⟨(R u49 Z2902 49),(R (R Z7503 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z495,(R Z4292 u84 84),Z495,Z495⟩,⟨Z1507,(R (R Z5077 u78 78) u84 84),Z1507,Z1507⟩,⟨(R u60 (R u43 Z2252 43) 60),Z5658,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3500,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u80 (R Z829 u78 78) 80),Z4688,(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨Z1850,Z5236,Z1850,Z1850⟩,⟨(R u113 Z2514 113),(R (R Z6578 u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z194,Z3758,Z194,Z194⟩,⟨Z1099,Z4860,Z1099,Z1099⟩,⟨Z1994,(R Z5380 u84 84),Z1994,Z1994⟩,⟨(R u113 Z2725 113),Z7022,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z359,Z4061,Z359,Z359⟩,⟨Z1341,Z4983,Z1341,Z1341⟩,⟨Z2155,(R (R Z5544 u23 23) u87 87),Z2155,Z2155⟩,⟨Z2965,Z7621,Z2965,Z2965⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4373 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1584,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1584,Z1584⟩,⟨(R u109 Z2315 109),Z5741,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3237⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3585,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z930 u84 84),(R Z4755 u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1879,Z5266,Z1879,Z1879⟩,⟨(R u113 Z2550 113),Z6694,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z247,Z3830,Z247,Z247⟩,⟨(R Z1143 u94 94),(R Z4919 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2043,Z5438,Z2043,Z2043⟩,⟨Z2779,(R (R Z7193 u30 30) u94 94),Z2779,Z2779⟩⟩,⟨⟨(R u80 Z387 80),Z4120,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R Z1408 u92 92),Z5010,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2213 43),(R (R Z5572 u23 23) u87 87),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7680,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u80 Z592 80),(R (R Z4402 u23 23) u87 87),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1617,(R Z5133 u78 78),Z1617,Z1617⟩,⟨(R u45 Z2332 45),Z5797,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3633,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u28 Z991 28),(R Z4797 u84 84),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u109 Z1924 109),(R (R (R Z5330 u23 23) u84 84) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2605 113),Z6824,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z286,Z3877,Z286,Z286⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R Z4942 u84 84),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2060,Z5494,Z2060,Z2060⟩,⟨(R (R Z2837 u87 87) u120 120),Z7399,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4184 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 Z1427 28),Z5056,(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨(R u107 Z2235 107),Z5606,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3113 45),(R (R Z7787 u30 30) u94 94),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u109 Z664 109),Z4468,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1731,(R Z5173 u78 78),Z1731,Z1731⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6068 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3458,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 Z810 80),Z4584,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1807,(R (R Z5222 u23 23) u87 87),Z1807,Z1807⟩,⟨(R u49 Z2496 49),Z6466,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z174,Z3707,Z174,Z174⟩,⟨Z1042,Z4833,Z1042,Z1042⟩,⟨Z1981,(R Z5358 u84 84),Z1981,Z1981⟩,⟨(R u49 Z2687 49),(R (R Z6973 u30 30) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z335,Z4004,Z335,Z335⟩,⟨Z1306,(R (R Z4969 u23 23) u87 87),Z1306,Z1306⟩,⟨(R Z2096 u120 120),(R (R Z5530 u23 23) u87 87),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u113 Z2928 113),(R (R Z7536 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z505,(R (R Z4316 u23 23) u87 87),Z505,Z505⟩,⟨(R Z1514 u94 94),(R (R Z5083 u78 78) u84 84),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2273 107),Z5678,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u128 Z3185 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3510,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4732,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1859,Z5240,Z1859,Z1859⟩,⟨(R u113 Z2518 113),(R (R Z6586 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3762,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1107,Z4903,Z1107,Z1107⟩,⟨Z2006,(R Z5403 u84 84),Z2006,Z2006⟩,⟨(R u56 Z2736 56),Z7089,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z366,(R (R Z4066 u23 23) u87 87),Z366,Z366⟩,⟨(R (R Z1354 u92 92) u94 94),Z4989,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2177,(R (R Z5550 u23 23) u87 87),Z2177,Z2177⟩,⟨Z2989,(R (R Z7653 u30 30) u94 94),Z2989,Z2989⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4378 u23 23) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1593 u23 23),(R (R (R Z5107 u23 23) u78 78) u87 87),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2320 109),Z5754,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3596,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z934,(R Z4760 u78 78),Z934,Z934⟩,⟨Z1885,Z5271,Z1885,Z1885⟩,⟨(R u113 Z2554 113),Z6736,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z261,Z3854,Z261,Z261⟩,⟨Z1201,Z4924,Z1201,Z1201⟩,⟨Z2048,Z5449,Z2048,Z2048⟩,⟨(R Z2783 u120 120),Z7227,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z392,(R (R (R Z4134 u23 23) u78 78) u87 87),Z392,Z392⟩,⟨Z1412,Z5015,Z1412,Z1412⟩,⟨(R u43 Z2222 43),(R (R Z5580 u23 23) u87 87),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3037 107),(R (R Z7701 u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u80 Z609 80),(R (R Z4416 u23 23) u87 87),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5143 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2336 45),Z5823,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z995,Z4812,Z995,Z995⟩,⟨(R u109 Z1936 109),(R (R (R Z5334 u23 23) u84 84) u87 87),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2617 113),(R (R Z6850 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3881,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1254,(R Z4947 u84 84),Z1254,Z1254⟩,⟨Z2064,(R (R Z5510 u23 23) u87 87),Z2064,Z2064⟩,⟨(R u56 Z2844 56),(R (R Z7414 u30 30) u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z460,Z4210,Z460,Z460⟩,⟨(R u60 (R u28 Z1432 28) 60),(R Z5060 u78 78),(R u60 (R u28 Z1432 28) 60),(R u60 (R u28 Z1432 28) 60)⟩,⟨(R u107 Z2240 107),Z5611,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3134 109),(R (R Z7792 u30 30) u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4484,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1756,(R (R (R Z5194 u23 23) u84 84) u87 87),Z1756,Z1756⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6178,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u80 Z820 80),Z4604,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u107 Z1827 107),(R (R Z5226 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2506 113),Z6478,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z182,Z3713,Z182,Z182⟩,⟨(R Z1089 u87 87),Z4839,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1985,(R Z5365 u84 84),Z1985,Z1985⟩,⟨(R u49 Z2700 49),(R (R Z6983 u30 30) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z348,Z4020,Z348,Z348⟩,⟨(R u28 Z1311 28),(R (R Z4973 u23 23) u87 87),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5534 u23 23) u87 87),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2946,(R (R Z7579 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z510 u78 78),Z4362,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1518,(R Z5089 u78 78),Z1518,Z1518⟩,⟨(R u45 Z2299 45),Z5708,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4738,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1864,Z5246,Z1864,Z1864⟩,⟨(R u49 Z2523 49),(R (R Z6594 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3769,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1122,(R (R (R Z4907 u23 23) u78 78) u87 87),Z1122,Z1122⟩,⟨Z2021,(R (R Z5420 u23 23) u87 87),Z2021,Z2021⟩,⟨(R u56 Z2750 56),(R (R Z7139 u30 30) u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z377 u16 16),Z4080,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1359 u92 92) u94 94),Z4994,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨Z2201,(R (R Z5559 u23 23) u87 87),Z2201,Z2201⟩,⟨(R Z2993 u124 124),(R (R Z7657 u30 30) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4384 u23 23) u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1601,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1601,Z1601⟩,⟨(R u109 Z2324 109),Z5766,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z959 u23 23),Z4772,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1889,Z5291,Z1889,Z1889⟩,⟨(R u113 Z2558 113),Z6781,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z267,Z3861,Z267,Z267⟩,⟨(R u56 Z1217 56),Z4929,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 Z2052 56),Z5463,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2789 56),(R (R Z7239 u30 30) u94 94),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u80 Z397 80),(R Z4144 u78 78),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u28 Z1419 28),Z5028,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u107 Z2226 107),Z5589,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3045 107),(R (R Z7774 u30 30) u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u45 Z625 45),Z4424,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u128 (R u80 Z1671 80) 128),(R Z5152 u78 78),(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,⟨(R u109 Z2356 109),Z5962,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3352⟩⟩,⟨⟨⟨Z152,Z3653,Z152,Z152⟩,⟨Z999,(R (R Z4816 u23 23) u87 87),Z999,Z999⟩,⟨Z1955,(R Z5340 u84 84),Z1955,Z1955⟩,⟨(R u60 (R u56 Z2639 56) 60),(R (R Z6854 u30 30) u94 94),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,⟨Z1278,Z4953,Z1278,Z1278⟩,⟨(R u56 Z2068 56),(R (R Z5514 u23 23) u87 87),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u56 Z2852 56),(R (R Z7435 u30 30) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z472,Z4252,Z472,Z472⟩,⟨Z1477,(R Z5065 u78 78),Z1477,Z1477⟩,⟨(R u43 Z2244 43),Z5620,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3143 109),Z7833,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z724,Z4512,Z724,Z724⟩,⟨Z1772,(R Z5198 u84 84),Z1772,Z1772⟩,⟨(R Z2456 u64 64),Z6304,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3489,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u80 (R Z824 u78 78) 80),Z4644,(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨Z1837,(R (R Z5230 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u113 Z2510 113),(R (R Z6570 u30 30) u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3733,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1094 u87 87),Z4850,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1990,(R Z5373 u84 84),Z1990,Z1990⟩,⟨(R u113 Z2714 113),(R (R Z7003 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z353,Z4048,Z353,Z353⟩,⟨(R u28 Z1321 28),Z4979,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5540 u23 23) u87 87),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u60 Z2958 60),(R (R Z7599 u30 30) u94 94),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4369 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1576,(R Z5096 u78 78),Z1576,Z1576⟩,⟨(R u45 Z2310 45),Z5712,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3555,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z906,Z4750,Z906,Z906⟩,⟨Z1873,Z5258,Z1873,Z1873⟩,⟨(R u49 Z2530 49),Z6630,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3823,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1133,(R Z4912 u78 78),Z1133,Z1133⟩,⟨Z2032,(R (R Z5429 u23 23) u87 87),Z2032,Z2032⟩,⟨Z2769,Z7160,Z2769,Z2769⟩⟩,⟨⟨(R u80 Z381 80),Z4092,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u28 Z1365 28),Z5002,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2205,(R (R Z5565 u23 23) u87 87),Z2205,Z2205⟩,⟨Z2997,Z7674,Z2997,Z2997⟩⟩,⟨⟨(R u28 Z568 28),(R (R Z4396 u23 23) u87 87),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1608,(R Z5118 u78 78),Z1608,Z1608⟩,⟨(R u109 Z2328 109),Z5777,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3618,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R (R Z4785 u23 23) u84 84) u87 87),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u45 Z1899 45),(R (R (R Z5313 u23 23) u84 84) u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2588 49),(R (R Z6797 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z276,Z3873,Z276,Z276⟩,⟨(R u56 Z1221 56),(R (R (R Z4938 u23 23) u84 84) u87 87),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2056,Z5481,Z2056,Z2056⟩,⟨Z2830,(R (R Z7263 u30 30) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z414 1),(R Z4160 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u60 (R u28 Z1423 28) 60),Z5041,(R u60 (R u28 Z1423 28) 60),(R u60 (R u28 Z1423 28) 60)⟩,⟨(R u107 Z2230 107),Z5598,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7782 u30 30) u94 94),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4440,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5165 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 Z2361 109),(R (R Z5996 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3372⟩⟩,⟨⟨⟨Z160,Z3670,Z160,Z160⟩,⟨(R u28 Z1003 28),(R (R Z4821 u23 23) u87 87),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1964,(R Z5347 u84 84),Z1964,Z1964⟩,⟨(R u60 Z2648 60),Z6895,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z315,Z3976,Z315,Z315⟩,⟨Z1286,Z4958,Z1286,Z1286⟩,⟨Z2079,(R (R Z5520 u23 23) u87 87),Z2079,Z2079⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7456 u30 30) u94 94),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z480,(R Z4268 u84 84),Z480,Z480⟩,⟨Z1492,(R Z5072 u78 78),Z1492,Z1492⟩,⟨(R u60 (R u43 Z2248 43) 60),Z5645,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u109 Z3151 109),Z7838,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z749 u16 16),Z4545,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1778,(R Z5206 u84 84),Z1778,Z1778⟩,⟨(R (R Z2460 u16 16) u64 64),Z6356,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3418⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31382 ok31382)
