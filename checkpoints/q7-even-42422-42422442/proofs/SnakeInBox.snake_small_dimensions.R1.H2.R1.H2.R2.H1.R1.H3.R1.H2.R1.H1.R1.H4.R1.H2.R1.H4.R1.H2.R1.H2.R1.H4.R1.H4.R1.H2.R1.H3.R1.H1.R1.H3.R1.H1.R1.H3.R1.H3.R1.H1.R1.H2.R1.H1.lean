import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s32771 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440927) (lf 57349) (lf 57349)) (node (lf 12953329823) (lf 1008922877850550356) (lf 12953329823) (lf 12953329823)) (node (lf 46734412161093) (lf 1144019870012129344) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005191840) (lf 134150351650836) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 9740205152082650513412) (lf 3440975) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 128104447402149) (lf 7379562399781945344016) (lf 128104447402149) (lf 128104447402149)) (node (lf 5167996939) (lf 9298167921729048674362) (lf 5167996939) (lf 5167996939)) (node (lf 128108608430249) (lf 12751192112) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113809185431691) (lf 3359103) (lf 113809185431691) (lf 113809185431691)) (node (lf 102816485367955) (lf 918839882200645660) (lf 102816485367955) (lf 102816485367955)) (node (lf 114912858316945) (lf 1004392885984198664) (lf 114912858316945) (lf 114912858316945)) (lf 9224480056519836713138)) (node (node (lf 1237015) (lf 1008898681950724136) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 8265096195010743402526) (lf 1531963) (lf 1531963)) (node (lf 1843417) (lf 14966833214) (lf 1843417) (lf 1843417)) (lf 139104664527069))) (node (node (node (lf 1335443) (lf 3195179) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 1144052854756982908) (lf 1400995) (lf 1400995)) (node (lf 8412670172895966150788) (lf 102266661453876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 1310768) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 3440987) (lf 1006739467) (lf 1006739467)) (node (lf 1342130965958639626) (lf 139647641436176) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 59928551661581) (lf 7822347334334842257472) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 7674701319752812838968) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854093) (lf 9663963152) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864357) (lf 1008922871206674460) (lf 64325255864357) (lf 64325255864357)) (node (lf 942163) (lf 122606285078542) (lf 942163) (lf 942163)) (lf 134706483601589)) (node (node (lf 10805747849) (lf 837768497676632116) (lf 10805747849) (lf 10805747849)) (node (lf 9224227823600260169882) (lf 7822230227550390878248) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1810587) (lf 1099005867393450088) (lf 1810587) (lf 1810587)) (lf 9445881521099734106334))) (node (node (node (lf 11074084997) (lf 3359031) (lf 11074084997) (lf 11074084997)) (node (lf 8412490009117514285188) (lf 6862900443329807499280) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874311) (lf 8265096207105371308084) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906709733) (lf 16375873652) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143932939) (lf 3211625) (lf 42333143932939) (lf 42333143932939)) (node (lf 1062944631225090188) (lf 900812289282998300) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8117504253868195217548) (lf 113263120072776) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639757) (lf 17181868148) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 114909770817679) (lf 107215269134364) (lf 114909770817679) (lf 114909770817679)) (node (lf 134702322458773) (lf 9297915704756752678942) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002017000365523092) (lf 122608701145156) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 206715971371064)) (node (node (lf 1269787) (lf 1008908577555300387) (lf 1269787) (lf 1269787)) (node (lf 17114341567) (lf 8265006128515753967656) (lf 17114341567) (lf 17114341567)) (node (lf 6241820749) (lf 6125057697579801018376) (lf 6241820749) (lf 6241820749)) (lf 3252619))) (node (node (node (lf 9597689991) (lf 3522881) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061863) (lf 11543904272) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912455598217) (lf 8265042167208377647162) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 8560118002699601379364) (lf 6912794663) (lf 6912794663))) (node (node (lf 918813498284261508) (lf 3252619) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 130853293572238) (lf 864790088797028380) (lf 130853293572238) (lf 130853293572238)) (node (lf 8781650092566125297806) (lf 123159127523406) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1648386740300103782)) (node (node (lf 7748434236364146507923) (lf 94568603738142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1396149973103722518) (lf 7822257243650597011486) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1826967) (lf 1004407181648838694) (lf 1826967) (lf 1826967)) (lf 16980598971)) (node (node (lf 10478164980977407000588) (lf 12886237248) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 141300197744801) (lf 9298113868637915480104) (lf 141300197744801) (lf 141300197744801)) (node (lf 1040479) (lf 936836692819181580) (lf 1040479) (lf 1040479)) (lf 3162383)))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 1106053) (lf 1106053)) (node (lf 123708011454623) (lf 1144030866671910996) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926681115941660810297348) (lf 1008922876307046484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 828752502127525924) (lf 876647) (lf 876647))) (node (node (lf 13490004103) (lf 3391829) (lf 13490004103) (lf 13490004103)) (node (lf 101716168319113) (lf 105562780467216) (lf 101716168319113) (lf 101716168319113)) (node (lf 15772262603) (lf 7527172407557188288576) (lf 15772262603) (lf 15772262603)) (node (lf 1049465172316979368) (lf 101167015591986) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671497359) (lf 3473791) (lf 10671497359) (lf 10671497359)) (node (lf 1089973376486105250) (lf 1144019866924613660) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 123709085556937) (lf 14966390792) (lf 123709085556937) (lf 123709085556937)) (lf 7852679221)) (node (node (lf 188423) (lf 1144021519011135528) (lf 188423) (lf 188423)) (node (lf 11585104751532957909034) (lf 123155906297886) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 761883) (lf 15571083368) (lf 761883) (lf 761883)) (lf 1153060609606910172))) (node (node (node (lf 872488965) (lf 3178801) (lf 872488965) (lf 872488965)) (node (lf 10773348927599102173218) (lf 94567663894544) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 6912860231) (lf 7600923348458071916596) (lf 6912860231) (lf 6912860231)) (node (lf 8929278100447367282850) (lf 17181179952) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 2885902347) (lf 3408225) (lf 2885902347) (lf 2885902347)) (node (lf 15772000427) (lf 837756396002066460) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939107644646129676) (lf 8265096213702441074752) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16846282987) (lf 1153049060304551992) (lf 16846282987) (lf 16846282987))) (node (node (lf 26939175837705) (lf 1134996725959720976) (lf 26939175837705) (lf 26939175837705)) (node (lf 11363716797751741530148) (lf 1144037459110920220) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1728659) (lf 1004417075643023374) (lf 1728659) (lf 1728659)) (lf 134705544077493)) (node (node (lf 14563844233) (lf 954870335466537012) (lf 14563844233) (lf 14563844233)) (node (lf 69823350956091) (lf 9371756729744811786280) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728715) (lf 720652915320127496) (lf 1728715) (lf 1728715)) (lf 9408965512754617893054))) (node (node (node (lf 13221601413) (lf 3522871) (lf 13221601413) (lf 13221601413)) (node (lf 2751782919) (lf 9371657637358869921808) (lf 2751782919) (lf 2751782919)) (node (lf 57730333745221) (lf 9298167918430513791028) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443613413) (lf 140751448309840) (lf 16443613413) (lf 16443613413))) (node (node (lf 81000833945388945089052676) (lf 3178861) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819194023) (lf 1008898681950502940) (lf 12819194023) (lf 12819194023)) (node (lf 8707854109071898083468) (lf 9298167929425630068808) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 139104127590573)) (node (node (lf 114909770817673) (lf 116561319460892) (lf 114909770817673) (lf 114909770817673)) (node (lf 9002839869819446395028) (lf 11544018974) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 729111) (lf 17181179987) (lf 729111) (lf 729111)) (lf 8523849851)) (node (node (lf 2080595979) (lf 12482723875) (lf 2080595979) (lf 2080595979)) (node (lf 140200551866527) (lf 7527172394363048755240) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241755165) (lf 8560036922513145774088) (lf 6241755165) (lf 6241755165)) (lf 3326211))) (node (node (node (lf 11208351879) (lf 3293509) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241161) (lf 7379508356586416799760) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311039013001) (lf 7822338323837052616762) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257831) (lf 1153035864822644772) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891648401540) (lf 3449251) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737416572945) (lf 12080021532) (lf 35737416572945) (lf 35737416572945)) (node (lf 44535523156041) (lf 123159530176596) (lf 44535523156041) (lf 44535523156041)) (lf 140203773485263)) (node (node (lf 46732801187861) (lf 1008913529518686238) (lf 46732801187861) (lf 46732801187861)) (node (lf 466997) (lf 9371783745845017919518) (lf 466997) (lf 466997)) (node (lf 9076798002143725928598) (lf 1004410480452206634) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16846315707)) (node (node (lf 10551960982613777399830) (lf 1135014321366990912) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1153027620231119008) (lf 9371954888128416448552) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2089183) (lf 17181016076) (lf 2089183) (lf 2089183)) (lf 3522833)))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 1597573) (lf 1597573)) (node (lf 123708011454609) (lf 1144037461594194016) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377215173) (lf 1144037462198173792) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 1098968479770247204) (lf 1990885) (lf 1990885))) (node (node (lf 13490004101) (lf 3539285) (lf 13490004101) (lf 13490004101)) (node (lf 828755251310133384) (lf 9298059812248247402512) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679437) (lf 109964048269376) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 8560226096787239862322) (lf 7449976939) (lf 7449976939))) (node (node (lf 113810124955787) (lf 107213927612432) (lf 113810124955787) (lf 113810124955787)) (node (lf 1482805) (lf 1144024264971190300) (lf 1482805) (lf 1482805)) (node (lf 1008921229322191048) (lf 1099000913752653832) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8389566517)) (node (node (lf 10671546515) (lf 116561320181844) (lf 10671546515) (lf 10671546515)) (node (lf 94905178124557991190806554) (lf 139648580960286) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1007691) (lf 16376389748) (lf 1007691) (lf 1007691)) (lf 1720444884832075870))) (node (node (node (lf 1409392645) (lf 3326257) (lf 1409392645) (lf 1409392645)) (node (lf 99517413531813) (lf 900799095143366672) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893181639) (lf 9298023803242437673012) (lf 13893181639) (lf 13893181639)) (node (lf 7047258181) (lf 140749435043890) (lf 7047258181) (lf 7047258181))) (node (node (lf 11476770955) (lf 3514795) (lf 11476770955) (lf 11476770955)) (node (lf 15772115115) (lf 954849988058529820) (lf 15772115115) (lf 15772115115)) (node (lf 130305886871693) (lf 123158187999296) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 17181425726) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389073414974177288) (lf 89620801110044) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101716973740181) (lf 6641584558137745408030) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762089264516544363790356) (lf 1004396185324437524) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1103514964915290292)) (node (node (lf 14564139169) (lf 12080930868) (lf 14564139169) (lf 14564139169)) (node (lf 4228341791) (lf 7822257249148155150376) (lf 4228341791) (lf 4228341791)) (node (lf 1663131) (lf 720654014831771656) (lf 1663131) (lf 1663131)) (lf 141304224555201))) (node (node (node (lf 7231862348606289805445) (lf 3506491) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127004935774343) (lf 8264898028930557345808) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135754527527676485877828) (lf 9372080995515052818484) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443547813) (lf 747687701318516772) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887797112474236461060) (lf 3342701) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16040583339) (lf 98967589650460) (lf 16040583339) (lf 16040583339)) (node (lf 100948774286038799349235726) (lf 8265096220299510841420) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1135037413930598572)) (node (node (lf 936836693155233928) (lf 1597468) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4228325415) (lf 7527082316872943042590) (lf 4228325415) (lf 4228325415)) (node (lf 12617996333166321254422) (lf 1004403882979688484) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 8523833459)) (node (node (lf 12550660251) (lf 1135009371618508858) (lf 12550660251) (lf 12550660251)) (node (lf 35738356228145) (lf 112161460944936) (lf 35738356228145) (lf 35738356228145)) (node (lf 16980386013) (lf 104462731952136) (lf 16980386013) (lf 16980386013)) (lf 3227913))) (node (node (node (lf 7305658333200028598407) (lf 3408201) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833158153) (lf 9371756716550672252944) (lf 31338833158153) (lf 31338833158153)) (node (lf 7969930299079227113608) (lf 7822347331036307374138) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 8560118003799113007142) (lf 15503777959) (lf 15503777959))) (node (node (lf 17043571204103) (lf 3187075) (lf 17043571204103) (lf 17043571204103)) (node (lf 167130062790672) (lf 918836583665713180) (lf 167130062790672) (lf 167130062790672)) (node (lf 44535523123217) (lf 139652204838996) (lf 44535523123217) (lf 44535523123217)) (lf 17114718415)) (node (node (lf 12147925139) (lf 13087522846) (lf 12147925139) (lf 12147925139)) (node (lf 4362543157) (lf 9298023791147809767454) (lf 4362543157) (lf 4362543157)) (node (lf 729173) (lf 122607894986800) (lf 729173) (lf 729173)) (lf 14020088513050675347548)) (node (node (lf 88521357582479) (lf 13423370312) (lf 88521357582479) (lf 88521357582479)) (node (lf 1597507) (lf 954862088592457780) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348696) (lf 1098966279539032078) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375389)))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 17046683683) (lf 352291) (lf 352291)) (node (lf 8412670172896167502018) (lf 7527109350565335220276) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 936839992696242214) (lf 1990887) (lf 1990887))) (node (node (lf 110512261177481) (lf 3473751) (lf 110512261177481) (lf 110512261177481)) (node (lf 1044936279962452104) (lf 123154966773776) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928820162629) (lf 8265060184905422045248) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960523) (lf 114361557975096) (lf 7449960523) (lf 7449960523))) (node (node (lf 13892837519) (lf 837748700024881168) (lf 13892837519) (lf 13892837519)) (node (lf 29140480991253) (lf 1135019264605519900) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008921229322158224) (lf 1004393985764278284) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 68727329300565)) (node (node (lf 12416376981) (lf 1409091) (lf 12416376981) (lf 12416376981)) (node (lf 1126004372998078634) (lf 7084360464600666636328) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827037) (lf 2097375) (lf 1827037) (lf 1827037)) (lf 141304358985919))) (node (node (node (lf 4630683653) (lf 3391797) (lf 4630683653) (lf 4630683653)) (node (lf 125906229469349) (lf 1134986279256293392) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486430125394151096454) (lf 112162266251316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693605) (lf 140749837697080) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3260771) (lf 13624500363) (lf 13624500363)) (node (lf 130303739125901) (lf 1144001175226662940) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323533) (lf 139650862661696) (lf 130306155323533) (lf 130306155323533)) (node (lf 1639378441399517284) (lf 134155988795496) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 88520417992845) (lf 98966985670684) (lf 88520417992845) (lf 88520417992845)) (node (lf 134702322573461) (lf 7600815249972386922526) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406084) (lf 122606687879206) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139654554599654)) (node (node (lf 972878685320429716) (lf 1144013272338382900) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12953575611) (lf 9371783751342576058408) (lf 12953575611) (lf 12953575611)) (node (lf 6510321749) (lf 936836692550746120) (lf 6510321749) (lf 6510321749)) (lf 141304291655872))) (node (node (node (lf 2617368583) (lf 3408193) (lf 2617368583) (lf 2617368583)) (node (lf 26940786663461) (lf 810742500590780432) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527527676485861384) (lf 105565599039546) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274567) (lf 1044925280483147812) (lf 7047274567) (lf 7047274567))) (node (node (lf 95117487743109) (lf 3285391) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040386703) (lf 123156845821980) (lf 16040386703) (lf 16040386703)) (node (lf 131405532717199) (lf 9371954907919625748556) (lf 131405532717199) (lf 131405532717199)) (lf 1135037413527748780)) (node (node (lf 3422740499) (lf 139651063988252) (lf 3422740499) (lf 3422740499)) (node (lf 4228177943) (lf 98966650126366) (lf 4228177943) (lf 4228177943)) (node (lf 1777815) (lf 140752454975524) (lf 1777815) (lf 1777815)) (lf 8255266875)) (node (node (lf 1279038238836817932) (lf 954870336271843392) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1441187619047669808) (lf 9298086847040151207976) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1135030266232471756) (lf 7674728314962298044424) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3195149))) (node (node (node (lf 40134926016521) (lf 3375437) (lf 40134926016521) (lf 40134926016521)) (node (lf 57728186064937) (lf 8264979093723850162192) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262142083443753096) (lf 8265096210403906191418) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047258185) (lf 17181261866) (lf 7047258185) (lf 7047258185))) (node (node (lf 9961593089371192508422) (lf 3416479) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 7717953587) (lf 12482723868) (lf 7717953587) (lf 7717953587)) (node (lf 53331750395921) (lf 9372081019704308629600) (lf 53331750395921) (lf 53331750395921)) (lf 16846332147)) (node (node (lf 14295408773) (lf 1144021518340046878) (lf 14295408773) (lf 14295408773)) (node (lf 12953526453) (lf 8265060166213724373022) (lf 12953526453) (lf 12953526453)) (node (lf 15101272277) (lf 17181696048) (lf 15101272277) (lf 15101272277)) (lf 14020088513050675347548)) (node (node (lf 8191210140627843104910) (lf 1008918479804039244) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1614019) (lf 954865387127341114) (lf 1614019) (lf 1614019)) (node (lf 141302345441441) (lf 10738630676) (lf 141302345441441) (lf 141302345441441)) (lf 3490077))))) (node (node (node (node (node (lf 90117) (lf 3473695) (lf 90117) (lf 90117)) (node (lf 15100813471) (lf 14228414548) (lf 15100813471) (lf 15100813471)) (node (lf 55531042054213) (lf 13423181896) (lf 55531042054213) (lf 55531042054213)) (node (lf 9445746397715736690848) (lf 17181081620) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 9731907719) (lf 3457359) (lf 9731907719) (lf 9731907719)) (node (lf 101716168335497) (lf 7527136352371890192400) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302214667) (lf 9371954898024021098554) (lf 5302214667) (lf 5302214667)) (node (lf 128108474212521) (lf 16375513136) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 87420906365063) (lf 3383707) (lf 87420906365063) (lf 87420906365063)) (node (lf 133603213615283) (lf 954868679756480540) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709085573321) (lf 1004393985495842824) (lf 123709085573321) (lf 123709085573321)) (lf 2007157)) (node (node (lf 188435) (lf 1008913530189774888) (lf 188435) (lf 188435)) (node (lf 34638576115755) (lf 116558836432926) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777865) (lf 13154017348) (lf 1777865) (lf 1777865)) (lf 9445872513900345131228))) (node (node (node (lf 1597587) (lf 3244331) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 1144052856904466556) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 9297996781644673400884) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 114359947362352) (lf 1925283) (lf 1925283))) (node (node (lf 2885787659) (lf 3490139) (lf 2885787659) (lf 2885787659)) (node (lf 10994736881380117200906) (lf 9372080975723843518480) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100344827939109294114947140) (lf 8265069192104676802624) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16846266603) (lf 1153025970560024632) (lf 16846266603) (lf 16846266603))) (node (node (lf 26939175854089) (lf 10939924496) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325255864341) (lf 14227767324) (lf 64325255864341) (lf 64325255864341)) (node (lf 1745107) (lf 1004393985898496014) (lf 1745107) (lf 1745107)) (lf 139104664461525)) (node (node (lf 12416458901) (lf 864790095440904244) (lf 12416458901) (lf 12416458901)) (node (lf 1564735) (lf 8264952085320225423400) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 1099008066416705644) (lf 1827019) (lf 1827019)) (lf 9445881521099733975230))) (node (node (node (lf 13221568645) (lf 3408183) (lf 13221568645) (lf 13221568645)) (node (lf 8412526037914533249156) (lf 8264852992934283558928) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259986953) (lf 116560312827956) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 2097312) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944059559941) (lf 3228009) (lf 15944059559941) (lf 15944059559941)) (node (lf 129753983303820) (lf 918826688060915740) (lf 129753983303820) (lf 129753983303820)) (node (lf 8707800064226900869260) (lf 116561655005256) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639725) (lf 1153035866970128452) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 88520417976457) (lf 109962102112284) (lf 88520417976457) (lf 88520417976457)) (node (lf 828761849185206420) (lf 9371702681051725103134) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 729171) (lf 129757338665068) (lf 729171) (lf 729171)) (lf 206715166064696)) (node (node (lf 2080612379) (lf 1008908582051905594) (lf 2080612379) (lf 2080612379)) (node (lf 140200686117023) (lf 105564391079976) (lf 140200686117023) (lf 140200686117023)) (node (lf 8389369941) (lf 738665108900970504) (lf 8389369941) (lf 8389369941)) (lf 3260675))) (node (node (node (lf 11208302727) (lf 3547567) (lf 11208302727) (lf 11208302727)) (node (lf 26940786663433) (lf 1144008873016803344) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906181) (lf 109963645616186) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 104464611000356) (lf 16040927463) (lf 16040927463))) (node (node (lf 7527046280383705464964) (lf 3375481) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130854635782286) (lf 900818886352863260) (lf 130854635782286) (lf 130854635782286)) (node (lf 8781650092566125265038) (lf 9371954909019137376334) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1648378493627318350)) (node (node (lf 1220629) (lf 878300893987373086) (lf 1220629) (lf 1220629)) (node (lf 1396149972701069334) (lf 8264979101420431556638) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 2023623) (lf 1004417077253636134) (lf 2023623) (lf 2023623)) (lf 17114816755)) (node (node (lf 1279072873654419468) (lf 12885450816) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 141300197695649) (lf 9371900844932887904296) (lf 141300197695649) (lf 141300197695649)) (node (lf 778271) (lf 747674507178983436) (lf 778271) (lf 778271)) (lf 3293455)))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 1138821) (lf 1138821)) (node (lf 12953329809) (lf 15033720928) (lf 12953329809) (lf 12953329809)) (node (lf 97926681115943859833552900) (lf 14228488276) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 11007164452) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261111943) (lf 3424597) (lf 110512261111943) (lf 110512261111943)) (node (lf 128105521160357) (lf 9298023783451228373008) (lf 128105521160357) (lf 128105521160357)) (node (lf 13758980235) (lf 7600959383852160712768) (lf 13758980235) (lf 13758980235)) (node (lf 128108541313192) (lf 104465550524466) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 113810124972175) (lf 3506559) (lf 113810124972175) (lf 113810124972175)) (node (lf 1089970077883973778) (lf 918844280247222300) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 114912724066449) (lf 1004407179635572744) (lf 114912724066449) (lf 114912724066449)) (lf 68727329415253)) (node (node (lf 1237139) (lf 98967590559796) (lf 1237139) (lf 1237139)) (node (lf 11585104751532957909018) (lf 9298167906335885885470) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 680011) (lf 15839518828) (lf 680011) (lf 680011)) (lf 1139548161054703836))) (node (node (node (lf 1409359877) (lf 3211569) (lf 1409359877) (lf 1409359877)) (node (lf 10773348921001831055364) (lf 810727101253779472) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 5302181895) (lf 7822284277342989189172) (lf 5302181895) (lf 5302181895)) (node (lf 1876069) (lf 11946688562) (lf 1876069) (lf 1876069))) (node (node (lf 5033517067) (lf 3440993) (lf 5033517067) (lf 5033517067)) (node (lf 102815948431499) (lf 864777994168942620) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344827939109294114897932) (lf 116561118134336) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 1153055657374416952) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361882121) (lf 1135014318145765392) (lf 44531361882121) (lf 44531361882121)) (node (lf 11363716797751741530132) (lf 16912449564) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1744981) (lf 1044957718626762766) (lf 1744981) (lf 1744981)) (lf 1135041812513980628)) (node (node (lf 14564139157) (lf 1008905283517022260) (lf 14564139157) (lf 14564139157)) (node (lf 4362592287) (lf 7084387486198430908456) (lf 4362592287) (lf 4362592287)) (node (lf 2056403) (lf 6124949611188743929864) (lf 2056403) (lf 2056403)) (lf 141304359002337))) (node (node (node (lf 11074183301) (lf 3359035) (lf 11074183301) (lf 11074183301)) (node (lf 10847144904496058220550) (lf 6641584550441164013584) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 48933166948361) (lf 9371954894725486215220) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676933) (lf 1099005863165591656) (lf 15906676933) (lf 15906676933))) (node (node (lf 9887797105876965343236) (lf 3195245) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11476983951) (lf 11274616860) (lf 11476983951) (lf 11476983951)) (node (lf 1695823) (lf 138551887888456) (lf 1695823) (lf 1695823)) (lf 130307497500845)) (node (node (lf 720655664502898824) (lf 123156241842204) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1098979476296204436) (lf 1144008873956327454) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 680007) (lf 17181696160) (lf 680007) (lf 680007)) (lf 8389615731)) (node (node (lf 3959676955) (lf 12483584058) (lf 3959676955) (lf 3959676955)) (node (lf 17114325151) (lf 109962437656616) (lf 17114325151) (lf 17114325151)) (node (lf 8389369885) (lf 855758700152225800) (lf 8389369885) (lf 8389369885)) (lf 3350935))) (node (node (node (lf 13355835527) (lf 3342661) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061861) (lf 8264952072126085890064) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107132035209) (lf 8265060181606887161914) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 828753594659766310) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 3473785) (lf 1171471) (lf 1171471)) (node (lf 1369129474381381648) (lf 1135006070465789980) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 53331750412365) (lf 9298167936022699835476) (lf 53331750412365) (lf 53331750412365)) (lf 17114718443)) (node (node (lf 10182836931262867980292) (lf 10603487262) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362543145) (lf 7822284265248361283614) (lf 4362543145) (lf 4362543145)) (node (lf 1777753) (lf 1004417077522071594) (lf 1777753) (lf 1777753)) (lf 16846250171)) (node (node (lf 10551960982613777399822) (lf 1144021520621748288) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140750441922720) (lf 138549740404776) (lf 140750441922720) (lf 140750441922720)) (node (lf 1826975) (lf 1153035863212032012) (lf 1826975) (lf 1826975)) (lf 3227925)))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 1138823) (lf 1138823)) (node (lf 1008911880453079184) (lf 1144037463741677664) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 117111478853765) (lf 16912842876) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 140748495519780) (lf 1876163) (lf 1876163))) (node (node (lf 110512261111941) (lf 3359063) (lf 110512261111941) (lf 110512261111941)) (node (lf 1044936279962468516) (lf 112159850332176) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928820162635) (lf 9298059838636526469184) (lf 59928820162635) (lf 59928820162635)) (node (lf 8255283307) (lf 1153035865762168882) (lf 8255283307) (lf 8255283307))) (node (node (lf 13892706443) (lf 810737552788455440) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579237) (lf 954875276826345500) (lf 31339638579237) (lf 31339638579237)) (node (lf 8265082710607389065360) (lf 140752454746120) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 7852564565)) (node (node (lf 10671546503) (lf 123158389948512) (lf 10671546503) (lf 10671546503)) (node (lf 105015911211163) (lf 9372080983420424912926) (lf 105015911211163) (lf 105015911211163)) (node (lf 614427) (lf 2097235) (lf 614427) (lf 614427)) (lf 1720444884831944766))) (node (node (node (lf 2483134469) (lf 3195187) (lf 2483134469) (lf 2483134469)) (node (lf 95119098552453) (lf 918813493921284112) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503794375) (lf 9371810779537410097204) (lf 15503794375) (lf 15503794375)) (node (lf 7047258149) (lf 12349341752) (lf 7047258149) (lf 7047258149))) (node (node (lf 13624254603) (lf 3539297) (lf 13624254603) (lf 13624254603)) (node (lf 8633913990596238000266) (lf 1008893184392282140) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306155323589) (lf 9298167925027583557696) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 17181474884) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090457605750796) (lf 92369915805724) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 134702591025331) (lf 6862945487022662680606) (lf 134702591025331) (lf 134702591025331)) (node (lf 102762974726248130400632852) (lf 14966489108) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1135041811574325428)) (node (node (lf 14564139145) (lf 12080144436) (lf 14564139145) (lf 14564139145)) (node (lf 8523341883) (lf 8264979106917989695528) (lf 8523341883) (lf 8523341883)) (node (lf 2056347) (lf 87970057420808) (lf 2056347) (lf 2056347)) (lf 141304291885280))) (node (node (node (lf 1105927) (lf 3522875) (lf 1105927) (lf 1105927)) (node (lf 15503515783) (lf 92368640737296) (lf 15503515783) (lf 15503515783)) (node (lf 99135164195684672269221896) (lf 7527136375461634375738) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15369543845) (lf 6789149506826970382372) (lf 15369543845) (lf 15369543845))) (node (node (lf 95117487743115) (lf 3162479) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040419471) (lf 109962706092060) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644900102929465358) (lf 116561923440716) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1067481769849749676)) (node (node (lf 936836693155217544) (lf 138549404860444) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 4228325399) (lf 7600869293167915466782) (lf 4228325399) (lf 4228325399)) (node (lf 1827033) (lf 14966620196) (lf 1827033) (lf 1827033)) (lf 8523833451)) (node (node (lf 12550627475) (lf 918839888039215168) (lf 12550627475) (lf 12550627475)) (node (lf 1441187619047669808) (lf 9371864816135868874792) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 14832804045) (lf 114358336749576) (lf 14832804045) (lf 14832804045)) (lf 3293449))) (node (node (node (lf 1122313) (lf 3424585) (lf 1122313) (lf 1122313)) (node (lf 57728185999397) (lf 7084387473004291375120) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560226109437932765320) (lf 8265069188806141919290) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 104464745218086) (lf 1908841) (lf 1908841))) (node (node (lf 43432789811215) (lf 3219847) (lf 43432789811215) (lf 43432789811215)) (node (lf 1369129474381381648) (lf 927843783054671900) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 53331750412305) (lf 9372081013107238862932) (lf 53331750412305) (lf 53331750412305)) (lf 1144045712696983758)) (node (node (lf 14295408787) (lf 1144001175226703902) (lf 14295408787) (lf 14295408787)) (node (lf 3825639465) (lf 9371810767442782191646) (lf 3825639465) (lf 3825639465)) (node (lf 6510288969) (lf 1826864) (lf 6510288969) (lf 6510288969)) (lf 1711436586065756268)) (node (node (lf 105014166282383) (lf 1135017070347386952) (lf 105014166282383) (lf 105014166282383)) (node (lf 565315) (lf 1008905284121002036) (lf 565315) (lf 565315)) (node (lf 1585320401457348688) (lf 17181032462) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391773)))) (node (node (node (node (lf 1204363) (lf 3309863) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 17046986878) (lf 417827) (lf 417827)) (node (lf 7822338331541218279556) (lf 7600896326860307644468) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 1098969579281874982) (lf 1892547) (lf 1892547))) (node (node (lf 13490266249) (lf 3490135) (lf 13490266249) (lf 13490266249)) (node (lf 1400875) (lf 9298167898639304491024) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 112163071557696) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 127555697705016) (lf 7449960491) (lf 7449960491))) (node (node (lf 7600770206283894702214) (lf 878304191582781456) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 64324987412517) (lf 1144026463994478620) (lf 64324987412517) (lf 64324987412517)) (node (lf 1008921229187940496) (lf 14966423564) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 68727329169461)) (node (node (lf 10805764233) (lf 1597612) (lf 10805764233) (lf 10805764233)) (node (lf 1126004372998078618) (lf 7379508369780556333096) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1810643) (lf 1044957721847988286) (lf 1810643) (lf 1810643)) (lf 141304358953199))) (node (node (node (lf 4630814725) (lf 3424565) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499013) (lf 1143993478645252112) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 9298077846437966217268) (lf 1646665) (lf 1646665)) (node (lf 7852564549) (lf 12751994942) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130303739076749) (lf 810740295393411100) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 9372081002112122585152) (lf 130305886822541) (lf 130305886822541)) (node (lf 1639370194860933196) (lf 17181769832) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 114908697059469) (lf 107214463729692) (lf 114908697059469) (lf 114908697059469)) (node (lf 101716973625493) (lf 7822176178857304195102) (lf 101716973625493) (lf 101716973625493)) (node (lf 8117540287063797563540) (lf 14966587440) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 7852597305)) (node (node (lf 972878684649324680) (lf 1144021519816441908) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115691405471) (lf 7379562412976084877352) (lf 106115691405471) (lf 106115691405471)) (node (lf 6510321741) (lf 1044923083607834632) (lf 6510321741) (lf 6510321741)) (lf 141304157438144))) (node (node (node (lf 4764852231) (lf 3440961) (lf 4764852231) (lf 4764852231)) (node (lf 31338833174565) (lf 900814493138354192) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147973) (lf 9298023806540972556346) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 97867541135396) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552868493) (lf 3342703) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583311) (lf 1409052) (lf 16040583311) (lf 16040583311)) (node (lf 131405532684431) (lf 138552156323916) (lf 131405532684431) (lf 131405532684431)) (lf 1957999)) (node (node (lf 10403094675) (lf 756694358199435294) (lf 10403094675) (lf 10403094675)) (node (lf 1396149973103820838) (lf 9297969747952281223198) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 1728711) (lf 122606686961702) (lf 1728711) (lf 1728711)) (lf 17114833147)) (node (node (lf 10478164980977407000588) (lf 1008911880586788928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926222979120) (lf 9371873823335123632168) (lf 175926222979120) (lf 175926222979120)) (node (lf 1826911) (lf 720654015100207116) (lf 1826911) (lf 1826911)) (lf 3244301))) (node (node (node (lf 9740061023700435124228) (lf 3391821) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727649128457) (lf 102264245534736) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663051) (lf 116560715481146) (lf 1663051) (lf 1663051)) (node (lf 7047258153) (lf 1153035865225297962) (lf 7047258153) (lf 7047258153))) (node (node (lf 9961593097067841052678) (lf 3441021) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 3959840787) (lf 1135009369000722460) (lf 3959840787) (lf 3959840787)) (node (lf 53331750363153) (lf 139654889193596) (lf 53331750363153) (lf 53331750363153)) (lf 16443662515)) (node (node (lf 14295670933) (lf 900827139132686376) (lf 14295670933) (lf 14295670933)) (node (lf 12416622761) (lf 112160789856286) (lf 12416622761) (lf 12416622761)) (node (lf 14564368585) (lf 14966784056) (lf 14564368585) (lf 14564368585)) (lf 1711436585663037532)) (node (node (lf 8191210140627843072142) (lf 13691805772) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1630403) (lf 1008908582655885370) (lf 1630403) (lf 1630403)) (node (lf 141302345375905) (lf 936836693356052500) (lf 141302345375905) (lf 141302345375905)) (lf 3522845))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 90119) (lf 90119)) (node (lf 106113677910161) (lf 14228676692) (lf 106113677910161) (lf 106113677910161)) (node (lf 46734412128261) (lf 13691617356) (lf 46734412128261) (lf 46734412128261)) (node (lf 843877) (lf 1153035863748902932) (lf 843877) (lf 843877))) (node (node (lf 92918464454791) (lf 3539279) (lf 92918464454791) (lf 92918464454791)) (node (lf 128105521160359) (lf 7600923328666862616592) (lf 128105521160359) (lf 128105521160359)) (node (lf 99740291179273090748661770) (lf 138550948364346) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108541542600) (lf 2097200) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9731956871) (lf 3408255) (lf 9731956871) (lf 9731956871)) (node (lf 133603213598867) (lf 1008911876090232860) (lf 133603213598867) (lf 133603213598867)) (node (lf 114912858284177) (lf 1004396184519131144) (lf 114912858284177) (lf 114912858284177)) (lf 8389566579)) (node (node (lf 2080563207) (lf 11275624488) (lf 2080563207) (lf 2080563207)) (node (lf 34638576050203) (lf 9298113863140357341214) (lf 34638576050203) (lf 34638576050203)) (node (lf 761931) (lf 14966882372) (lf 761931) (lf 761931)) (lf 1153060609606975724))) (node (node (node (lf 7158066364012550996100) (lf 3309867) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 711647907975233552) (lf 1351717) (lf 1351717)) (node (lf 5302198343) (lf 7379562419573154644020) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 127554087092272) (lf 1990851) (lf 1990851))) (node (node (lf 2885804043) (lf 3318163) (lf 2885804043) (lf 2885804043)) (node (lf 12550774955) (lf 756691601501437980) (lf 12550774955) (lf 12550774955)) (node (lf 100344237589254090412032012) (lf 113262583201856) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726091) (lf 8560172056890246201400) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898505) (lf 9664225296) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987297813) (lf 15033171996) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728707) (lf 14966439950) (lf 1728707) (lf 1728707)) (lf 139104664461493)) (node (node (lf 14563942549) (lf 878307492533633076) (lf 14563942549) (lf 14563942549)) (node (lf 4362592315) (lf 98967321215016) (lf 4362592315) (lf 4362592315)) (node (lf 2056415) (lf 140753462091886) (lf 2056415) (lf 2056415)) (lf 9445881521099197104318))) (node (node (node (lf 10000375941) (lf 3424567) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 86871082516496) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 9371900851529957670964) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 936853186835775550) (lf 15638241477) (lf 15638241477))) (node (node (lf 42333143965709) (lf 3309929) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062944631225090188) (lf 927833887449874460) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132620) (lf 9298113886230101524552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 130307900154029) (lf 1153049061915164752) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114908697043081) (lf 112163272884252) (lf 114908697043081) (lf 114908697043081)) (node (lf 1098979476296319140) (lf 954857689606422558) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 778329) (lf 130856850292846) (lf 778329) (lf 778329)) (lf 1693417238545760312)) (node (node (lf 3959660571) (lf 1008908577555374138) (lf 3959660571) (lf 3959660571)) (node (lf 12819325087) (lf 9298023796645367906344) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 8560027915313891016712) (lf 6241820701) (lf 6241820701)) (lf 3285391))) (node (node (node (lf 13355786375) (lf 3195205) (lf 13355786375) (lf 13355786375)) (node (lf 57727649128487) (lf 6862999522521609830416) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595131529) (lf 9298059835337991585850) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 134151425392676) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891648401546) (lf 3408249) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 130854635749518) (lf 927840484519739420) (lf 130854635749518) (lf 130854635749518)) (node (lf 8781650092016033906830) (lf 138552290541646) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1648386740300103758)) (node (node (lf 46731190509587) (lf 864780749256523806) (lf 46731190509587) (lf 46731190509587)) (node (lf 1515577) (lf 102265185058846) (lf 1515577) (lf 1515577)) (node (lf 1630359) (lf 140752454991910) (lf 1630359) (lf 1630359)) (lf 17114816747)) (node (node (lf 1302559) (lf 13087801408) (lf 1302559) (lf 1302559)) (node (lf 106115624272032) (lf 123156577386536) (lf 106115624272032) (lf 106115624272032)) (node (lf 1843423) (lf 8560036924712169029644) (lf 1843423) (lf 1843423)) (lf 3375377)))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 1204357) (lf 1204357)) (node (lf 15100813457) (lf 15033983072) (lf 15100813457) (lf 15100813457)) (node (lf 117111747322053) (lf 1144030865128407124) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 882795697656070180) (lf 1892581) (lf 1892581))) (node (node (lf 9731907717) (lf 3473749) (lf 9731907717) (lf 9731907717)) (node (lf 128104447385737) (lf 9371810759746200797200) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893197963) (lf 7822320312737077985344) (lf 13893197963) (lf 13893197963)) (node (lf 128108407095464) (lf 134152364916786) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 13892722831) (lf 3539327) (lf 13892722831) (lf 13892722831)) (node (lf 8929061900174174208146) (lf 13422362652) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 123709085556881) (lf 1004417075240370184) (lf 123709085556881) (lf 123709085556881)) (lf 8389566565)) (node (node (lf 1302679) (lf 102266125443130) (lf 1302679) (lf 1302679)) (node (lf 11585104751532957843482) (lf 9371954882630858309662) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1007699) (lf 15973736558) (lf 1007699) (lf 1007699)) (lf 1153060609204256988))) (node (node (node (lf 2483101701) (lf 3244337) (lf 2483101701) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 837748699420655632) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6912794631) (lf 8265006135112823734324) (lf 6912794631) (lf 6912794631)) (node (lf 7315726437) (lf 936846589766008882) (lf 7315726437) (lf 7315726437))) (node (node (lf 9597722763) (lf 3473761) (lf 9597722763) (lf 9597722763)) (node (lf 129205167038635) (lf 900806791724777500) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082885) (lf 9298113881832055013440) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 127556100358206) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398541) (lf 1144003925214478352) (lf 44533509398541) (lf 44533509398541)) (node (lf 11363716797751741415444) (lf 17046683676) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 64327135043605) (lf 1062972117136277518) (lf 64327135043605) (lf 64327135043605)) (lf 1135041812513980596)) (node (node (lf 12416458889) (lf 1008913530995081268) (lf 12416458889) (lf 12416458889)) (node (lf 8523358271) (lf 7527109343968265453608) (lf 8523358271) (lf 8523358271)) (node (lf 1728667) (lf 630578717843881992) (lf 1728667) (lf 1728667)) (lf 141304359002305))) (node (node (node (lf 13221666949) (lf 3391803) (lf 13221666949) (lf 13221666949)) (node (lf 11342766215) (lf 6862945479326081286160) (lf 11342766215) (lf 11342766215)) (node (lf 57729259970569) (lf 138550545711156) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676901) (lf 140753058922600) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797112474236461066) (lf 3244397) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16040419495) (lf 1134999473395925020) (lf 16040419495) (lf 16040419495)) (node (lf 61028331806735) (lf 139651399532616) (lf 61028331806735) (lf 61028331806735)) (lf 139104127393965)) (node (node (lf 7674566190327676371080) (lf 123158389325852) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 4228325427) (lf 6862999530218191224862) (lf 4228325427) (lf 4228325427)) (node (lf 679959) (lf 1004393987374891044) (lf 679959) (lf 679959)) (lf 8389615723)) (node (node (lf 10671579283) (lf 12482797626) (lf 10671579283) (lf 10671579283)) (node (lf 1144019871287689374) (lf 7822338313941447966760) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15101305045) (lf 1044909887320358920) (lf 15101305045) (lf 15101305045)) (lf 3178761))) (node (node (node (lf 11208417415) (lf 3342663) (lf 11208417415) (lf 11208417415)) (node (lf 26940786647049) (lf 98965710602256) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107668906121) (lf 112162668904506) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911015) (lf 1044926379994775590) (lf 16040911015) (lf 16040911015))) (node (node (lf 17043571204107) (lf 3506553) (lf 17043571204107) (lf 17043571204107)) (node (lf 167130062790696) (lf 1144013269854748700) (lf 167130062790696) (lf 167130062790696)) (node (lf 44535523155985) (lf 9371954912317672259668) (lf 44535523155985) (lf 44535523155985)) (lf 140203773452495)) (node (node (lf 10182981059645083369476) (lf 10940039198) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 532537) (lf 8265006123018195828766) (lf 532537) (lf 532537)) (node (lf 6510288981) (lf 1044957720505810986) (lf 6510288981) (lf 6510288981)) (lf 9372081034555501134010)) (node (node (lf 10551960982613777367054) (lf 918844288233209928) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1153027620231119008) (lf 139649252048936) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1843297) (lf 87970460073998) (lf 1843297) (lf 1843297)) (lf 3277077)))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 16912769148) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 17047060606) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 91270202916902) (lf 1876131) (lf 1876131))) (node (node (lf 11342585993) (lf 3408215) (lf 11342585993) (lf 11342585993)) (node (lf 1044928033423917192) (lf 113259361976336) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 42336231399437) (lf 9371846814931498893376) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742795) (lf 104465953177656) (lf 7315742795) (lf 7315742795))) (node (node (lf 10671480967) (lf 837748699420712976) (lf 10671480967) (lf 10671480967)) (node (lf 31339638579221) (lf 1008918473160097820) (lf 31339638579221) (lf 31339638579221)) (node (lf 941365585509941392) (lf 1004380791624548364) (lf 941365585509941392) (lf 941365585509941392)) (lf 7852564533)) (node (node (lf 10805764245) (lf 1409059) (lf 10805764245) (lf 10805764245)) (node (lf 138001528610987) (lf 11544100904) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007643) (lf 2097363) (lf 1007643) (lf 1007643)) (lf 1720444884026638398))) (node (node (node (lf 4630618117) (lf 3277107) (lf 4630618117) (lf 4630618117)) (node (lf 125905692598437) (lf 1008885487810871312) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512007) (lf 109963242962996) (lf 13490512007) (lf 13490512007)) (node (lf 7852630117) (lf 855785095008075832) (lf 7852630117) (lf 7852630117))) (node (node (lf 10403045515) (lf 3162467) (lf 10403045515) (lf 10403045515)) (node (lf 95119232770189) (lf 10603446300) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 9371954901322555981888) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792478797) (lf 127557308317776) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10035389090457605750792) (lf 107213658325020) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 99517816152213) (lf 7084306415907579953182) (lf 99517816152213) (lf 99517816152213)) (node (lf 134705007206597) (lf 1044957719029415956) (lf 134705007206597) (lf 134705007206597)) (lf 17114783987)) (node (node (lf 828750302433935496) (lf 13087703092) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 69823216705567) (lf 102265856147496) (lf 69823216705567) (lf 69823216705567)) (node (lf 9224371956932425629850) (lf 828750301493657608) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304291885248))) (node (node (node (lf 1006706695) (lf 3350935) (lf 1006706695) (lf 1006706695)) (node (lf 1035920284480454790) (lf 9297915697060171284496) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135754527523827993837576) (lf 7822284280641524072506) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1892455) (lf 8560036937906308562980) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787531) (lf 3211631) (lf 112709673787531) (lf 112709673787531)) (node (lf 12819161231) (lf 112161729380380) (lf 12819161231) (lf 12819161231)) (node (lf 100949364644900102929432590) (lf 123158993305676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1135037413930401964)) (node (node (lf 1812111379) (lf 138551552344092) (lf 1812111379) (lf 1812111379)) (node (lf 3825524759) (lf 7822230222052832739358) (lf 3825524759) (lf 3825524759)) (node (lf 1777863) (lf 1004407181514620964) (lf 1777863) (lf 1777863)) (lf 8523833403)) (node (node (lf 12550627467) (lf 918841539252813888) (lf 12550627467) (lf 12550627467)) (node (lf 175926223028280) (lf 8265069178910537269288) (lf 175926223028280) (lf 175926223028280)) (node (lf 16980353237) (lf 134149546344456) (lf 16980353237) (lf 16980353237)) (lf 3326217))) (node (node (node (lf 40133315338247) (lf 3457353) (lf 40133315338247) (lf 40133315338247)) (node (lf 57727112224777) (lf 7527109330774125920272) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262138234951729288) (lf 113262180548666) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274569) (lf 134151559610406) (lf 7047274569) (lf 7047274569))) (node (node (lf 43432789794827) (lf 3375485) (lf 43432789794827) (lf 43432789794827)) (node (lf 1466419) (lf 954865381221548060) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 138553498501216) (lf 53331750395977) (lf 53331750395977)) (lf 13651140117478999998514)) (node (node (lf 117110136283283) (lf 1144003926154002462) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362543145) (lf 109961766567966) (lf 4362543145) (lf 4362543145)) (node (lf 794713) (lf 122608297689136) (lf 794713) (lf 794713)) (lf 1711436586065756252)) (node (node (lf 8191075032088930599054) (lf 1144024269602144328) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 581699) (lf 12081004596) (lf 581699) (lf 581699)) (node (lf 1585320401457315920) (lf 1153035863346249742) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440925)))) (node (node (node (node (lf 1335435) (lf 3326247) (lf 1335435) (lf 1335435)) (node (lf 1351843) (lf 17046683715) (lf 1351843) (lf 1351843)) (node (lf 8412634141899923931268) (lf 7822257255745224917044) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 11409817642) (lf 1892515) (lf 1892515))) (node (node (lf 7379454313395251101828) (lf 3359067) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1342104577679573002) (lf 9371954874934276915216) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 59929625501773) (lf 9298077853035035983936) (lf 59929625501773) (lf 59929625501773)) (node (lf 8255266859) (lf 134152767569976) (lf 8255266859) (lf 8255266859))) (node (node (lf 1187857) (lf 918841536031588368) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 13825064988) (lf 64324987412501) (lf 64324987412501)) (node (lf 696403) (lf 1044957718492545036) (lf 696403) (lf 696403)) (lf 139104664576213)) (node (node (lf 12416458903) (lf 138551552737404) (lf 12416458903) (lf 12416458903)) (node (lf 1126004372998013082) (lf 7527082322370501181480) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810635) (lf 1062972120760156228) (lf 1810635) (lf 1810635)) (lf 141304358953151))) (node (node (node (lf 9463472261) (lf 3506485) (lf 9463472261) (lf 9463472261)) (node (lf 125906229502117) (lf 6198817656675055681552) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 8265069185507607035956) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 13959954512) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3342691) (lf 1155085) (lf 1155085)) (node (lf 95119165653132) (lf 837761893560287260) (lf 95119165653132) (lf 95119165653132)) (node (lf 130306960629901) (lf 112163608428616) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429788191944845590604) (lf 17181802604) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 88520417992841) (lf 102265520603164) (lf 88520417992841) (lf 88520417992841)) (node (lf 134702591025317) (lf 8264898036627138740254) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406036) (lf 1310803) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 206715971502168)) (node (node (lf 972878685320429704) (lf 864793393975787578) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 140200686117051) (lf 7600923341861002149928) (lf 140200686117051) (lf 140200686117051)) (node (lf 8389402717) (lf 1098966279136378888) (lf 8389402717) (lf 8389402717)) (lf 3187075))) (node (node (node (lf 2617434119) (lf 3473729) (lf 2617434119) (lf 2617434119)) (node (lf 22542605918217) (lf 927836090902626320) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035271) (lf 9371810782835944980538) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 7674647265562168016932) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835717) (lf 3482023) (lf 112711552835717) (lf 112711552835717)) (node (lf 104465014505614) (lf 139649520484380) (lf 104465014505614) (lf 104465014505614)) (node (lf 8781650092566125297862) (lf 139651667968076) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 69826438324303)) (node (node (lf 12013707411) (lf 878294296917508126) (lf 12013707411) (lf 12013707411)) (node (lf 1396149973103820822) (lf 9371756724247253647390) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 2023635) (lf 1004403883113906214) (lf 2023635) (lf 2023635)) (lf 16980599027)) (node (node (lf 1279072873654468628) (lf 1008913531800387648) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115691389089) (lf 8265096200508301541416) (lf 106115691389089) (lf 106115691389089)) (node (lf 794719) (lf 87970325856268) (lf 794719) (lf 794719)) (lf 3293453))) (node (node (node (lf 9740205138888510980100) (lf 3457357) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 101716168335525) (lf 9297996761853464100880) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302231115) (lf 9298113878533520130106) (lf 5302231115) (lf 5302231115)) (node (lf 7047028777) (lf 855785088431358000) (lf 7047028777) (lf 7047028777))) (node (node (lf 87420906365067) (lf 3506557) (lf 87420906365067) (lf 87420906365067)) (node (lf 7718002739) (lf 1144016568389681180) (lf 7718002739) (lf 7718002739)) (node (lf 114912858317001) (lf 122605076635662) (lf 114912858317001) (lf 114912858317001)) (lf 16577880243)) (node (node (lf 117110136283269) (lf 1008898681950502947) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526441) (lf 9298077834343338311710) (lf 12953526441) (lf 12953526441)) (node (lf 1777877) (lf 1004407182856798264) (lf 1777877) (lf 1777877)) (lf 141304224768245)) (node (node (lf 8191210140077751713934) (lf 1144026468625399884) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1663171) (lf 12483657786) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005191888) (lf 90169885884436) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3359007))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123705863954577) (lf 1135023667417153620) (lf 123705863954577) (lf 123705863954577)) (node (lf 97926681079912863791333380) (lf 13825835086) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 90170691289124) (lf 876645) (lf 876645))) (node (node (lf 11342520455) (lf 3375445) (lf 11342520455) (lf 11342520455)) (node (lf 128104447402121) (lf 8265006115321614434320) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893214411) (lf 139650460008506) (lf 13893214411) (lf 13893214411)) (node (lf 128108541542568) (lf 140751447654448) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 113809185431687) (lf 3441023) (lf 113809185431687) (lf 113809185431687)) (node (lf 837768498751226002) (lf 12885426204) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123709085573265) (lf 122604673695752) (lf 123709085573265) (lf 123709085573265)) (lf 7852679253)) (node (node (lf 253975) (lf 11274838056) (lf 253975) (lf 253975)) (node (lf 11584834533905444192282) (lf 9371900839435329765406) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1007709) (lf 14966980688) (lf 1007709) (lf 1007709)) (lf 1153060609606975708))) (node (node (node (lf 1089541) (lf 3326251) (lf 1089541) (lf 1089541)) (node (lf 10773132748219717271556) (lf 756683904920027152) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6912811079) (lf 7527136372163099492404) (lf 6912811079) (lf 6912811079)) (node (lf 1990819) (lf 134151156957232) (lf 1990819) (lf 1990819))) (node (node (lf 5033287691) (lf 3375457) (lf 5033287691) (lf 5033287691)) (node (lf 11611234443) (lf 810734797835190300) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 9298086860234290741312) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 8560226100085774745656) (lf 15906726059) (lf 15906726059))) (node (node (lf 44533509398543) (lf 13087408144) (lf 44533509398543) (lf 44533509398543)) (node (lf 11363446580124630417428) (lf 1135030259721961500) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1990867) (lf 1004410478573158414) (lf 1990867) (lf 1990867)) (lf 139104664330421)) (node (node (lf 12416360585) (lf 900827139937992756) (lf 12416360585) (lf 12416360585)) (node (lf 35738356244511) (lf 9297969753449839362088) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826971) (lf 140753864745076) (lf 1826971) (lf 1826971)) (lf 9445881518900173848766))) (node (node (node (lf 11074117765) (lf 3506487) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 9297870661063897497616) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 123157382692916) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 1044949473497514064) (lf 15638241445) (lf 15638241445))) (node (node (lf 9887580933094851559428) (lf 3342697) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 129753983254668) (lf 954855485616750620) (lf 129753983254668) (lf 129753983254668)) (node (lf 8707854107422429315212) (lf 123158724870216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104127590605)) (node (node (lf 114909770817677) (lf 116559171977244) (lf 114909770817677) (lf 114909770817677)) (node (lf 1098979476296319124) (lf 1008900885134966814) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 729159) (lf 134151156957267) (lf 729159) (lf 729159)) (lf 2056315)) (node (node (lf 2080595987) (lf 1008913531397734458) (lf 2080595987) (lf 2080595987)) (node (lf 17114325179) (lf 9371810772940340330536) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 747672308155727880) (lf 8389369933) (lf 8389369933)) (lf 3293443))) (node (node (node (lf 10134610055) (lf 3227973) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999399) (lf 7084360451406527102992) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668971721) (lf 7600977394952135344186) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257863) (lf 17181212708) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828891447050372) (lf 3424633) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1071961176328683662) (lf 1008905279020367900) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1712209) (lf 139651802185806) (lf 1712209) (lf 1712209)) (lf 1648386740300070990)) (node (node (lf 46731190509573) (lf 1008895937332641822) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362543157) (lf 9297996769550045495326) (lf 4362543157) (lf 4362543157)) (node (lf 2023575) (lf 14966669354) (lf 2023575) (lf 2023575)) (lf 17114816699)) (node (node (lf 10551960965571011592206) (lf 1135012670153392192) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 140750441922744) (lf 9298167911833444024360) (lf 140750441922744) (lf 140750441922744)) (node (lf 1827023) (lf 1044912086343614476) (lf 1827023) (lf 1827023)) (lf 3457297)))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 1335429) (lf 1335429)) (node (lf 15101075617) (lf 1135030264486920288) (lf 15101075617) (lf 15101075617)) (node (lf 112713432342661) (lf 15033794656) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 1044925284241702948) (lf 1925349) (lf 1925349))) (node (node (lf 11342520453) (lf 3490133) (lf 11342520453) (lf 11342520453)) (node (lf 128105521160329) (lf 109960827043856) (lf 128105521160329) (lf 128105521160329)) (node (lf 8634004080183119200394) (lf 8265042170506912530496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 17181327410) (lf 1925227) (lf 1925227))) (node (node (lf 10671480971) (lf 139651063988259) (lf 10671480971) (lf 10671480971)) (node (lf 1089973376418857106) (lf 1135017065582231580) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 123709085524113) (lf 1062972116733624328) (lf 123709085524113) (lf 123709085524113)) (lf 8389566549)) (node (node (lf 1237127) (lf 112163273670732) (lf 1237127) (lf 1237127)) (node (lf 11585104749883086422042) (lf 138549069316126) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 679963) (lf 16376291444) (lf 679963) (lf 679963)) (lf 2089087))) (node (node (node (lf 4630585349) (lf 3309873) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927598900822020) (lf 864770297587531792) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217785703672605851654) (lf 105565196386356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852597349) (lf 1098976176351641650) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403029131) (lf 3490145) (lf 10403029131) (lf 10403029131)) (node (lf 12550758539) (lf 918821190502694940) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323595) (lf 9371900858127027437632) (lf 130306155323595) (lf 130306155323595)) (node (lf 15772246187) (lf 134153170223166) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398537) (lf 1144021517400522768) (lf 44533509398537) (lf 44533509398537)) (node (lf 101716973740197) (lf 1144052852273938460) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632900) (lf 140752454795278) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1135041812513849524)) (node (node (lf 14563942537) (lf 12080021539) (lf 14563942537) (lf 14563942537)) (node (lf 69823350956063) (lf 7600896320263237877800) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056395) (lf 8559919828922833928200) (lf 2056395) (lf 2056395)) (lf 141304358772929))) (node (node (node (lf 13221798021) (lf 3440955) (lf 13221798021) (lf 13221798021)) (node (lf 15503532199) (lf 7084306408210998558736) (lf 15503532199) (lf 15503532199)) (node (lf 57729796874249) (lf 139650057355316) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547845) (lf 140753864228980) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887797112474035109892) (lf 3309933) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12819193999) (lf 1144006672784883740) (lf 12819193999) (lf 12819193999)) (node (lf 100949364644900102929465414) (lf 113263388508236) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1135037413930598604)) (node (node (lf 936828446616682632) (lf 1335324) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3825623079) (lf 7084360459103108497438) (lf 3825623079) (lf 3825623079)) (node (lf 581655) (lf 122606552743972) (lf 581655) (lf 581655)) (lf 8389615675)) (node (node (lf 10671579275) (lf 13087752250) (lf 10671579275) (lf 10671579275)) (node (lf 1581121) (lf 8265060171711282511912) (lf 1581121) (lf 1581121)) (node (lf 15101305037) (lf 101164197019656) (lf 15101305037) (lf 15101305037)) (lf 3211529))) (node (node (node (lf 13356032135) (lf 3375433) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128485) (lf 9297969740255699828752) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443769540) (lf 9298077849736501100602) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 101166210285606) (lf 16577781927) (lf 16577781927))) (node (node (lf 43431850270731) (lf 3539321) (lf 43431850270731) (lf 43431850270731)) (node (lf 167129056083984) (lf 864793387331960860) (lf 167129056083984) (lf 167129056083984)) (node (lf 53331750412361) (lf 138552693194836) (lf 53331750412361) (lf 53331750412361)) (lf 17114718439)) (node (node (lf 83418980840616371454885892) (lf 10603749406) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 466985) (lf 105563719991326) (lf 466985) (lf 466985)) (node (lf 5973385289) (lf 1099000916034355242) (lf 5973385289) (lf 5973385289)) (lf 2072701)) (node (node (lf 86441664369572064459407374) (lf 927851487487967304) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140750441873568) (lf 9372080988917983051816) (lf 140750441873568) (lf 140750441873568)) (node (lf 12986944728738600517712) (lf 10738581518) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326229)))) (node (node (node (node (lf 1335431) (lf 3211559) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 16913031292) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 7084387492795500675124) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 11141382182) (lf 1925351) (lf 1925351))) (node (node (lf 13490069641) (lf 3424599) (lf 13490069641) (lf 13490069641)) (node (lf 1044936279962468488) (lf 116557896908816) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928551710733) (lf 7822338327135587500096) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742763) (lf 107764488110136) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892706439) (lf 837759150552727568) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864371) (lf 13690830876) (lf 64325255864371) (lf 64325255864371)) (node (lf 1008921229322190992) (lf 87970326142988) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 7852433461)) (node (node (lf 10134659209) (lf 1409187) (lf 10134659209) (lf 10134659209)) (node (lf 855786745484361882) (lf 6862999535715749363752) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104576584825608356753915930) (lf 2097247) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304358985975))) (node (node (node (lf 2483200005) (lf 3326259) (lf 2483200005) (lf 2483200005)) (node (lf 99517145063557) (lf 9663905808) (lf 99517145063557) (lf 99517145063557)) (node (lf 13893165191) (lf 8265060178308352278580) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 1044936279357980728) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624270987) (lf 3228003) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125925) (lf 1134993975837704220) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960662733) (lf 138551351017536) (lf 130306960662733) (lf 130306960662733)) (node (lf 68726792429645) (lf 17181573200) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 79724190736521) (lf 11544059932) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322573477) (lf 7527028273677414498334) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704470204565) (lf 1062972117538930708) (lf 134704470204565) (lf 134704470204565)) (lf 17114783975)) (node (node (lf 972865490509791368) (lf 1135014320561684532) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 8523341855) (lf 9297996775047603634216) (lf 8523341855) (lf 8523341855)) (node (lf 1810525) (lf 10738532360) (lf 1810525) (lf 1810525)) (lf 1157564759124213952))) (node (node (node (lf 2617319431) (lf 3375425) (lf 2617319431) (lf 2617319431)) (node (lf 1384489) (lf 9371702673355143708688) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877768) (lf 8265006138411358617658) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449944167) (lf 828752495148138532) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552835723) (lf 3244399) (lf 112711552835723) (lf 112711552835723)) (node (lf 16040583335) (lf 116559775957020) (lf 16040583335) (lf 16040583335)) (node (lf 131405666967695) (lf 9298167931624653324364) (lf 131405666967695) (lf 131405666967695)) (lf 9298226494919463764140)) (node (node (lf 3422724115) (lf 139648916504604) (lf 3422724115) (lf 3422724115)) (node (lf 4228276263) (lf 8264952079822667284510) (lf 4228276263) (lf 4228276263)) (node (lf 2023641) (lf 1044957720103157796) (lf 2023641) (lf 2023641)) (lf 8255332411)) (node (node (lf 837756402512576650) (lf 954868685058244672) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 175926223028272) (lf 113260972589096) (lf 175926223028272) (lf 175926223028272)) (node (lf 16980353229) (lf 17180983304) (lf 16980353229) (lf 16980353229)) (lf 3178765))) (node (node (node (lf 40133315338245) (lf 3293515) (lf 40133315338245) (lf 40133315338245)) (node (lf 31339370061833) (lf 7600896307069098344464) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560262142083443769480) (lf 9298086856935755857978) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274537) (lf 17181229094) (lf 7047274537) (lf 7047274537))) (node (node (lf 9961376916589078724614) (lf 3391869) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 3959857203) (lf 1008908577555300380) (lf 3959857203) (lf 3959857203)) (node (lf 44535388905489) (lf 139653010145376) (lf 44535388905489) (lf 44535388905489)) (lf 16577896691)) (node (node (lf 12147925125) (lf 1144001175226966046) (lf 12147925125) (lf 12147925125)) (node (lf 106115288703145) (lf 7822338308443889827870) (lf 106115288703145) (lf 106115288703145)) (node (lf 729161) (lf 127558314950704) (lf 729161) (lf 729161)) (lf 1711436586065690716)) (node (node (lf 8191210140627843104918) (lf 927853686511222860) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 614467) (lf 1144013272942362676) (lf 614467) (lf 614467)) (node (lf 123709890896033) (lf 738678309751390228) (lf 123709890896033) (lf 123709890896033)) (lf 3473693)))) (node (node (node (node (lf 1597579) (lf 3162411) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 17047249022) (lf 1368227) (lf 1368227)) (node (lf 8412670170696942895236) (lf 8264979113515059462196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 101165807632432) (lf 1990891) (lf 1990891))) (node (node (lf 1138699) (lf 3391835) (lf 1138699) (lf 1138699)) (node (lf 1342130966965346338) (lf 138548129792016) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 59928820162573) (lf 9371864829330008408128) (lf 59928820162573) (lf 59928820162573)) (node (lf 7181262891) (lf 17181376568) (lf 7181262891) (lf 7181262891))) (node (node (lf 9346855575561) (lf 1008913528579162128) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638464533) (lf 1135020364117164060) (lf 31339638464533) (lf 31339638464533)) (node (lf 680003) (lf 1071979316256817164) (lf 680003) (lf 680003)) (lf 139104664576181)) (node (node (lf 12416376969) (lf 139649520787582) (lf 12416376969) (lf 12416376969)) (node (lf 1126002723126591642) (lf 7600869298665473605672) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056413) (lf 1062977070374420584) (lf 2056413) (lf 2056413)) (lf 140204310388927))) (node (node (node (lf 10000343173) (lf 3522869) (lf 10000343173) (lf 10000343173)) (node (lf 6641602578041397330052) (lf 6641539514444890226704) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 40136939708425) (lf 113261777895476) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 15570567272) (lf 6778560549) (lf 6778560549))) (node (node (lf 15944059559947) (lf 3178857) (lf 15944059559947) (lf 15944059559947)) (node (lf 129753983303844) (lf 864783491727163420) (lf 129753983303844) (lf 129753983303844)) (node (lf 8707854109071898132676) (lf 8265069196502723313736) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1639378441399468108) (lf 17181818990) (lf 1639378441399468108) (lf 1639378441399468108))) (node (node (lf 114908697059465) (lf 105564055535644) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702591025301) (lf 92369580261406) (lf 134702591025301) (lf 134702591025301)) (node (lf 9002984002601856041108) (lf 1826976) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 206715971502136)) (node (node (lf 972878685320413320) (lf 878307492936286266) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953575583) (lf 7822284270745919422504) (lf 12953575583) (lf 12953575583)) (node (lf 6510321693) (lf 140748226887688) (lf 6510321693) (lf 6510321693)) (lf 3227907))) (node (node (node (lf 4765048839) (lf 3506497) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241189) (lf 1008900884195442704) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035269) (lf 7527172404258653405242) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 101166076067876) (lf 7449927719) (lf 7449927719))) (node (node (lf 774698310208405636) (lf 3359091) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130854635782310) (lf 837768490630152220) (lf 130854635782310) (lf 130854635782310)) (node (lf 8191291231262545068174) (lf 116562057658446) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 69826438291535)) (node (node (lf 12013723795) (lf 94568603475998) (lf 12013723795) (lf 12013723795)) (node (lf 1396146674166186006) (lf 7084387480700872769566) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 1827015) (lf 14966636582) (lf 1827015) (lf 1827015)) (lf 16980599019)) (node (node (lf 1279072873654468620) (lf 12885426211) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 141300197744825) (lf 116559507521576) (lf 141300197744825) (lf 141300197744825)) (node (lf 778319) (lf 10738565132) (lf 778319) (lf 778319)) (lf 3326221))) (node (node (node (lf 79791760605864921497911300) (lf 3359055) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 92919941079177) (lf 9371783738148436525072) (lf 92919941079177) (lf 92919941079177)) (node (lf 7181279307) (lf 123157785346106) (lf 7181279307) (lf 7181279307)) (node (lf 13282128667113555558440) (lf 1044936275599491120) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9731956875) (lf 3539325) (lf 9731956875) (lf 9731956875)) (node (lf 92487031319405306755432466) (lf 900825483422728220) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 123709085573325) (lf 1004384089891045384) (lf 123709085573325) (lf 123709085573325)) (lf 16846315699)) (node (node (lf 954862087049461892) (lf 1008898686447255592) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565532881064) (lf 113260301500446) (lf 105565532881064) (lf 105565532881064)) (node (lf 15101272265) (lf 1044957721445335096) (lf 15101272265) (lf 15101272265)) (lf 141304224719085)) (node (node (lf 10805829777) (lf 13826023502) (lf 10805829777) (lf 10805829777)) (node (lf 1613893) (lf 12886310976) (lf 1613893) (lf 1613893)) (node (lf 8302034753247350751392) (lf 97866467393556) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3408159))))))
set_option maxRecDepth 524288 in
private def p32771 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x56417f50598f62415276dc5eb07923b6a82bc7ab20ab1744300505382f614f2828c6690d11413e3a48fe6a09b0ecc3c943bb8bd60eea81fc749207e3b3a1ddc3bb1db5412e48189011fd13e662918f98900f218c40350499c6639041908e0aa08f173c28685fea08b16cc3c35043900241061ae884591d221127fbc9031fed40fe1cc8fe6a07b1d5481b503b8ba21d843c347fd90ae217c48188b10ffa22bc0f485890be140e67db81e8a06f0eb47f2cfe51fd140d62f583c51db540ce2f59031878a3ec2817c5e9078607dc2d987a29ff73fec3fe502d8eca1d8c314502b8a4e1d8c380502992061ff476f50278bd21d9c1e487a8a04b042c26f50238a46174c29e50218a4614f280fc40d0a713f660c38fd88da31904368501d81d6077c80dc0bd029540662918538a02f22c44574fa58d423e9280ac15d060d3fbe7f785f0a02707140ee43d787460f5a808c5d10f0d403e3fe890310ae0f5a806c6630c821a22805c1a31d3d402617b8e8ea00f1bac37786289f9314747e450058e9e1dd2801c2f71d15400617b8e2a9fff177476888a712061ff47674ffd8bc23fe27fdc903114d3fde2f08ff69ff317c445389031fef24043c94ff591621fe40ee4ff3839e03f40fa4ff185ee06fa424c86310913fbe1ea8fcf915e22c442f48899f9e22227f6c8a71fd7240c4804fe98bc20eb43c94fd582d23f527f3c5e1076e1e4a7f2c90112063f8e42b83d49fc3072c3a78fdf8bc6061c17b83b10716213447c87ff03d13f361d68fcc9fbb10c423b4fdb91f223da7ecc5e3074e072c0f4488b91f6222c2994871911223e44384fd78eea3c34768488b91d2222a7eac5c51fa714742b685331e2e3b427e8c8f71f9f23e44824fcd8bc21d247da88f711f224143c94fcb878e1e8a7e4c533111623a43fa81dc9f8f198c3d04fc58eea17c4786cf0d11ed3f0e2ca87749f831c0c3ba4805916220127dfc8f90fe53ef63a08fbb915e22c44764fb987563b7c7dbc3d50ffa240c42b4fb58e921dd27d9c7fd12061fc27d8c18d1db51b662f286d89f5f073c0fb422b807608aa40ac5d3081a14ea338c07f102a23c43e6466f8ce219bc2b4406f843e19c40374fad808a039a7d5c2a90c513ea63348f869f4f20ac1774fa58c821b4a46bc8d70dc1234635380b105720aca074c2eb11a2202a072c0e5001603a27cfc2231f3d3e8e327872c9f431a6c7ce4f9f82ba0ce47a34f9d814a0a827cdc7ed11b2203a7ccc5cd0a793e5e11183330df60c2a434c8a510d13e567b088089f27184430f86d29f2310d40124f8f901623441764ecb84463b2a7c6c15d02fd3e2e0508121018d3e262bd85689f0f19043434f8584ae1a1a7c1c6430d0d01be03782549e3b013478e48c391c2230a7c0c1d503a600927bfc3b9072d1f6647987d89efb175c3c34f7b9206238a7bcc8230f823cfa7bbc12105d53dd60e9839a9ee720a41754f718c9a1b427b7c8e111993db67aa82f288430fe425d84208c770fcc31d852d08153dae3f588e10fb51e3634886570d731ae430588c911e222d23c2c7850b3e1e32035c06b0ad13da61fc84209ecf1ae41768f6591a2232a7b1c7d911a323cc41547cb8f9623427b0c8f110293d7e10e804f0ca6090a40cc6630d0d1f063e088189ebb182c3e588bc89b70fec03584db0cd610e240fc697053d1ef640f87bd10520bb27adc6cf1eb31a8c35285b49eaf0bb47aac81511e220a241ac0a30539208647988208f8b1f1441a4f5390661f5a7a8c3f9009e194c20e4f4f87f2013c329841e906723c440f4817902e23cc41944c980a60952261c4c90b3a130a7a6c8cf0fbb22943ee4f4b8fb63d2647088669e8f1bec1864f45843a013c32982409e872334406c8e1101908be31c8037045d22de3e088b70c153d0635d881f11e2232236cc5cd0af217fa36ac6d50c1e1b6279fc21900b2092a79ec9030ff93cee32587829e73154440088e9112d3cde37d83370e613cd679b8f35152613a454a4f37951e32f42768cc09e6b13dc2788cce9e67015c32d824a9e632fac3878bde9e5f0a5c14886470d093cb605c85b49e571bec321872a9e531d0c793c3d91e4b239c474885a8d1b1a345ba4f2391d621d646e88749e4317942bf850f0bfd1a3633e8b3e8d171a34306868a9b8b099412c8dc49df7179c77d445b88c6116c2b44f1f8ed61da43144ee79dce07f423cc1cf004911ce23c855508e53c761fc85370c9e1082355c79d0f711aa635586a90b693c6e2c181ba9e33160c0de4f1791523c5647c88889e27076c44588e90fe93c462df81db0bde3c3e3f98f0d91f222a2785c47d09493c2624684e49e0f083c5554f0586f605ec0dd4f038bce10c424384fd09bd3c0615282e29dff1d8477ec2a507393bee21884e29df310c42f2850309bd3bde3b387a49deb17342e88b849de7179428485cf0bf93bc63b0878a9ddf0b4c1ce4eed8bc6072c3aa81eb1dd71e4c1ccc8051162242a0dfc1c5071506d60df855903690e5e1cc85b3072d3ba632b869b0dc53b9e0c881cd03f93b9632186849dc70dc41ea4ee18d821b1c3144edf8bc6070c76a4edd8d861b243144edb83a207da76cc2f706b93b5e17b832a9dab0eac7674ed3836e06e404a837e9da317742b685b90be13b3e0c381e89d9b16ec27c84a4816702bc05985b49d9705741854ec9842a08aa763c04501c1) (ReplayFast.packedGroup 6 0x1c020b0c52902c1090610e8240847f087411f4255843e0952300c5e50c0117fe2f285fe8bfb17942fe45418a46150229dc5230a7514fe291853e891f0ff4247441b87f2106a893c0af1d8d10761fc841c89bf179c26f46038bca180a21cc3fb08710ace11082b289c3179c27044dd8bce1372271c5e709c513962f384e48f5317a43d447a18bd21e823d2c5e90f490c36111830c861f088c187430b84460c2a183c223060d0c26111830883f717ac0fd41f58bd607d20fbc5eb03ed07e62f581f88f4717a43d147a78bd21e9a7b7c57f1edd40ae39a902a91a308844684ef38afe3bca892c18b036d43b627b90ec83fb17ac0fe512383ce164c26851218862141423b511f890e1312842d0850e8144763bf84c2a237186434345398a461c8c29c4fc78e6e3f1a88cc84d0ffd445e0dc81bd02e642427f9c5eb1fe544561ff847091171c6c4454f6f8bca173c28485fe90cf1aec7b78866a027172c80951078e36441a889c1c3207d222e28e85cb1115444644788fca21f070c0ee510d8c8e1a22885c7490b961dd27e2c5dd1f89222e3ba816911153f2e2f487671f9521c6438845081fb03f40818024a21311cc23886430cce1a1a883c5cb1f9144160c68eda8be317742f851038aea4362457c8af116223b486750ff8e9e423287ec203037143862e784ff097d3ec62f282031f61436e3a485cb0e2243663a088e511ef23e447b8774917b239439e43d389de43620acd0fd17fe05641e98581117a303a480c8af1162217c1ba83da87a72ffc5ca836b17fe43fc0ac90fd117a17a45ca8c0f0ba2415c3d58203041a17f45a4890114c2139c1d390db07a63bcc281885d180a301c46e80c501e61f9c09948bd972a0dac2f48bfd21c2177445e50e18bba240483088af1162217c1ea83a3074e2d240c681ff21c144060b19020a1ff05645fe50fd97fe2e541b590fc8ebf1d7c3ae8628a1fb2ffc0ac8bfd207a305287dc5a10b661e2a439c8e910e543e645990130ff7218c3fd50f7831a07fc04b81b6a1eb070c76750f38e863fdc47150558bca4152825c5dd0eaa17c482588a6a09b1d5482650f18b7e1d547fec1c5076a3ff42a48eeaa1df1d541d98ff0a04b17ac2188505204943b633e8079080211624afc57d12bd43ae05e84a6a1d304cc13b8130a1cf15d4872c5bf20bd14c628e8530a1c717ac2e8858104061802870c10903f5437e7df8858a1bb1a8484050db972a0dd4480868b1806298433e80791cfe06b46e650d9884a115a86bc5c9215d43561068f20a1a708741a250d182d207727e4c1691f9105660ac8b9517fe0dd47dc47c7800e22943e3495f8e4e257a83dc5230baa41ea814c5e320c240a44534ecf8bc60edc76750cf86de1d02866c51d02c614ca3f9c8a911f21fcc0ef50cb8cfa43261b78742a18f0dfc0da50c582c602f40ed50c38b06025c0a98151015a039c024804508e243062b281b682b305648188b48911f22c444747e990c61fa243fc90310fd40c62f28203206142fe2ca858703b9414e18e81dc8fcb13cc2df85dd08fa39f43f287e71206237443f88ad09a2151c2f7501f8a3a15c40b487170b8a14ca7e7c523203d39f606284ed0265205629188149b9719f42bb8079084a13c422b4c01875a0f524b0c5dd20c23f3c771490185d229820acc159169224046074539882214e2480cbff172a17741e485e91f6207fc4808a6092bf148c2ea9052906f06342f581ff03ea06f40dc80fd02e242420accb9502b230046088b4b0bba0f142f58fb103fe2404531415997fe05645a4876103a20e6c17a883692030ba41ba88bda0c222bc458885f07b520de1d6883690830ba41ed4837972a17ac1ba85e11f6207fc41b8a5f05d20f6442b890310820d6c1ae85491e5209a473e81ad1b9520de1ba857520c2229c45789031162210442f88ed07b21d0c132835a82b30e8c5ca83750bc20e041e2895f12c22d1c2ba9061114e22bc48188b11082240442f88ed0f263b8c1ec87410e861d443a9862f0cee09943058159117a215441b50398bc640e285ec52320a542ee3a090a9a15223da85ccee3214a3f6c42c50b7876a3bae2f08eeaa16b424c3a050b38e9242c20bac17d02ea0092858c711211942be06281daa15b121c2da4fbd8aea3b4438b8fbc9ff317742de87491ff142ae0b485c50e2e3f22854c8f911c9429e3fc88b111f942963a790a38e221dd2775ceeb03d142863458e3ea13f15f40dc50718bd21eb4838509d8b3e16841cd509b8a3a1c3c299453d8a461c9c29e5099890e146a84bc16303b9425604b8f18a1273c544725091811a020c012508f8e2e1d02846c5dd0aea16f47e2508b87820f92421c35d0716210c426c8f9109942264818840a10f1bac8404f7b8e823dec42050859fd6238a841c4251127240c4498550a1031cd439b8628a0ff1e1c3c486a10c921b4a7ecc3ab1f6f3edc7ec507d8b2a3f9a83dc57d0a7941e63818740a0ef0f1c1cd486190c6218283ac9091107237444150739d9a164c0ef50718eb61e8a837c7270baa1e1a836c5dd20c222bc458885f06da0f5281fc5e3076e40fa835c379036941a638887409db30da476c506786f20fba832c3bd07d5418e1b68fb8a0c315d42df85f0a09b1784826505f8bba1d541d98ff8a0bb0e941e58e3aa0b70e941ea4fef86da0eb42f085750b7e3fba0acc35b06c2)) (q (ReplayFast.packedGroup 6 0x18a291dd07d114d48e61fe85b4a46f1c3c84652358ca21caa919c377052d48c691085f0a45f0ee41f3522d8b7217ba915cffb1da10e661cc8794a0ff1d6c1ee907f0f4948a62dc91b52345489e79e91a2a44b159c0fe52239da248861d881cb243f229c79e912ca43b211c42288051d9f241c767521b808e0912341c6810d0618a290cc42f000d485e1268290a42b19243985213913621a420352118ece0e6a907cf4b080d468607991a109a5483607981e6a4173f6c2e187748ddb21ac40946e98dda1ba43145209a04240643c18179240f192c20e4111804a073c08881f4a40b070c0f452038e5e3b02900c187216d47ee8fd852ea3ff1d3c42a51fd8a6647ee78a88bca3f321b447651f7830e413c8fac877120d46a68d481e688b314b422c51f38c863b948f8c6190e5947be0c381e690a70e2c42988fea3731c0c8dc51ed900e23ba8f5d10f23d33c3c2f851b9a372479e47690170be1479637c872ca3c7063c04e51e1815a037a8efc8970e8147763b387a8a3b710c426e51d9810e063c0db51d7912e47561b48740a28f3efc7ed9146a3a71c0c39e51d18b22129a8e7c47d10a947362ab8567036d472e024841aa393159c0dc44c58b6213128e3c0f303d53cce2128f32a29f16e42b684f50802453a8aad1550a6547160fe91c3821e045401251c1889a1cf28c5d18b0f1546fe44b873ca37b1a5442a51bb8cfa1cf28dcc3650e8146de1268070a36b3fec2f751b3812a06d28d8c095037946be2aa8565037546b63298f689e570d0c795834aa35706340de51a98a9e13428d3c3ff08e9469616682af052208dc01251a38762072c89651a18b26079a8cfc4310a2d467635086d2a3370ffc3819018a3333efc0ed51978ac61392465c0f311954656024841ca3271bfc7654771a2221dc283ac4cf20ea1e428c8cee70531463e2b381f6a31b21cc229518b8b5e131a8c4c0eb03f9461e43e87f6a30b0f2c8c1c7670f4546064418802a2ff1d247f350cd8e0643328bec4bf0092107a8bdcee1091212fa8bcc2af0739024e049841308e141f679e8feb1d9f41f47674c018af230028bbc703204145d64828fdb220545ce348862d0cfe1aec45288c0a2e31d243c847c98a3a11dc239842307fe1f2478a852ea2df07440fe5161900222044814fe7876e45847f351018eaa1e4a354c7032201136635484d9091d45b624584c0a2d7109426851698086106a8b3c2d90f51459624485b4a2c702b40735161921620140f6511d9f9e103488e515f821a05428aec5b90e1e3b448adcf170a5d45662df85f10386229c79e81e6a2af3ecc0f351559e2a22a42f85153a1123b628a8c5b90e2e44d28a7c5311e2a453645485ee90e3170420088710a61452e3a48792a29316c42725147a17e1dd28a2c64f0839450e849852e8e67121c26e472f8e66184439751418e1e170c89fd0b50a6544f60748ec8a277109489cc47d09a144de2c984d0a26b17bc78b8532a26706440b051318d661e12897c75b0f49448e3e3889aa22f191420e51038b964012876c82f05d54186027865304893f5e3ad87a29fa73cf445385f49f933d4414a4f9d8eb61e82799c47d099d3c4625185910eed3c1e026841c9e0b20443ee80d09ddb058c8114ee7807e010c29d406580ca15a26e2c1630a7d30062e685fc9207177c89148f98afa445a479c5bd220523c62e28fc891d316f47eb47fd8bba1ff2264c21f0991239e2f58ee691c3177478848df8ade43b246ec5b91fa5236e1b68c0091b315d482f48d386ce3b5a465c3b51dd908ae31f822a918f177483048bb842e3e7245cc2631b8922d61348f32906b086441a481f8432207a117c215045d22c62be8f0490c7080c78341eb8bc607aa2fac5dd0be90bfe10d82fe8497085c12542a184320a8214ec21905390a7e10c829e85470864151440787e6101a204c3f30811102e1f9840a8453085411444d18bbe1342299c51d0a6514be28e852e8be717742f947938bc21e4a0f7c5e303dd079e2f181e683db178c0f647918bc21e4226ac5df09a9133e2ef84ce89a7177c269422d842a08b2113c215044d214e4318852907f218c41f489991622262436c8b110d91fe645887f88f7f23843df47eb91c21faa3e8c8e10fa121964798864901723cc40548a591e6232a43ec8dd10f91f9e46e87e690ef23a443b489791d2239a41dc8e91075225647c889490f723e443d483991f220e237ac9030de9215648188969097240c425442f90aa10ba451c85511b5228642a88c690d721544354485914a12123f1c8a50fc51f4e45287d28fdb23643f6489d91e2227244fc8f111a51f8647887e08deb237c37a460b9172182a44ec8b50c15226e45d860a8b2f22842cb48999146165a44bc89d0b2d225644f85968aa322642a84877912e1542436c89b0aa11f2644a8550890b21dc242442f90da10ba003c7c9000d1f0e3e180068f7f1efc00350b78eaa072c85b512d830e07a62f181e88bdf17742f7512b86661bec0af830a9f9f15ec2e98fcea25306340fb47958bc21e5276ac5e31da914e62ea85389f8f17a47e350478bca411a87bc58321ed3ebe2f58faea02b088c80a50578bd2415a82cc5e520b118ee01c863a9f4308647d04f378ca23cda7a3c2231e8d3bde2f48ef69e13179c7844245843a0912121c21d048510661fc8418883f0fe420f47018a4e) (ReplayFast.packedGroup 6 0x43741be9319047e0df41bc81ad107a2e945ef8717257520f641e826f04ca09ec6e0483d907a09d412f8dc6907b20f46e153198e6e1cd499a87850d423b7498c53358ca20cf439850dd8eb61eb42ea906f21b94aee5298acb17ca2f7c5e884f902d244d2363c5d70d8e1e22843c34b1d2305741874e5da0e21eb43ad9086847f1eb43ad87a50dd641c439b87350f5a1d6c3d29081047e3b743c28651257508fe3d6875b20e2155c920898b0e6e1cd42b187a507d60f9c1be82cd04aa002400a80630de21b042e885d725e60c3c72e823f067a19343c24e5d87ce0df45ca93230a2e11dc79a8e5d1ba609d47485333803e004407353198c9a4c6412053318c9a0902997c37707cd262e4c5932d8f5a4c9e1bc83e6a26b15b489a532186fa0f9a98ec3831cf148a63f488b2a26308040fb498b85ea262c84e85d70ba217543d683eb2646080491482f7226148a66108a6d188e30e46218b5909f215d4914498ba0e2155c3d692151316088486e83f9131b14ec3d6932107d5262e17a839720e21eb43ad87a50f121a842ab92151e764c742ae85e91316437400f83fd0b6a075c10083ea93174c9c83887ad0eb61e943c486a10aae485479d9319003a08744c6898b26571b34995498d85ea0e5c3d6875b0f12263436687ad242a41c42ab875b0f4a1e243508f3b26320bd41cb898d043a0074993932b81c20af24c6c2f713194ca627f85fca0b3083c82c513198422be463f8c7b14f631b40b49130a64f1eb49915325a4821a1a991c20b07d5437683885570f5a1d6c3d292150f123cec86e532183460f9a8dad1b503cd3cee2ea87231e76406298fc1c511e145367df914c9f773eec3a14ff5810e009241ec2691ca10cae1958ff510794c76010802321014c6e022817ea633003c008908083c717342bc860083b307642c481e28ccb199439c53178b7a15d42f853158b7617ba989c77d0b694c461e180fca61f162c43b530d80924c2e05680e0a0e722a443d8fbf0b7e41ca984c0b101c14c1e025804f0a754c163b38c20a4cf061c2ba83b724ce48ee91d85f0a607085c10d835ea03b40740f35301849a009297fc3a322594bf61118221072e2682401c803110620042f180f3084a21dc2c584d0a5f71bc477b51998ffe03142e49198a5f3192439646c187c641c43ad86c10e6a1cdc97bcedd0f114bd6396864f0a754bce2cf85a107394bc615282be87330edc1cc90f4a5df312c976d201183d4bae28c8517102b15ec40a52e98af611da973c6730e854b9602280490a75464e0428105029503f60c880fc88f30e748c9839683f3190414a40fd81fa064e0c881fb03f2064c23c52e3a1021e9a970c0ff020a0092448c047112140b681692df8f46421e84387a4a5bb19fc4508812a54b0814952522b830e070c1db922b03d14b6e0e881f8a5b315642b28474a5af1eb43c24b53886e041c26f4b5196a213ac5a952d58c9e11d293dc00d0615486621e865924310f761ee927aa4bf061c92dd04d24be496a0c8c1cd032207da969c71b11b945562dc9154a5a322ac2f852cf8dda101a899c1cd22654b361d88187251e072c423880503dd4b2e3a090a90ef5212680f8849251d4b2615282c2a58f175c3668788a26315b42e284f9018a17bc47088a90b2621ec78a84a7226214ca92ed01f02d24972962c67f00fe4b0e3e988c4a583135c28b52bf807a038295ec47d09a54aee16682bea15715c485552b9a51e4a5694a91a2a56f0a941cb52b58b5e1e92959c1d306154856838875b0e6a1e1c90a8788a5631bfc18552af82d2171438b92aaa1df43bc426890520994ab60b492ab8ae244fa954c3b907d540be3d7902ea54f1d6c3c352a5877e463e08481faa05f463c30085570ab240ba8fcd1f90e854a8e2838b7ea54315fc2878476a31f16842cf83c3231e0f0c3d1529f877e07ea841c5df21054a7638790b4a53715fc2878602a53303142e481dea16b42d4297528f830e4a3a94bc7af1c9d4a564028846a527211c402912ca5231c4487f528f87623b62946c89911f94a2e1e083eaa4bb497476b4e939e6a146474950bb8e2242ea944c7110e1e3102122c04b0ca20912943c04d1ed14a162c385f09fdb1e547f685ee88cf119c22e85688ccf199c3328568a5071bcc17052818b7214ca920c643248149fe10c822aa4d349a4720527d9fee17ba448c64d24f921264248890a4fb0aec122527b87be390a93cc57124ef170438b913ea4eb10042985273a2223ed2938c71714dd49be38890858e9242143c9526d8e823eee7dd85eea4d7029414e52699c560c6c70552678b12161c775526587723bf2931c2a505794986152839ea4bf212448651418ae2450292ec88f1079496e1d98ed8a4b315c492ac71724a942ee85d90a4a08341044835257904220aa92ad085209937b66f688e524a71c3c2b887409bdb3f6c38791029bb707142e581de9b63376c6d881291bd949462df924f8aea47a2887c5bf221d1ff61d581870ffa0f52926c7cb0d75492e0e281de9fa31d241da91031fa21e4a7fbcff7114d3c5e78b901e907f224441f832aa49301cc14c524789f20314470523f8b8a48fc768507f8e1e1dd2360c75b07ba41fc83887870f121b043249080a48b440c7ed87fea2631c0c8985227a44e1fc2921c04701bd490632087849ee31a9c7b8523f91523efc887523d8606))) (q (q (ReplayFast.packedGroup 6 0x349c7ca8228997f34940938d868bb70f446bd40378622107c01b82ef025e361a01bc311005a089c40888690572107c01b843b0bb633fc2f385e50a2d176e24880db096a00b42f285eb0bb6084c1e782ec8bb7350c6a08639080d00de2f385e51a1a036c28c402786222f246b98d1b083e127415f8027101220447b08833113e21a43e980371b0a18fc01d85db197e34a42238d8709723432694c5e70bd6101c2488d0d05de0474091812f1a5202b408d805300d22f6c6b14d318d360a82686c5e70bca144265fc0730bce157c2f28553087611c425c8517023a051c09d807f00aa34822edcd85007618fc359841f0bb632fc20385e70bca0bbc08e8d311a1a13c427d8ce09a63179c2f284b90a2534362f385eb1a1932fe2f385e50bd61244177811d0a2632fc686cd6b1a1a1a6c7d082a11a52027c9a44cbf8bce179427c84ed09ee32fa32ec1372691176e6c2843b0812101c28e85c11ace1a6c7d0829f054202ac05485db05de34c4253887910fe21543aa86e50dc219742684d318bce179427c84ed19c100de0138311009212ec325841d0876344401b40278622089c0138228806f192c02484bb083a00dc34d880910660a8404f80e119ff047417740379ada33fc01b4d118c66195c96e82289a0b195c33f4cff88be35ac315c12f05dd00de68284651ad9009e31e86330c7e18ac013802d006e361425d841d19fe3c746d0898b1a2133fe67f84651a69107e10a882d10522034419822b044e08a4001802d006e18ac30386330c7a18e420f82b9054235a46988d6f097614dc943441f883e367a696c77f0f65349e02c8bda9a1f17a42f58b33076e2ee267ecbab16660ebc5dc441f9a1e34dc6d18d9d0a6e107a5f1c05904952f8633185e70bd21a843794bdb8cbe092a5ecc69b268d2f4e3628628979312746a94baf80b2196c125449d893a0ad468d4b398cbe4caa24ec49d1a3518ee0e185bf03b514f62798bd6893b35cc69f82310c762ebc24e853d24ce2ce229ec5e70bd22f6c52b814701b604e429e8bd29673179c2f58b39147a051c06d8139166e14f62758d28893b2ebc31d82bb1a7e08c411e823b0bb617a42f285eb0b32154c5f48b3d14a2051c06d8139179e2b246968cfd1a521264249849d0386349c7b483b7225a1ffc7df889503b61d240b1853d17cd2ebe31d823117922ebc0e58bd9076a07ac403890d20992f662f485e517d2072c1d885750bd217945f485e71fa62f6a5eac56d24592ebe11885e70b4e16942f485e50b32154c5d78be917b62ee4279839f073a0cd419b83a32042061c6998be2975f0aec11885a70b4a17942cc8baf17660e7c19b878b030e45fc5f34baf857608c41db85e717aa2ebc2798bd9176e16f43a48ff70be52f662f38baf09e616942cc878b0e4e2ec42ba85b91fa6165493e4bd58bce169c2d285990aa60e7c19a83370f1640845ea8bd917c213cc0c38d338ada48b47fd81ec97ab1d247fc85491fcd2f2615d82310b4e16942f485e50bd616642a98b43167a2f24599839f073a0cd419b83a30f1640846994bc98bd608c42f28b3d0bce2ce4279934e8c77359c69f82310b4e16942f5863b02862f24093934d24ca36445ea934f954a17ac2f28b3d038a16fc3f985f297ab179c2f485e501e62f6c5ea90f115894d3669f93378bca17ac1094d918bce17ac59980f3175d34ce59d8b410ada3fe25e4c2bb0bca17ac5e482128c7734fc6b3863b079e029415d8bc90246343c34b87bd05412f261e780a5266e1a5c6c5463b8bca17ac10982bb046208f411d85990aa604740a380db17920cf419d90211ed2362c6848d871b2236146998055093218ea5e4c55f0ac2154c0dd817b250e11c46c58d091b0e3614223849917914d2e450881ca693018408d5347814a4cde99b82ea9aff00cc1134d579aae35fc6b8826f1aa14d162c086009aef061c1db921d06c5355e6ab8d7704e6353a6abc26b04f2355a9a1c3450a6e0d0a064c035080e3d2c0645341805a3b227a1c639267a3d0c35d533f8cae4cfa99cc0a326714cfe31992dd267b00cc764533b88c23d4299cc69b05de4cde92b82a0a65b0164996533585de3d8c065532d8cb64cae1778f5504954c9630286090d7518ee01584470c7601fc43587d4a647028c15050478b0208348234fd381e613cc7e981eaa633109427784d0a617160410781b8a577082c1f252158df60c2a86ec6191dc941c601e81372615333e8388cbd09de333a838c4eb09ea330275ac6a10d9d3a4e26e84e51cbb04fc28d441f88ca1914021841e9b8f15cc27785ee9b83056c05a8024932f15cc2fa478d8c5a1e324c6c57d011a05e40db498b80861914232841c8d8f1a9c32682b70da51b0615a804701cd08fe83887350f5a1b1c3c286c1047e184c3ad87890baa4c9c39846c78f5a4c8436385d70d8208fc30986210da641c42d085d107f2008c4c587370e6a1eb43ad87a51f0e1bc477f83eb061e082c6e08e928d8f1b0411f907107f2155c3d6932d131a4852360c99704420874007801d0d82088410e821f0f5a0fac15e813905b91b0699582be847f41c439b87ad0eb61e941f583e706fa4c9472e86c70de21b042e88dc3047e370428893231e6a3ad26e0c5630aae37026e1c64b0c9e1e126e0c47508de052428b423f8f5a4c8c3d6875b1cba1b1c3d283e707d61b042e885b720e2) (ReplayFast.packedGroup 6 0x2dc26c48ad9a6a0d2a255c4f9095622b45ea4d85a20e16544454d8183a217ac3b085d70b6935f60ff818d037a3fcc8484d7b88fa4c626bcc7b103c535d61e0823e9ae7054c0a5810d0a2135c608684e49adf0ee41f24d6b9ad626a438789b69adb186c30986869ad71c5c3888a069ad30de41f24d6787f20ff48704d658af2173480c4d6387fa0fec2838d61821a137a6afc3f907f6186c309857f0a1e11bc23880990d0d35762858d4c9ab70fe431286130afa14ec80c817b0e591dc63878770832f065c2b44d599a9a27c26abc77f057d35561fc83fd0a4a1754989901891730ee40eb425d907a097445c8e5504da37226a9c3f907f6160c23a4d51a5b23c621c9c3930b69353e3b0878893ef0ed48e349ef93ee13ac27a89ee93ef27dc27789ec915b21f44564d4d87f20fec04b8d4b8b0611c212ec83d1b9a396412e8e6c8fe716e43f98bd49a8b08c414c4d4393fa27d42008a089a8308c41a2448d8202123426f47718b861dc42994d3f854a0afc19b83968ef7173429d4389854a08f415e4387871216541c347738ee6161c3bd45618b02415a2a9c5610aa6026410581bc9a7703cc8f74d39914e3cf48f74d378696192469ac3430df61caa699c3b911a11086024864b084134be04292169a5b0b5c14b4d2b844608841cf45db8bb63662694c059265522d610b88b49a4b3e1c3c54d23808e4cc2690c6471a3f011c1204d1d8d360a7a68dc7d11045344e323828d1a1f01041204d07850e341a686c7d31021176e1e785da9a171f8407c45a78b4e169477e45a3956e2c9c9338b2e804f168c1bc80269a1319b412a493581ae0092013c935004d33fe235809c926b095c6b98d7b04f209dc1308d891a12341c6af45a39a7e168c49a85e90bd633fc1e68d7499ff34342d18935004e095c2f485eb1a1e06b41e68cff1a1619a41368d55047a1a1a687cd0d0b4624d42f485eb079a009c6b08263035a342a686c5a3126a009c68782570bd217ac1e68d751afa098413b8d0c9a1f35cc6bd82791b1132fe30d82530049188633482548b47344c2d285a7054a0e7c1808223004e095c2f385e90bca15842f585531a1e0cd40dc81bb042632fc09e85a30c36188412a92829a1f0a9401382571aae0afc7d48d0e9a3319a43434d138b4e1694152839f004e17a42f28333065e34643db8d791a9635640d6826d1a2524d62d385a507463bf449a4d198b4a17a42f2859914af1ee43c345a38b4e168c0a18a56926b17a42f589350cba014c5b94d15901220cc7d04d0f9a1e35c46a7825b1ab5343e6878d4d04d63572687c26104b23542686cd611a16341e3348d0380c60952680c697054133fe685827b1b352f865f08d5b1a0e09746a74be197c209641318d0097c3340c1368d4c96731a4435d495da4ce2a9232ac11f00aa01ea013cb39004e02f432a895d057a08c42d285a724ca33fc6c04b398caa36641f08d3e8ef31a7434f928d0ef125764ae8655079e009c6c082cf05920b445f083e11a76348469c8d450242016459c4be19af236946978d651a4e3d547bb495d92ba17a42f58d0d17c20ec4686c6550b4a169c932895d1a1d33fe2f485eb1a1e0ec45f0c3b3168525761d182a70caa08c41bb83e517c2257267ec4910a212f862f385eb05960a4409e934892bb009c32a837707ca4cbc11880bd058e0a9c11085a50b4e49942f485e512ba2f8414c81a11a5a0d2a5f0c2870c8209342b08553116206ec0b88177131200941a286250efe1caa4aec29317c20b9232ac027017a19544ae82bd19fa0a9449a4cfd8caa009c05e8311057a360416882cf1b1a354c6928d291afe3e5469349898446093474886250049257601386551a7e4cdc08e83110bb625724bdc573191925766bc8d5901d235fa49ac3ad0bd217ac1d283ab16d119562d385a51312195419792608cab2624118823b043a009c05e85a70b4a33f41cf8335060234fc2d385a30bca15842f58553042632fc0dd811d027a025c05d80250caa260c49a895d12f616fc2b9923a99fb0a944c44cbf8bca15842f585530426020c0dd4bc98fba031a52bc13d21220a9c05d4989846226242f485eb079a36024c4c5e90bd633f42f485eb13122cd41da8bc6931317a42f583a707522d0a32ec3b707662d7a32ac5e90ac2154c52b8989212206ea24ec5cb0e9e3ff2114c05717b5014e1d88c5c806f02941504027893a2f246b98027006e0c44016822710123d84405882b0452014a2edc5e90bca1ee2114c2ef024634941698d8c80a7085415f82bd045236345f0805305de048c69588b51a45014e177811d025e17ac2f380ad0236014c35085e90bca1bcc32a824b1ac6107e25c92c08453107c6c64037804e35cc5e4849d062200dc15f82bd1b1a08a45f08d88845334242f385eb0bb608a4056865c8bb7179c2f284b9028a145a114c6330452202c4158cbf05dd107e35085e70bd219b43794037804e2f2418880370572347c5f08d1d0c6608a44048f61083e0b3468c441f8cb6092c02c82d31a2900de0138d7317920c4420f880b105600da20fc2290c72362a01bc2ed006e36341688d80806f176c6998d08804f35cc5e483110bce17ac68d841f004e02c401b8cff1a1a046c0308d089a1b0c445e48d731a36107c01382b9006e0bb46868d091a52176c699c1ad1a7d34a66af82c91b0134366c58d250c72)) (q (ReplayFast.packedGroup 6 0xf529e9c18f276d2236443888d1fd621f49e98792a513509c9448c48a85b33b44af8c4aa5ab0ad49c748ad8b06026c1bd8231235e22b41a58f2b25a9445627391148833192c20c5423a112508aa15d1cd24c14fc61d5818727e150a621885052519509e18892890e2e33aaa12c7250e3e18a2a11c8e3211d50861b881cb074e50842a49038a8430e9c1b88ee323be216a8fdc57123f5507e0e583b50eaa4f343c98905120e213444b873d062e0e2aa0ec7c10fb5506e1b8903ca3a719cc8e9540b8afe140c2fe50eb857e0af435990ea883b3d44a05841ca69b061c9a654199e4e1d02a0bc7671e5a0e74357c6af091d50562768f0a8a9b0ebc8a5454b81e611f42e385e303960e9c3a781eb0a961ffc2a68894a8270a6c1c6541189da1342a07c5791f314f869f093631899503611e82be9f230fec7c8540b8c960afa622c711188950266b292070f15501e2bc92e527754fae3af93eaa80b058c38193c4a3371f643e74745912e21cc3a2919b08a14dfe2008c7c826b1f9c09a535188624dfa9a7d35111c9152e2f1847d01e613b49a781e70a9622543ff54038a0e2d4aa00c5070db14ffe3da81e2a7fb1d243a78c5c8393016c0e381c90f861fb40b553fb86da1d029fcc6410d09252623e89488ce322d402b8670a7ef1c9438f9006a7eb1eec3d153f38e4640829f8c5c726a54fbe39186c90f154fb614d82bca7d71e243c3871d1db94fa630a86270e594f9e0a984d702954f960239386a3e318348f8485390a640129f1c6130c4a1cb29bbc21d26ed4f869b1871719dd1ce633782548c2f183430b461b8c36189439c9336a7bf184c30d8684a7bb199c3424c458e1e31129edc6150c3a1a1a9ecc60d250d4f5e1268f2ea7ab185430e821f043a1a1414953d38b2212928d6c04f23594f4623e89491209165e43b8596a79f19f49e6c755076a43ca19dc33b2797012c12153c9a43a0edc1ae53c7846e0d2a8afc46b0d150e46282915e8437086410d8390a78b08c41a55087a10e0d12186c15d06194f0e3338f86a7831a2c71b53bf89ae14429dec6f70e5a183439c53bb8af23e648a2877aa7731184773841ca76f10d46c353b5843a088415e53b387620edc64153b184620af29d7c7ad27054dbe14c82910cd23b92300c7af077a4dbc30053758f5e4dd29d6c3ef07ca0ef43d953ab84620b1a88bc45f222d4ea62b8909aa74f0df41f253a58c9a090a9d1c6a70d9d4e8632191f10d0d185e30b86cea73f10d40458474a5f303cc26851e5a72a4be237cc6f90eda183c8f2539d85761b529cdc74f0e922ee29c2d39527094e663a78749190d4e5e37d9368a72b184430f86cea38f178c8e353939fc22eca9c8c4eb2629124e2498854820f041c0a8538f8162038a9c6c70306894e2e155839ca7131acc16153878ca2090a9c2c6490e55182e1ae836105fe19843054ecf90023b3a9c1c75b0f110b7e15282dea70319f42e0840122854dfe78484e326fb045c012537b8aea16ec38b915aa6f33c348025365a6ca23d29bbc221057d4dd61de83e8a2030ed4880537387820f9a9b8c4eb1949467e23a919f08e54dbe2ab9182a6db3f84621536b886212328adc4f50802456c2f753698ca21cb29b3c4e109ca10c428d53659fd6452a796c5e90ece3cb41ce53638e1e1c4462153618eaa13d493e4f7b86d23dea9afc21d06854d7627a8a8ea6b70da47de532982c63e22042c08526514d6677381b6a6af42a439f5355875a0e945b4535387aa40e442c859526a33f6c851534f88fa03cc0f3918109a13a6674c8e32a69b0ebc81c85951fc947462c391d09d333a642fd8e9ea16b0da485a4c3198621c443878c2a986330c438b8caca66f0fec2928568a6632c3433e8acaa65b17a429185d50eb602ca995c0d301b20092892c57d02e644928a1c57122854ca6082824d02a201c421b8510a6270c040b0c18b02c147262ab91c8a5bb063c03851b7820a430621a91b68aab155486052db8a5a3b02953c0971ada354a946c47708e219147b4528380c200f404e52618f763f2a91fc583036e06e404d837ea11f15c4847522d920a21341c549498a3a170444a4947928e252401251ff82f645fa3e2c7130e0e0bfc305c7c50c15450e8a18744a38f072c8ff4f7b9ef64a3a3b8c5710ee145fe1bd91b2a2bb0d2c1a186fb061d3c260898f08a2a3063c04481b6a16b15dc2e084010e2e42d289ac09b06f606d2898c3c525b543863ad87a325be155c79d50598e6a0c2a817c57f0a0617fa815c5c708024a727fec10d0de2138a7fbd0210ef61c0c1ff87451fcf3c8c2284fdf8bc23fac4498fd38b1a1e4a7cac5070bfe15542ac84df0b6207d27c4c5c124e9188e30e821f0442188c37982de9a2309bc6884f5584ca4cb2748c5bf247537360e58fde9b931eb49534da5830e3f9a6a2c57522a121c62b7887091d31c6c474437786ee35122a9c37d0aa532fe10f8cbe8cbb0eb432e4da38b7244d237ac26d2681024e2bd80928a4315b48ae44858a421bd2217c3f709090fd61fa842e9b43198c7c34d9f8b9e4ca2360c18d226108ae05886c0842b085411543bb831a0eea3bdc5790ef536762c090588413082481742458682091229cc57b0a71366e3aa83a90f253646181902a9b1b15c46c24d8b82d248fa6c4c20f03c50eee10083ba9b0f148c7c44d3589de109426744d98b6a) (q (ReplayFast.packedGroup 6 0x2c3261dc17118754cb6831947e816f175429185e90ec23e0401285b5265a02dc0a540ff812e1754892947701fe00928dbc097236d51fea1d8b24a8e715d4a39547d86f638caa3dc2a505b951e67c091a481ff4cb407f54778b0605e48c35475a12e4082a39c85710be3be67f590171df151c60e181dea847508c94751b7831e46daa37c8591f7e42fa7bdc5710e2e3deaa30c1c320714c4e381940ea543059c891520b84760af2114c2630451456e1e88e208ffb0dc42ba87fc9ffb10c47fe509b844608841cb4af38a165182578caf309d62bc2815c5931da93fde0758150839301440e48cb69f33052c0b180bd0c7537663a7920a8393072482387bb1c85110e44b85770e7911064548fbf221d07260288c9b1f32072402885e30b8e456c28e870f0ae23fdc9898401286a14bc0c38887205647ec4498365286e10942218441012a250c652841b0a0e37627fbc70f0b8e3fda256c555036a11c41b284ac9fef025c28785710a3a16042f181870f923fdc339909aa2b73e640288caa9fef025c3a0873d06ca19cc84a856525413e660288c9b03921b6428780511f3215dc6484f9980a2072436c850f0a0e3e642e38ff71922178c6528c2f084a47540c388e311ca224c7ed858d0ee93fde36c85070a1e139c2e6857923fe05ec9dd8ee7036a0d9464885cd0af232945e184250cfa3fda7ccc5790e061c447cc817b185d072602881c91961426e8fd88e307fe224c21184708393014464d81c90f7616f42ba805128a222a44558f15112e456ca378e4f0e5e32ac5ff909b219e058c4568bc2a8df01443878caaa2b716f42ba8cab0e1e456c64851ef81d647baa36c2e3289701a412a542ba24a00926a4c64b0c9240620e4c7bb1a92512c0288cb1193615d4a2888ab0392225c62c942b28b630baa15c051196215d48ff817b1786432c7488c911972025ca15546b82c6443a80ec1c311c6239479e8fbf2039519e61290cb1731516e38891d4910b221440381e6a8970144583544384624bc2a20d32b057950be381853e839322a47df81c30bc61d3c0e48ddaa7031a2c726937f8cfa2f0a989c05119214c0e94288eca37f46fc4834889a29622249d45285a02e4c5a93ad2e10295446638790fe91ef413c47b89048f8b44641c644278b8215c428e81870bc619f49c090cb279a47e447188e5084e42247f58f1506ba1e4c93a87530f89450e2b890df8b861c3c9fd90a92009432e2bb90ca9f6f15c438790ce9f37437c0ef422d805a08b2632cc6526fe31ba77cd2850f2530ee0e9931281ff03fc0a54ad986da3eda028c36d00a1250e0478177036901467dc80508a1b143436c405180a22caa40bc59d1df10bfe06a814c80a3510402841c78b860166387900480a3014402c81c720c62ca20e3d06306da014402c81c7030e0eac1ea885721120d7417a83c7256e2b620e3cfd915ed016661d83111fb215d4a2888b310c222ac44b88a721123cf41b683ab030e512ca2d8ed506c21d0c1ec81ed0e0a071c02c865b04ca0bfc40b824a8c9f0f1ca1f45db8cea448a24bc6130049105639484150a81072645388a91fb6125a028cfd900a2418c57c405198760c4402890630e1e170c2b8851d0bc60db41d5818727f64a748a088e307e600e479e908911263b540f69303039112b61ff914280a3510c61d85810bb60f3c29186d903c617340bd864f0a121ed46ad877b0ece12d425685b520c605ec81087031f3606e40c7805112860db4a174f9b86f6519a327cc3b062205ec36c85cd0b021dec810864f277206d48928f9720c60cf41bd946708be3e6aa34c3c7256d3e6e7158db71bf2382c71f8157005618cc13a816d1f3608b2a33c68b266238fa4fbc1cb13ed517e2b8870f27f501460ea8f8102ea105c7738050a8934b94070518788263b9c9728051a60e0142807c5710e1e4b2a0f4d00f03d13cce2748f329e2311f48c384a498775124a34945f18a230ec9338c4898773c44a2494691876517c1e785cf28cd51a6a34944186da51029d4c5c3275151a6a2f944920c62bb2a33c7b526893c9e793873ea8cb170c8025463997a19f45e8546181b6054aa2fd44928be3f648318ade9fb30db47ec545f87560f1c71d545d89fe17faa2cc50f0db146368c688aaa897061ca25448989120ac4358544b86ba211c80b880528b150be2bb83ab285d5126a1d944928960dc47dc8b26a8b74fec47188ed1e7a405ca2cced50b1217c2a2bc72f1c8151563a3908ca8a716442c290a2a8a316f42f8544f9146204aa26c5bd24db15d4936544ba8923c442c08cdb1ede411c2e785ff09ce13fc6658a9f19ca03cc2bb83ab030e200c0f6544987564d4e388837107aa216c44b944526a6162481c54458a921d0224bc5c710aa125c3bb53f1a5722bea7d1c53b1f464082788d06327e22ba2714c5c71e21384e85381de9b7f38a46df826d1c254fc69f89444a34f108c8d342c1854a0b028efc54923bd511e3c691d0a88b418c5955443a0c62c8a478c5710e2e23c2a20c3af0e923f929f8c37127e150fe15292f291e3070c478543d86ea0ba41ec513989d644e2a1dc57506da1ff2a1cc36918651f160ab87c4a8631004a184bbb86de2eeaa1bc36f178550d661790b5192150ce1b48c2ea82311f4a0853c586f64f12a18c5710b8214ba8d2c767078e47748d2839ca85f1d04a13c8ef10c2) (ReplayFast.packedGroup 6 0x17ba080c4e71fa62c1c4f289e1090e0bfc5a980bd004a04040a6448da24a15f42eb91b30aaa408c1b28703091a49b42df8b06891b15f429d83f909ce3f4c4f0848d1b69250e61789d519551f2625680f5016e0dfc0da842782c6109c58344ad81ea15dc0429047016e07242f1895f095a02543e48ca91782061c28e867d06de47e42118425194614042438d608f9312b404a80f50aee02dc7e385bf0be222ac44b87c8895b021482380b7196203d42bb80b71f8e070c2df85f1115222ac7df8897212e12b23e4d0cb178512b62bb917f036a0d949bf8742884f15dc89042ff8b7e47a431d40f5810a411c05b80f5291a025c28582ff095a30b465487170ae247544728f15203e109a256c2ff010a5234285809701ea411c05b8575084e070c2df85f1114e22a479e8fbf28d6025c91f81811fee079a17fc085208e02dc6588fc70386523404b80850a1615d42df85f1114e22a479e8fbf05fe058c31d80bd23de053217fc0970b06524c2858d5d22fe45440db8555030211dc23881e727b6103c07582ff0049109e2c185e315c22c0c582871706d2061c2b885b9227e1f240b18673095903fe1bd894281eb021405b81c90afa523404b8d5d0a163f3c206910913c245ea042c0b7193603fc4e980b7010a42d46554085810a07242e885810bfe141c05b856101fe15dc4e98cab1972278c4ef8ca5185e0edc0c38425084e3f7c5e18887265245fa042c08513a602dc07a8c2d16022c12584c67d084a21c60b1887081ff02dc0e480ff0ba2325255fc2a70585274e64b81c9016e2afc4e985611612225c7678cb89613158465c85770876061c8ea925b0e0631646b2940f0ec2013458449d3810a274a64bc1c9016e175407f8c959e423242584c5d528112afe4af8c2e810b02dc0428abf16124d6c64b4b09957e02142f680ff016e4dec6554abf810a17b407f843b01ea02dc61394351855275678b8ed0934b19f41b98742810b02dc64d85ed01fe15d405b84f50b7617bc45488ab1f7e225c4d28085157e07242be85751912275255fc57524762c22042c5750b7617b407f84f50bde02dc07a81c90baa2afc4538f3d087627944f08085291d322638191d4934b02dc2f680f501fe07242ea8abf114e3cf421d85751346269457091a3182e0214a454abf9156225c4548fbf0afa10ec2ba946723aa1c0c8108163221e2afa580cca90ae205a41b4927681ff02dc07f8cb095ff199c34340ff81fe02dc2ba8aff193e2c042ba80f5016e16ec7e3948b0be222ac44b8e91195e50e48474b018aea02dc64f80b7012e44942c1857501ea07242dd87b9160e17c445488ab1f7e225ca4589d50e0648543a08e31062a443a4eac5d513a92bfe2ba80b7192a3a4457f49d5a8d6408207fc0ff13a702dc65840ff816e03fc04b8c9081ff03d405b81c9203632246138b0106d203fc7de8c9681ff274c4ea91b701fd2c0605b8575218e058c58091218b7e47aa80dc57501ea02dc2dd914f237232447e381c30be2229c4548f3d1f7e406c0b19478a03716ec2ba85f11156225c454887b114e3cf42c180b7236648fc1b2818103ce03ac3a1867325b244841ff93712922423c80d8ca0a92330a480dd01b1e15469e28e8531234e224a8dcd14f0b7615d48dc81631f8e070c2f888a711523cf47df94798c7602f48f7814aa37307242ea857d0b7615d48d991b92041453e07a837f036a058c2dd8575016e47ac583442786de109a64fcc9f1d222c0207ac0b701ea32c27ccc2f506c503d607a8577016e453c0e185bf0be2229c4558f3d112e061c86581e701d63e6404a8bc29f3316fc2bb85f111523efc05b8f991785453e07a85770392257c05b914f22fe2c0427a93151156225c55fd0cb157d453e0b18b01229e2c0a07ac0b7196202dc7e380f50aea3a4465c51798aea3a4207acfc7016e523465880f5292119ee7c09179004903d60e480970b06524c4af80b7193627844f28cab01ea2f0c1bd947881eb070c2df85750be2229c79e818703ce178c28e889300b6108c4ef89e31156225c4548f1510f6432486786730cb219ec383847708ea448427383ff194a14c423e80f502ce059442a84a30d26448aa48c0b7292232c2a49c18b02e206daa48c0b70aea16fc2f888a71e7a523e8d18c58a91b02dc6484f999f3245faa3cc943212a159c0c79478a9173a44619548587623162a3fc3b118a94e0621d87b9270145ee2eb850b01323f3c206871d08e61a048bd8682a5cb21dc45551d9a04215042bd8f509fa713bc6524fc98c963da2029c3b700a53f1e05b8b069b6b15f48ec853b082e00926b9c70327f5211e7f2946f07a91ff67e393f91dca1e0a05bd063290a51fc0e487fd016e02542bb843b0bc62c9459685d1208e16041d78b170bfe141c0c3836d163a10947ef884711c6221c1b093fb0e86091c38186731ae62ba48478b231f9235926b9c95f22fe4ca459140b78ac22c92042c095224a15f42ea85611ae64b9405b818f01091ff61b687fd290a0254a3f857703922ba44af837b22fe2c8c6da81631da216e445488ab1e2a225c298844d0e85211e423884510da241c7e94ef991c63be44765489914620728a2c53b228a4082a42d063290a2b2a8f3d0f30e86161c8f35487874e0ebc57e5485a8fe10ec345867d1c7d520ea3983d4a9033b843c5547fa0c64cb40e485d11e42))))) (q (q (q (ReplayFast.packedGroup 6 0x45440b1817b031e4254083915706ca50e447081c3203a150c0f087f121124a3c61e8c49186e11f497391c7183d4a3ea1c928f0416025c89293a1017a4cac8a8816302f6063c84a83652872455c470945918fe4b9e1058097224a4e84995818f01b2516497082a50772169c17183eb276e1e6c3d9501d8416025c9d080bd224a4cac8a8816302f6063c84a8365287203640698f9122ae2384105915102f6516404b8af325ce30dc66b81870e22172c80e91d4a5cf070c04b820b020e063c84a836522a2058c05e94590b92076c3f887f50fee3cf4844889710fa061c8d1912d03ce0e8c07592dd048e0d7c17a92e7256e31ca973c20b017a063c84a809706ca160c78583ff25ce11d2470c5752812070c470544d8ce63eee2ba8fbaa2af025c10591252742036427392e102a118ee0c381c322ae18eaa1cc097041644949d0932b22a205ec06c818f15e650e2083c505020d50e61058097254a4b840a884e70a1e2e24a1acb7b171e15d498a88ab112e516c5ac53db8b7e18ec9d2cfbf115217ca9d0c20b012e44940a593a527b60de41be93a125c15026595944d0e222ba29d0c0970b06104c4c681790a7e4e8496c51b5838615d42df91b4a7b7025c105814b224a06d40bc92e0a797311c9668c7e829b15d40a653c38aea45629d2c0970416052c89285d528ee4b829b1cbe127860972914c0970b0611c423a813b0d0e19a496e506b8416025c83551c9840e3c827e0d1cf026748a40994e0d9f82503a704ce0d1c1123ce1e1823f189a1e3c9d289b111e526a6787901291e74d8c2ab8201031a0f0c0fb85a1032208fc4799381239200446ad817e91e71d3c100818d078607dc2d0823f06ca23cc38793cb1ab626a29e5cae926c60d941be83c30b9608040c681f703823ebc0c885750be222a44558fbf112e07743a1816326d647348a8809100494d8e1e1823f189a1e3c9d293cb26c643fa9e5c201031a0f0c0fb85b30f5216b42d08faf032217ac2be93590ad2136c4d88f90a74b311c1048c4ea70306f40dc8061007e370224bc21d092e090a9bec64704854de6294852302fd4dae5d2867d18694a7e0c68201253d4d662be817926b14d7e37d8308a6b7063495241ef8396061c1d881eea29b171c062914d1bb54d561a093caa6530154014811f00fd4c4e98982cf05794c4e02593a5059e0b0a0f6c4f303d94bd626c92249ddf07443b38eef204d42f62be90bca30f15ec8c34e9d9d1a39941898e9ca3d313cc8f44e618b963efc7ed90131cc24012786c7f111ea404c8818e6182c64c4a72bc57d0ba64bd48114e379da23c348814e1f8f5e078a19ec33d270d3846137933c9c1f395c73082651ca538267038e0904f2383a706ce0d04de09ac71b4e0d9c4a09cc70f4df79c2237dc2968e0ca5f31d6c2e887ab0f0d4b460c682011e31473e2dd84f90be53e562ef85bb239d1e0e2ea875b0f0522160858f95040e16742d084df0aca07d2269c4d30f26241c4858877100a163c0f744d38b2a163479c81ee88ab13cc22a88a7110a134a941c18d040607ea940c00d00120c2c30c8254a4ef113420352399aba32c20f4c3ab030e070c0f44837906e07346be4ffba3463fec98b4fc79f8e0d1a860c5bf0be1115643f8f3d08a9134e2f985f50b0a134a0f6c5bd0be507ae27981ed114e07aa045c08b218148d61d593549f2b081c7ca52098ada4a024a1c56d12853e262b78f88a3f304dc94151518b0645423bcc6970ef146ee2bb91baa3ef1754904498982ba2622401c4f1100547be2f091f6a3d313ec66051b9a32e1e9a8dbc5bd26f251428d0cfeb220146060c38eea83d703cc27991a10bea16242c2854703d6460497c44d38a92134a442c5890be5134e079888509a546a6378918c888303cc27991a10be60e8c45387a91e7a21fc36d8440932f13ec4cb51a189e617cc0f688a6a31b0f1c8ee514f8e9244fe1b39036a26f0b0c9d282bca2430ff41fc84c6a18f1d243bb50b58a52149c1854b538de22d4a856c70311b93f4e7e98c9083db21fc79e80f303da07ac2a79136a0d3026c8344ef98aea3be27fec5051ff9179e1bd85e6a12714149b550698b064b640dd501b9e560a627fbc52524713f1e91a83429e47203499e4c8b950213cc6454d5d9aba324278bc4c70986121c28c4d6189f613bc5424d5d89f62a22481c0f309e6240a64fc42308a5325e111935e992b022478d4b53821a1404270c48709c12c0e366878a96031c5c8ea49d39e1a1dda4a1c5b90a5d0c3e2948527061d1f2612692dc8e670dc4834472385d22e522f3c09b1e3512b62f390ac882f105c29d411382264df2220c44109591ba643288c0895b13cc8d0445581e64684220c54f09a9109e3828f5c8203121c27e91da81eb0f1c96f40b788fa03cc8d44085839202dc042904701ea10ec256810100e602542138c2d178219f41b98441034e02549e04441a08e2f041b9867d160a11046548717203e424c39f4441a08e2f0433e89db13ba175c2be90230a761c0c38e872307fe115421184251946140439986e92701109e22080f5016e109c05b808501ea15dc08080950afa408c381937f160e110c2df92d0891b13bc8c68dc688ab15dc39f8f2308a904060429047016e32c40808441895a02dc4a18b06820302dc58380b7010a03d42bb912503921f24246816302f204040a6c5bf0882) (ReplayFast.packedGroup 6 0x41c04b8af302be2c545bc8c6b109233420afc20b0aa611741bc8107029a0df4953855f02c6025c0ad858302be156a2afc0970b0645440db818b2655156e94d8365201249e463c443584160de41be92a706ca0f7c07e84350ab608fc93c855f1701156e2ad927918f2497c676455f99d63f8463c4435812e160c10585e51b3a143c790872f02a24a340758565086a16642cd87110abd166e77a92cd18f9166638b855e8aab160c04b820b06f20df41b285990a1e3c843018151251a16841ef80eb0aaa1b040b18bd1174a166c93c8bb08b374b342d2459997ba2f3c5648ba3176617040b4901f038a3c4a0afc307202a057c0db455b96f249e45c04553812e082c0a9850f029603ac22e837902b6156c87b85528ab711740cc92a50ab5149e12a93d90a4d157e6c78dd51d0609ec1318eb91cea199c12a455b82b611741bc820b012e052c07581530a1e154e9e58b8888bb053410580971e3206d40c5818f08ba4a9c995814b25c205dc98992ba891f15c48fe445d820e11741058097036a2bcc08381631e32063c0c5815b029a0364069932b02fe357c6a9894d13f208c450086730b920f941488571077226249c691fc82b7041c10580970bda056c1be8f19036a062c24780d901a605fc1f7823107ca0a441dc83c113120b243d98d570689123e0ad810708bb082c04b814b06fa3c640c581b507ca0df416a8291046208cc0bf415b8aea082c04b8af3020e160c0a692a702b6063c0c5932b0736054c273814b01d606340c085dd0bde229c45488ab1e2a225c22e848f236a407c59f8b59219241ac3398163234d123e2ba8b0115d24b840bb906a88bb2e0c9e18b22873716e42dd85bf1625056e10580970b0606dc0ad80d900960b1c2c18097041642540ad8009036e013429380d902a6139c025816306ca041c579839b0b7e513404b8583041606dc0ad804d08ea10cc2af855b0ac64254004852700960974579810702c603640a580eb02a6139c282839b0d6600340058379254e17b40a682bd0d4e123c952926303ae16642ec85b50e8e11742a945999dba1d7415e9263059e0c1c1f5877f0e01149e03782550cd211d21cdc36506f2166412e9363107a19047c3859b0a4e16ac2d690b50c2e1cc46e4878707be1b041cd88068b332aec56392791585056e0ad820b012e160c08381b702c642541bc8af306ca2ba458b9279164511762df81c308b9056e952815a8aa72d043b88b3a82b7154c306820b212a0de404b8583036e041c0bf801504aa16fc0ad8af302c60d942ba91eb0b4a09747af847309ce16622d2cb3b166e49e45984599970635145ac445d9a7217ca0adc20b212a0de404b8583036e154c308860f0c1a2bcc083942902c60d9495385ed029a19cc32386410c8619140bf8015003614a40ad82550b32169422e815102a603ac05e92f10eda1e1496b83df032218ec45c8807956a2ba459685751a8a4f3457a463b926618ec57881ef100e24348268b2c92672d445c1927916f51db60a980bd02a203ac24783650bda17642da876d262224cc4ad85bf179a271c61f84eb18712f3663684eb18e9271e0e281e10fea20ec9f08ed692b72bc457492cd156924ce98889328b4b160c294867308e2139c2b4866525ae0de41b2895b281116662f48be10b321ecc7988da68b3316942cc878a8aa7082c84a837906ca025c2c181b7020e2bcc94382430aa610cc23a84710ce619a427389c70cce2f847dd85b90b762f324e3c52902fd256e1b288b98b7e3eea3c0c71b263d154e105909506f2025c2c181b7020e05fc0ae815b0a52006c1218af3250e50a4953814d0aa60afc45c875f1dba1a1c239847509ce158c2af87809173082c84a83790486154c15f80970b0606dc083817f02b62bcc94385290bda176434386cf08ea1a94351855f0b69154e105909506f2025c5798583036e041c943817f003614a40ad815d0aa650a405e820b012e2bcc2c181b7020e4a1c0b1909506f20d94953814d0d0e11cc23a84e70276158c2af81f5117224cea0493db286922e63af8fab0f030d9430f8701091e1c0c2da85b724d9154e121820b012e2bcc2c1810728524a9c0a682c7226e1a1c3538475091e18a436785630abe1d7438087810b690536083820b012e2bcc2c186150c3a003c01085531ed205341bc853902fe06da29cc0970d0e4b620a6c0970d0e3542083c097020e154c1059459029a14e22a9c21d043e0df41484539843a087c30e861512fe1a1c12e414da6b6041c10e821f0c3a18541058097029a0df4343825d1309053610e821f0c3a18542c18f19036a0a442b281630d0e11dc12e84e712b6053449941078416516404b91250b06041c6a692a70aa647fc1be92d10a724eb445c89c7141e26b47f089689173082c0da816309ce22e2470cd0d042922e64a8814d12e114e600f83e507de22e46aa41078416025c8928af327420364069932b1f2245440c7909506fa238429c85d524523c7404b820b2656041c0c7909501b2034c7c892e125ba32fc3af878b0f0e1b0c15c87ad07be1bcc17148e1812e082c89293a12656063c84a836522a205ec0b180bd28b250e48ab88e1187a2c9c5738fe125ce2bda61ec20b012e2bcc89293a1017a4cac8a8816302f6063c84a83652872455c4709459187a17242e58cd6987b082c04b8af328b24e8405e91252656)) (q (ReplayFast.packedGroup 6 0x473a787c0c5239e3c3c0ec52e782f614fa95ac36d0e85300e0c681ff206929866018adb218629847b790c301ca4ad47b78c04a5b321e425352d78e0642f2861cf6f0a1e430a968c18d021207d2966c75517994ad60628dde8b1f200c43b858f24194a9e4498887286145a620d916903694a3e2e78538a51b191422f8688a50f3c3c94c5285a1ea49dc3ff527988d6146a0aec6fb02b93e4e3ae8f7d1f25497638b91b186d2497241fd01f02d220fa790c02f1e4139c610591b09cd739c41378e6aa4ef3efc94c441b809a106a938c1a71e3a11d292fc805234548c62be85eb031a4a7c9ac861b2385075e00f802303ae3fda801c3a52005445e25a9116a45b19148ca52298f9a01ea912c02b010106ce0d987389e7f196c33f934b1e7d484e44f86e2a3fb15f480c51eb8086481a8f1c20d0109239e8e188e6890b03fc0124111831a03fc1bd8eeb037a06e428a808702e2044217cc70905f212128efcf450a7d3c9679293faa14f42948539012a373080c9ff51a7841e0de49ba518b8c7e1024376c6ed042945b61099165831a45ba8adc0950295242621284f109a916162ba84ef0b0a4c6443f8883114e24242f785870f2516162ba85910b0a49f2534d06914d1455e2b890858e1e42128aac3ab2909353e2eb86cd1a9d454e3879154a2a308141f2514183a216d2898d2b5237144460e19298a1c3004c07050d18b920314a0a5099a1f217ba82dc7b31a31412e2ea85b4a06f3cf4902501d831a0f148b7501ba132139280ac20f0b020de40bd898903693fe604781ba9f570e5c1ce81d32429240648088c68aa706340ff8ff30aa64242099c1330be50f5e075812107ae07f25bcc0eb0de22de27cac181288a0d940dc4f8d812a06ea358c6b128493de608491309ed3175c366918a9e6312d49864b15831a2c5257fc64715fd194632893549e4318c493b4f1983a21d9c1e4839c8b4b197c34d85a491773d844198f3f0c1222ea789c6410d9d3c462e9840d097d15961e581190f5216bc2d984e50aca07f277ac7ab21c13bae1bd8ee781363c6270ec2bd17fd0a5e14c8297046e093433d40af815e03825aace1d16a9213e11182210741210e3a7871106e20bdc4218589214642ec47a854922a5210e1c5884323be213a741c051169139965ac82f716c907264b681c91245397e0288b3e9cb701445224b5596aa2d6a70ec7110e2e2e126eecddd023e36ca70bc3a516c937fe7a580ce96ab1c3c5aa4065831e01926fecdfd152d08b631e822c9bfb1c3c9384dd58e1e440c88893a89b93073c0fa4da7830e070c775431b86360c5c1908e5a8637397c18d8e88847f0ef411f4d8f811202446bec0251f024e2a6abc3671f7135562e290d09aa707fc8824d5184062122310c2850c4135160d8819d0ad134e631c933c9a330ee49974d0d811e3432335c087049a4b74172866b1e5d34360bb8237203533462e7945c997f07146ed838d017a4fb2634c75507660bdc916904c987b16fc91841bf8e9e06fa5bec1d116f92f862ba8ff8979f1d245e6c36d206d235e45b88d68693440c0b182f50e060d225c0d1650c512df61e28efe96f313fc2704b158406160458a928296ef0eb44234b5190c22c4a58ad38103ed2bce5798b1386da416a579d28510bd214e3a7885295e315d48254ac7831e022478c49c7a44a1ea2246c573084a12324c4c5cd1dce4eea06bc0d701ba00924adc4eb262a3e54453494d87e6484a499ce3b22b638ca470c3b9056522e67bc88ba864737e472083231c6500de34b8036910b126422384069093160430143838d16190c89583330df61a1c333857b0e61095671d83831c3901be3238d1880db01bc12a806d0ad120f61dc92b6845f0c94117481d8cbe09646944807856e344a18ece0b1c42096470b4319863237f4732831d1cb50c6618c8dff0636380218cc32506323a323b8c15702d91db601788e100fd18ee07c87e3104916ae40e88270b4b092c00282a08b3716cc0fe457f8a1e15fc2fe4599841a4d122afc5831f22009404484708ab70f0c11f4555831a06f46be8553827e07340fa4539841e4d1205bc87f1e7a070c05b45298b92503c6b2816307fe3c440ec45278a0e2212285c18f03fe040c0fa40d5812e160c2e9840d102a142ca3b847102e63e4406a916c89a706e48f181b488bb06d49dc86d8886b399c70183191d1d06666eb844d1d65057e219847482bb0ce4765415b8c861cb20a8c44f151d041e1058151020e4aa20a6cfc908e9041e083815108ba0f7c95b410782a211741be92a706f20534083820b012e160c0ad815d036e062c18586110c3214e47af926282bb082c083814d08ba0de41be92a702b605440ae817f0096498a0adc0d91f1a157a0a8c45d06f2057c0ad820b012e2bcc083814d0aa6036405e855506fa4a9c2af816302a24a6c61b8c410b82160c0bf80150a4e14a40cc836522824aac62487030f0a22449b1415186fa4a9c1bc836504160f7c07e8c47012e160c1058d9d0a1e1ebc0a8928d01d6108c62185712282308c5ad818718a2178c1d884d282bf082c0a6845d06fa4a9c2a9855f02c6025c579810702b602f406c855506ca057c1ef843501fa156c6ce850f02a203ac2cc8c6f228231a22ccd2cd16ee45045be455b96f231aca118cd082bf082c22e837d029a4a9c2a9855f03324a94105929b02b6) (ReplayFast.packedGroup 6 0x70c06f83f10c4a008c1078911140e40fc50483bd0c02469c6b6491192a20fc44ff801101be177c28e8571122210944958187112621dc4438801203e43d44db91a7144524ae387820f1c8124462b881c313e6441c4d391a7207e27d2487c3f91aca28122dbc5710a3a177c21292a686431604190452586e2520a06fc9510022418c4f2801101be499c1f8823f143d037e6ce8a0c802325c42f5818d01be3a74008897107e214945078b7d13251496008897107e20eec4ee80df179e284a06fc97107e200441e48fb1141900464b8801101be0eec4e743d787ae17c2008c01112e113560c690de802300441f8c0df139d0f5ea1a88aa80230f5c00885eb031a15f430d43d787e20f5c7fb874727b62f344ec923713d10fc61eb8ff70e8e4f6c0088a2313ee42321ebc5b7002207442f689ff07e2176424883d709aa14945e789548a4b14945e78a068a4b231c4548fdb0a4a0f14a1f899c8a4b1c3c88544d593fe074400885b707e217b42ec849107ae27644f484a38e9248da1f8c1d107e20f1477f8bfe87e30ff42928d8109aa16dc00889ff07e2128c7f78944894727fc27583fd0a4a36042ac85570bda17ac1fd836d075a0f1481a8d4503fe160c2898ea087e30ff42928d810ede15d41f8890f141227f423e84eb2722229c45488ab10fe21ec44b836d27f61d0c38385831a8627d4251878d1e650f5e31286130e5617b43db89eb121e282451189f712b2063472783d703fe24ba26ac0110bd650c2008c9ed0ece3fdc2db857507f217c4455889709aa00444a0895528b64fec9dc893a80231d9c7fb85b70aea17c426a88ab112e27b40088023003e00644a0895528be251a26ac9ef13da135449589912846263a26ac7671fee16dc2ba85f1114e21fc2f689ed0922176426a89f10ece3fdc2f684910bb216dc2ba85f11156225c1fc93fb0e0614fc0b18f0f1256354c48844d58ece3fdc2e983c903a2155c2ac857b204e07f436d80eb09a927be4f789f192562ffa4f7c7671fee27b42db85750be222ac44b892b28be26724f6c3fd0a4a36044fd83c922ca27fc2ba9391114e21fc27583fd0a4a36042f680eb1af64af436d90270aae159c76d89f107f20fec4f68141027a11c24f6c51708dd13564ff89ef257a135421289ec9ce30c2c21a4dc786fa39c26d1c3bd0f5e0f9a6b6c30b213925362e193fe8fe743d43ff8fbf1aa91dce04b8474885322cc3f4813087af15b427985f3116621844548fdb1e2a229c43f852f1b461dd43b980390b2a16443a6874b0c6e1fcc1eb931909a210a44a64d59838634ea68bc379257524ae3b38ff7079250fa48fc3bf265d037e06f895088df160c1fc83fb08de11c404d8d6c81bf24ac2df89ff01be15d468b90951216405c2f78dc709ce356448f50959b0625c42ad904d143d345e4ff892b142e345c4fd9095142d345e2ba83f92722345c4545095a84644645024d838aea30f2495ca0d01be189430989511b3a285c9e5892b0e56440c47a8feb209a287c10792969a2f3f6c7df85bf038a1d3c6ed895b0eee12846c149f987861b024fbca090e1e288a495ca050e1e285a48fc4f3124d0166854805892030ba448040df93ca51344fb80df1abe283248ec1ff031a463a393c47d13f113060ff818d2129037e4fb89e513fe51743938951038a345c48f84c10bbe24bc06f87551b364f4448e44c1870213048a1892aa15342a49294d17941a25441b6903d143e50544b881c50702004400f84c10406285c7b7874f1a2e27eaa32d465286a23eaa1ccf2507b550d644b93fa8e4f2544502945d0e4e28341fc877b1aca058c3819439142d1c9e4fb89e528ba15ec1fc85d50a764064393870302c650d450f9467107251e642c8b12a86b50d481e54678702130446989aca8bb2794a26cb5112a14fb61d293eca873172c80987fb11fe4012a1ac37112be26d24fbc95113ca27dca1a518f8796463aa1acb511419437e0ff918e93ef27944fb838113e215dc26093cb142e437c5025415a0c625424fbc9e513fe287c6cd890b100a50544b891e313ed50562f29414a863063430d49f793ee249aa14c0f3125d2d465a888c6a847174c6ad5415831a3a762c0861a848b1dec1228d64917b1dd47ed88bc898317a42e8875b0f56438c0eb40df87f200441fe801f0b9e3bcc28487b5098212fc36680de92c726ec4db903f12c50c6e18d8e9ca3df10948f75409877e1b0281cc36720714ffe38d8fcc9a2f04742ef849108fa172494c80c501c21fc468b8854a7db072c7ff53db8ec23fda6ecd2530e1e376447253d98afa14ea7fbc5eb03a23fda8a9c57502c6454a9e6c57522a54f2e2e68d5aa7731c0c973c57d25cd4ede3ff91119f7e44428ccc1c3233248121e9c57307a54e865508b9101e6339a8c4c1df02621b9e0e091888dcb1b9430486e6a71b175480c43218ba217f2116c32104594dd616783e6a6ab0a2419e531f8d2e4c8a6d4c1211b5145d61bc9024a13f452c3879174a04b05ec84f4e3185ee38c21a7ce8f069e3a7a7bcc1f50b624092103c2071ef139fe73f8c13040640cc101931f26aa4d8e1b68bfea6ab0d949a5c7b107dd4c7e6ce8bfd17fe40f487187ab18293bd61e38ef49cff304c5a48d9d17fe418c56d47fd8eb61ff212dc25b1cfd4c561b88846a62730ec1bd91c302ee3fe2988ced116a32d444595287a50e))) (q (q (ReplayFast.packedGroup 6 0x49443b1875b0ece1d1c2cf81c3221e35540b187971db525866408dcd1715222e3cb8cad02d21cbc6188e0083e3050c1f541ed8eb6313202cc75b00b207c4626405983da2bcc55885b311161e64894820303e22b9c2e581c5074a0db458980591d16216462081b112c107b62d98ab107e200440c6888b0f3244a410181ff0b3e07c43b387630eb61d1c4d08adf183e299460d85cb03da22a47ed87750e1e30743cb817902e64712445c1f115621d9c1e5888b1d6136161d28eb09643080c9a2485190a222a2558c76703e22ac456f8fd9154d2ac68318b5891170e9461048518afa25820f8cab103e221443ad87630e8e167c1b893530e220f5442c8fdb2146170c2e58e8b034606c47d1888a95eb42440db4ab183e2398c71d48e98af23e8a445cab10406423459047978afa3e8a2b5cf5f203107c61d187670ec60c2480181f107561d9c2d98b65074615660c6820303ed07c61d185b3111607c40c681fc83e30d9c2ac856b11162bd43b3876306121d6c2cf81f1048e3a8447441f186ce15642b5888b15ea07c43ad87630b3e17a46c28797266e3e8c0d1817302f239bc10f91c29b0b1d6c3b1859f20163e8a57ac3a30b6644a2474ce8906ae39ba445c3ab0ece21443a390b116c515ae1d588510ece15ac5548b610e8e15c4445456b874616cc89488510ece1d1c101856b11d2363457b456b8ece1d1c777455986ce1d9c3b18309074616cc2ac8e5903ee15ac1ab81b11d1115ae2ac85b3074639640fb81fd0ece21442be85570e8e3ab42fc856b15ee23a457a456b8ad63614777d0b118f13ab63d38e7385b239da72cc76710a20eac2be856b0e8e2aa44458b6092c3172c3a3859f1f7e3f6c0ee86a90ee9214673987670eb621441d583a516cd21464288e731cb225843ad87670e8e3ab46e68c809d5b23c43ad87670e8e3ab476dcdcd18f93ab6756858106e21d8c3ad859f1f46068c7454ead8b3e38ec3cc93449cb31d6c1b88e5912c22e2c2c087630ece167c5b3830905ee49747158ea1170939663ad876716ce1d8c1848e589d43068c7d14e8b9d2a1e6474f41f98c9a07e2739c3cb0ece1d8c18490030ece1d6c6424e638f32390a428c7670eb61d8c57d8309074a0bdc745885107962ada6e8c84b10ad21463ad876715f60bdc1d2874703960e2c92f88509ac739cc740825904ca098c7318ead1ba201046b14e9d812a0a62736c4ff090e45f488f4e6b841a46ca72cc2f71d1139561e291c483e707cc0a082129ca70d2c3bf8d369ca31ed43d983e31edd38be09480d09c1f3d8c1774e0d8d22128435d4df184ca2eba6e2c265283a2eba6dac1211ea9368e149825b1729360630482a09adb21a446788c5264a19fa374c6e90cfd35ae03f8d678fa643b26b1c28b26f9010e0218fc89abf18cc12f865b0cfd354e322847091af195c46b4d47878a0e826a2c12905dd2fc63878bf09a870154091807e9a773d443289018944715c45114d2389f632f2580c58301363f72511c3752109285e64884f715110e5661c8c3509ee29b21c9c395072504ae014812b00fd283622284169413074490840f58ece03d20a8c12f02a1281e1e48eee940313e48a649ff8aea479a4f4c5c313d1105e01d84168cab00a432a49fd810e1f224fdc03b231527de105915a931315e44c448858c6e22124cec63f133909c615b8f70845b09c411646d18d421b424fac13b1e61056e37b815a80a31dbc02849f39ac600424f8c04126a91abe15d8d22817302e435749ef9ace0042305c54f0c151d162bb874493db174c6da459d8b3a505a255c5bb095527a62b8929c93b315f48fb49a58aee26924e3c187279126de0ea8f2c935b15c458049a78b9a501a4cec03b0815264e14981ad0529264692291a2931f13e47e04963818a171c7df8fdb253207642ca81631c1903f60c6898d01f925662ba85bf243e17c24a3c03d23c12516145833c882f18fc967821484e7012421084bb25d2481a135c6391d91099e2e9841684b709ac12d8e0f04c2099c72c426b928a39ac13582731cd925167298e5104f2395212dc25904be096a4a0c639268124ae2c18091036d249e764860517c524467c78d388e4f184488d45658de215921f8c3cb0de2046489885650f2e271a1f4c6f1031a0f2c08c856503fa158c8a4434d82fe00940c788f881871714061816703b5037e118837b052100661bd8f8c802300444a8801920c6279200cc01112a2037c4ff8019069a0fa4493820b03860fc42ba87271d22288a393c1c304160fc49f181e512c6231c4548fbf07f227548588749217e250450443f1a7c6177c5078a13135a172c3a48d8d0e2228047da8d47284623d4393885487d30d3400c801112a2070c06f89ff030e0fa4488926728524f0a1f4c3f101be0de41a6801904160ee43d983e8869b0fc41de89271a2e249c10589511256231c455889711523efc4538f3d0b7e15d400881c301be0fe4312802327c60c2c896834d1ad615f484b853e869b38bc1a68740928315f46e2492792a224ac00889ff118e229c79e81c31a76249a49dc7030e1e4b9c54b492b80322832488ca0f207e284a487c2311e55006631280df0c26006439683f90e561dec19f83f1002225440e18da3142e40fc50f401981be285c4ff80111222243c387801903ca007c6af811b041e37c4079892692230fe46b2801112a2) (ReplayFast.packedGroup 6 0x2266440821128b21b642838899198215dc3f78b1c9133220410894590af214340f186d913e635e41888edb1d42171c23e8eef0aee0da444c4eef8422516428688811d42171c388874906d24362750ccbd0aee0da486d8b1691332c3438887490bc2436c7da854311fa226475681c316e934ee2e6857923e6190c6a94ce5a60e34ec9c391d891030844a2c85791af2143470f86d909ce141c7508c8519f6332c66d8ce5084a11f477786db0772220426880eb05c60a9473f49a59b8e0df4737818b02f20d32440c2111af251646658ea1190a220444b89a517d60df46b74eef88fa10942bb85e11e6641d4440858d112e21dc4d281811b8e2faa750c2111af20e0459582111af2387c7508c849db718549f48d529d5b03f41ef85549d4343bc67d4e8b8af247946a48d52933b1604101818d036d1bb6376899c9d1308841118f7e8dff17ac1858307216a1bfc8a04bf18e222fc26a3c7611a8d39be105837d236538ae02b865b25892ebe7b68bae9c170a04334944a9bf303e43f1882e9bcf181c3714de587f60ff426e80109bc70a2c6904dd186023dd26d7d3b316c60ecc5c647878c521d762ea875d0e3a1e1a4a4c5df129136ae6d5826504c636ba6d5cdab04f637926d6cdad1bc609a46f341a98a46412a0cbc1a926f2065a64ac015001205fa5eed0ef16c92f468e18192978304640084bab87660edc5a64b9f8b7e2e7a5d4d1a10fe12e7e92781de8f8b072c3e291a28f530ecc84f4763877a1a1c40c873723b91bde377873723190c8e0dc818b22b90c5e0bd81b4862b1d8c37b87a886271cbc191430d86260c348248f9f173d0c3618683139c6638ac1898317062a390470586511bf12e861cb92b107392e7e7198e0b063e37e25cec7611607175c5814b9b8aea47525ccca5309f22f425cbc4750a290c3618683231e8e0034620430d80960c3459dc6110485214e0e2885296631b042d08b209303082c04681b492fb063c64a48f78ec219ea41fc6cd0bae3c5a3f7c36921b5016e02d8b3e8b6f0e947f88dd11dc5016e5da876f03ca3fec56485b720c62f044be89810762016c5ee817b13221c0c8d187ff109a06fc17a81ef86f20d1a02dc5cb0762072c3a781870bc614742b8870f1baa440c45e885302ce059447a88fd05fa3cf442591c71126223c0f7838d0d3e029c02d86590a5e18c489146038d761f2c3f745b78b6e3a2c74445b7907e2cc45d38abb172e072c831818707622e6447b8ba10b02083c387909f17522bcc3d785cf0c062e742db8e6f25323ecc90245b7a536141c5cd85b7173d23de5d38b31172e072c47b903f175123de2e68b3120c62bcc5cc483f9d4220fc5998abd20c62eac10785cb06d21c4447b8e1f255a2ec247bd39b11ee2ee241fcfe1154a3f841b4871105ee20fc59d85cd038a172c877885316860e945798b349d133a245d14e8b9d162b84750cbb725722d02745cb31174e3fec5cb4e8997ce4e4c59e4e6f949a29545258fe11479398e1ff8f689cb322ac44b88a91e2a15cc8e089428e9b1d348de8776885310a45ea450d84221432709c767074138062df90f91da11dce2b185570ee537862ae92f4941317549f9472386f63fe21f8c3bb17fe0f142b3916f0aae07441f880110ece213c6f08575262e22ac459889710c2516c3a193fb07b619cc39193130e060f142b3916f206a1cd42ab8bf114123c6476582cb0a7e41844c94de187764d8a6e6c7bb1ded36e62e591469aa73594783940e995b3f6c44a877508f61c0c2638f4f069528261e48a0898830cdc9c34b718c6e00d42034b6b9c4636e40948de095df135c28a4adf8c6609d47644671805219c2558c5d1205d2586008902d0de523fe091803724ae0bba0ecc5bf274a0762445d0711bad218e39490208ecb1d8c3b2900725c521460e285cb1c26440a401cd530d15095612a8e2a8ff73ac498e8e8e8b3f1fc42a4903683ef200c90641eda6ae440a02cc1ed10c607dc02c874710a242c4428859f15e607143b1875b0ff61e5c47f48518b3e2bcc62381c50eb6214444548ffa15633a2445d3e121fd1fee2e58163214d1fe67f08b888f330c24747405990c607b40fb805911fe30bc3cc85cb0ec61d6c3b385b30b3e1fec2ac8711214a363447e87f92026058c3cb872f16d651fc75747fb838a172c3a3859f0ff630c444590ff1859222e8d890b119510c6e445831a91ff1d6c43181ed03ee07142e580590ec6167c61789610ff71e5c0b181dd0ff623fc85249619862480a0fbc0590ece31640f68767260a25840fb8c7e90a32144463486383da1d9c558886315be2bdc570c5750e224c0c8ea486395c22ac457388631ff607b2570c8631fc207b2431c5b310c627e455881ed154e4a445594ab190c625862cf8af290c707b402c87670b662bbc57089610f322ac47f08aab10c644a24b0c05915c207b438887670eb61d8c2cf8961061a1e5c9014ab1a5222c124b0c05915c21d9c8048aee9117068c18c45399eba16aa0fbc71128a907b63ad8b2b0b6614e44fc8539079607b402c875b0ece316c29c82f70ec60c240c685b30b3e07dc445836903463a2229cc75b156201640f68b710a721d9c62d87471b9914e63ad87670e8e14e43d789608a731d6c3b387470b3e14e44b04b718eb6167c5b88b8b15e71ebc29c4ab18eb62ac45c746438c8a190c80c4ab183da)) (q (ReplayFast.packedGroup 6 0x4b4a605cb210b4215621a4c1bf0692404a5c1d24b1f7e51e2578c49120e11dc604683b599560ed43b88b83206231ec57892cd19e12bc60468cab076a1dc45c1903118f6080c82e4771811a418c65543b5811a32ac67487710b7e231c24888a7115222cc43f887b0fd233bc5c183b519e22bc463d8c03203a2a5c075811909f203140988cdf0a2e3c2c0398d7b28220ffc66184231a950ed60468ce90ee233bc5c188c711523efc24885bf123a2a5c062924b181631ec5be87bb076933be655902919d1232e118837b041a39ac04a8d2f01fe05c44654c43878e1eac77b93f72075303604a820d0b020634084899d235607d40a5837b039a4c6a465d32b24e901c608180709103474c14c45d98b624d9a27fc70325f10ed62ec8880872332ac046c08d1645054e13d90c8811b0ed41dd8b8309fe232c0468cef19a5023646584ff076a310c10581c319a617241c885f311523efc0ef8ba906fa0ee41058dc7047e17b405e8c0d256e041c1529137011a4a040a9814b277e0b7a1c8c4eb1a760e4466f4dc787762e0c669823f17be2a5c8e788a720fa33c269dc4f5198530369338c0c9887232c1da83bb09fe334c2e48c43152e03148e788a91f7e51c45c14cef952e473c88888a8998b394c15f4c4389fe0ed4465820b188617b43d992a898870ef43b38bdf17520df460582a524ca0e5c0e9830b0c224e5496492f101b2090a465c8cb1b3a33a25efc37917530ee495d4a059a763bc2465ca0519de0ed41dd88ca970b08c49d59309057d2d861b790f29663063c0de4a05940a33a43d79065076928161078ce8940705dc4c0450d8416419a1dac3b50a1a156c6788d9d19d2439c63d450d98f60ed427f8cd316622814501820919e216040e2818d0b9243bc8268c43120a0de42868fbf26162a5c0b190ae966333a463d8cef076a063427f8cd30aea28046e3449d877e2cc21dac4ff19a62e141da8a9718f62e0c5b08d9d09392d8663d80c519de2ea46ed43b5970a0ed46ce8c7b170612768788ce8876b082c5c28b6109fe31ec5c18cef093a33a46628cc318f633bc3c7939919a633bc1da85c922023f44482890727c221347ed8897071a1ddc14d86b318160afc11890cb17bd2e1671f8cef170a31ec1078b8319e21ebc1e083ed06f24db2662c10721852e1627f8b8519de2a5c6698c7b018a376c7df88a9239e33a25c2c4ff19a617241058f3107223cdc6628ceb18fa13d45c24f3784163cdc63d4391812e0e4279bcce919e20f0487f8d6927c13cc666f8cd30b923cc479b8ceb18fa2e162f988a71e7a2e1279bcc7b19d23fec5c14f3189d633a2740c00921c102de06285c908fa02dc96c48cb91962e0a71fcd7519e138269138dda96c3070c0e28b609a9f08c469794408c03091c7cc44ff89fe382471f84ff0c021dbc3d88d4f1cfd18065918e3f1e6213fc2e786011d0116be2d785b124c93cc61078e3e9d0333bc465d11319e113fe27f8c7a9007200c23b44ff9d0238fc2e790470b02083c54b85ff1646280c5028cf109fe337c4658b83031a43bc6218d3d28120de49c04f2b868e43141614e819c7e173c5794e3f89221dc46744dc7a54a2a5a69ec3bf250532b674283e11d0122e61df83e48ee31cec59147598322470c0fd473b9b8e1cec5a88caa8a9f16343ac9123031210ac44944d186d20bdc7f88ed9070e0d6c2c887590a9e22e42684603871a0e2c34b86030ee11cee6e38cd31e623cac0c68201078607ec4fc85b10b42156c0e285bf0bba33bc3a788c72522423445488f31f7e3f6c1bc8ddb20261ddc7198d3d017a058c359873b036a32b426384651c7d3cae6e388c7114e3cf47954f319b8e439c6784b85a3462e12795d1a317053a6e1f18e3a9c3f175c36693ae9b8f2c8c6e38c7a890b06347d784849b8f334c70f8f2b0bda3a6c5c1903318060f148b68a97023232ac7988dc718263cdc1f892609b8f00441e2818d03a230ec152909b1b8e4712798c119002204541e281d118761d845be884f0cf60e74165815906f608dc7984e9b9706302c5be8e9a9e6f304c5e78c0c9e63023c1484f2d86e20f6a795ce1f205232aa78bc2131c85387e70f8cd29ddf1b6c16f4ead89ca0042750cfbf1fb6077c3bb80bd2711387e1dd8e1f1d422e0a362c6f7288651a436586c524793a860c383b91d5a0de495d8a97278603ac0798cf11d42337a756ccf11aea3a6a750c4870de2465c8c64e9b99de2b846214e1f877645e45c14e0987762e0a6f0c6290d9650326e3c0dd241535e63668b9d256e0a9469dcf37057d0e2606d838917a64b22672c2a51e3132fe5be8c0c934b238c8ea48818ece220244cc74f197d163e2c79160910307442f583c9230a378477b48378e9e16da286c379106d0dce16382bd1a924e8a122c50d0422516480a8245042215e40f186d91c3e27cca2c8d790a1a405476d8ead06e622041b28c4f174a31345ac8c350cfa1d242bb83b721e5220610894590af21734286901519ca35e469d83731c122e921b9c2111c3e14346bc9459062234ec44c8ccd110226945f683730cfa3a6a4d2c3110489220644082111c3e173444c850d28b235e41888e8b0af20d9466e85c7199a15dc188837d19ca42ec60a92f1190d091610894591af214342e68d3b1db627cc2bc8dc706fa02540c58e9d1d4249d44d28f5101a60912750d3072321) (q (ReplayFast.packedGroup 6 0x1ed400b80b900ca17340c6935903920e9442181e884ab0e9442141e9922615920e4c9170ac902e61b683cf039240c405c91e3171d02e603284c50b9a02e452390bd02f607a41d58edf030e1c0c4008897108a4fec39f83610aee0994548913514a9030680184c528b201942e5853700a21b6427385cd0af22dec5bf8b750bbe10942bb80c123fe42f40bd8e5f0d1a1c0c4c481b7219e22f40c088ed0b1a21b2060c05116ea15dc4b5896f0b960f3c8338b5911ca23ac47687111f7e20e47ed887525961dd435b86b50b2a16343a5886d0302060c0c48ed302c60cb40f08033094203042ed84508393131412a945900ca40c429b83cf03c61ed49e585cd0af207243cb90bd02f61ca4390898905611e5e262945900a22dd48018b7f00ca14dc5bd83cf20ca419c5ac809511c62394388887f1b7211f40b180eb134e052a12ac4c500ca40c412a453780a2411c522425580a22912032c06527960f3c26281e30f6a04742e6801704a901968318065171d0dae6d88ddd024636a218ac5cd0af20b1c15f80b12891064e6e788da811303147cd4065823a13140f183cf00a202249e587b5062a23bc00bc17b0ef6078c36c85cd0af21794291818d133a4d64812846106f6027400b806500c21e740c94315898a022418a80510b962d645b283a521710c561e784c503c61ed42e68255831a4d641e585650446087411093e904aa49a497e4089898a078c1e793cb20620c5404487b4862b0f3c26281e30f6a0474028831520620db43cb904b02e617348179477078e4f2c36c84e70af225b45bf8b7b16b2258c062871110b223942948e8306d61cfc90a85371c26397c339939e8f2f078c3da903127961b642e685790a2a3b6c83286f1231a159c2b1873526b23c247d18173004a021c08b87c8862b13141e781e30f6a0f1c8188579098a33447b783cf03c61ed402886d909ce17345ba8b7f16b2419c212871111c623946dc887f1fb6058ca29940f0f2e133c36d8314a0cf2d645ba857728b541961bf868d278141869e98f80a0bb1bec3cb40b381665122796d2b7054a0c0408282e29b9f21642ca9276898b080c2628dce9cc30ebc1b893151dc651840b1885b0a92503c44b9078898b13141019063179e2e42262c203098a373e8318b8e898b080c10693cb20c62914262808911df39845b240898b9a42f4381817b20c625b42e588370aee02245ba483786da4fec96588ef0d6621841b58b3f28862d22262d06304062d64262883716c913168318203098a15dc5ba8b59041a291482e904b0e220db40b181a1034636e442c8f2d025e373a82ed063040613142bb8b7506da412c0d18e98898b418c1018b590e220834522836d0b9617349fd90bb259623945b286b31f7e3f6c6dc90a302c61654a0787972532077c39a86fb1f962dec05e90350bf61312044c815011102e65238d5714dd02261e385cd28ee05ec3bd90bd0e421ca461d87670af20ac4697846101124d447c080b885631bdc1e38fc10c52159c15881bb06660e5a825c5cd28ee4f2c2f2940f0f2e4fa439a86fb27a6412a730ce6128f1412e7c09034a093058c9dd503b87961d9205cc5cd0a4617942da80b9073940de48e87b4a06b1d9c83b42678c861a120bec17d04cd40b62e685230bca3bcc20694770a124474059855e8583194c1604ff983fe06347f988f90afa05ec85e8af5066644ca23ec47d1ff12bd60c681ff1fe62bd27cdc5951f3505d608781752385409e1fd83fd1d5940560c681ff1da51d963b292dea01729b45509009a1de29ea803d0ef1909214e2e58852a0070834a004eed8e063bb26e3c2a51b8d3fe6274916a9fef424493a4fdd879a48d47584fd182f2099a709cf81004a0aac7094fc9872e4acc1ce4fc3a226312a7e0cd2f23193ece7df8fdb1f864a6270bce1719013e660e883c51f313ec60b18f9f874a16dca378ee29e1f473c78792871f3a22a40b1859507fe3f6ca1787749f3b031483991ce9f33213c8e24b819e3e2e027c7c17302f2470a7c6c4130a7d3dfe2d081c128e93dd60ff92d09ee3148c6a48f5a9ed332048018c4889bf137c0084f63882214fa0bac17504cd24d60dc91ab0d9a05c40438935058d3d7600892e09e170dec04a91aa94af16842d98a569d433c2c1a24105820a4b84995823b24c521061d281c5109a504c750436b86d621027a3ca6b21de29e279cc0db1ed13cde9008c7e9e63093447341bd82ee3cc2041c18f010606f26a7c0950ab2353a798c23b069539b62e78e6c902f205ca054d4184623504785d0cd06853bf611892629cd707441e28efc9c7f046480e4e17a1de31225bbc9491209156610f821d052114ce939853287b7178487a81871e710d9e1b38b7686933efc4268348826b080c2c083cb0ab216842ff84e7250603ac1f480110aca2c540bb8365133a0f6c039813510b92f4e3658bd29c2b14b42544d918406441200cc5570ace006238fc71f1b211ac69fb86b09b8f51b416f4d7b8aae1c8a6a5ceb107a23a7a391c1770e451e9e32584728acb0f2c2b2819100222f422b2c3cb0aca04642b381fa8b373e74361908087931e9c3d285670b350e861e481d1074102de27680b684d3385471282691b6534ee15f93e5058534be3788011200d33c676f8e1686933f6c1a44cef82c642b2674c5a103e9337e02d8be69987016c5a04c7b82d2) (ReplayFast.packedGroup 6 0x1b8a0b3caa102ce0d9c6434451a5062f0458a436786b6071404485810ba22e4410185ff09ce0db45898e9910b2216c1bd8fbf112e2fb494c90cb19ba1424666435b8112064c1ad41678112064c3b081670f560f1c3d286f100220d6c84d8c4282cf40c45c84089a0c60d9c0448b8e826b0db481e83ad0b8a15c446d8bcd108e215c42c885b0b2a1d4c3a8816702ca42247f58fbf112e1e540ef87410e86195c05f87132246182c0c48fde81130db400b813506ce40c41e7878f08a217143548089090914ce06283ad0b8a15c4a0c8f2907b21c1c42b88591fd63efc43d8fe90f2a16542c8878d1c2a435a242c13506ce0f3c3c787a1153d022681e8c6f11b602245e64451a59a31f21b3cbcf026907d62b8870f0a6504d683181f5079e04d45c7891d0f4104d60fa8135153d07d683181f5026a16dc38785c50ae20d9c823891d06da11449fd89e911ca3efc7ed87750b2a17145bd84a103bd0d9e0c98a450e1e15c41e58d9107d24a0c08a94650b02080c89485a10bfe16c400881912506063448b8a6506ce0db4228848502ee24ac4f486b3133a14541ff91f9098d16de0fa8135079e16dc3a287a122862da23d0cf750f6a16842cc47458b6e081c5c845b7949240c41b68dd914fd04d683185b70e8a2e3c0c9813505d20f2c1f48203250600440c8811517d6313450a8484826b064c6268a1502691df68658cca8e8b16dc0fa877d0e8a450c5b2477d83ea16dc3a2870f0b8a15c40c9883716b11d1638780170406515c101818d1b2216043a282e906da37644e58bb50e4615923a2c70f0ae21b8e1b694388d53173c3da8b208b6f0f3c3da8b910b1b080c721439599d22c820fac0170ee1064e1b88017255e1dc200bc39503ea064c00b895f259a30821cad06303ea005c4af835b8642438c5ac43218f56313a0fac1f51cc20c842e690d506b607d40c9900886cf246c48b875886b707d40c9801728360c8408e85790b9a148c2f28b651642080c36c8f6f205e139c636835b18e90c8619081f52836064c2e68b65031a080c1b3935920910c860fa941b0f1e17841b88193002e15e42e685a9072a2d9437189cb031a080c2bb8cd118ea10943ac83a31fca3b8c423858d10b6058c43b8897064107d66ab81f4844b4ae464341f58326005c2bc85cd044a16dc86a81f514821916589885710b6422444b84d083eb173486a947712be2c8410187ab125e24b40c683cf247e05cc7c781f5039e3e4401289fd06fe2b1a2dbc225002e17342db84ed0b3229122dbc5b7044a064c00b85790b9a2c840c682030f561b649ac8529143e286c66e8c87199a154c0f493bb1fe617240e28577224a058c012801712be0f3c1bf9193049a02f432281e10e06475c3fa45b7844a005c2e690470a532a8452287ab164113461b883a51f3e3b640b18321a2ee5112112c0170b9a08941908ab109a2502a276c7ab17210c8600b82250642064c2bc85cd0b6e2dfc5bd8b650b920314276924b0a521fd43fb8703107621f486883ff0a76058c46945b7823a15e42e685230bca2c8410187ab0db2337467384e706b70314294877d0166377a190cef309a23dba112c3710326005c4af85790b9a0c842db86a916f62dd45b28b910b9203143d5875b20ae1ff492589d90fe21fd47328703211220ec44b83a506b60ca48dd8247044a264c59f46a9802e064c2e68b21031a080c3d59359190e3ec49dd45b79b3e3344268c7ab04062e42190c017023a13442db851517221eac19045b78406145436c44d1802e00442e685b7164213443d58ce68b6f15e42e68b9112da1eac3ad8f3b1efa1c7469787a10e6e3b843c444d186e2064c00b85790b9a2c8410187ab0db2321c37184e7074a2c4c2db842510ae216c2c89089109621fc44b8745099e432c32b84d0872b15e41fc801113de4e343bf8d9e8327418c00b83950b9a43544a3903112be2d645228b7b0d52064c89f46a9802e40c44b88928872b0e5400b895f079e1aa48f18d5714d91aa6818801712be15e42e689890d52244a1cac11d128e40c400b895f0ede15e42e6836d1362244c1d686a903863984767839920fa46044d789b3186a30e41ca889710f21d442bb80c5288e1d0a354c3ad16b2258c35483669363005c4af89891aae26d44d88ef49313005c818896d12e23bd24a3c0170ec2251c40a8fcf0a123bcc0b9846f0efe40b478885b11a5524a64948b90928f005c3b78e7f128e0eb41b680172062257c5ce870312c641f47f1496396b22dd477185771e49251e1b680170af240c44af89130f56367c0088fb9125325b477a4913989e355c5c8408b8116239a477cc4f207a3082371cccd207a318a322c5790b9a40646a98f510c8a0a5207ec1ff01f9197e32f86e2818316c4060476b83fe3c2a244c76b091123b63168b3887431d9c1d0488586f2280a421c02d15bd1f262508b708f2f04dc4a346b7866e4e5a33dc02f1109176e3198e108b5315f47e845598092445a14bc559052d1676100923082233c2c0884555a136363a29bc37b1a19131684d867a88a3170c807432d835649c20f4c1ff0aa907266f29350818316a42ce40b99f261e12032c65722e5005e26283cf002e0194042836d171e005c0608065802e01942628e5a802f13140f183cf206e019426285cd031a4d640f183cf0f6a005c4948564802f13149e583cf03c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e0406041c78ece38fc0088c03118e22ac44b8575031a005c1e792610aae071c61d8ce51f32304c39183f1172a0dd486790cb24a624ec52d8413152d071e1e7801724c21cd42ab901d1806074446388ab112e15d481a8ecb038e0db43a087031bfa14fc72b930d03d2304c5708a5883d30f3c0e883c50ece213c71f80110f761d9432582c0838f0f3c00b92610e6a074481a8ecb038e231c45588970aea4f849fd41c7879e005c93087351cae155c46388ab112e15d49fd87030a7e0ffc7ce8cdb15c230e2084d01d022a38fc00883c5118e22ac44b8575079e04245be8159133e0db49fd870302ea32fc9578bf718760dec47b819382ee4f1a0bace3f002240742be85d51f1e4082084c3c51806231c45588970aea04240e3817514c650fc0c992d727f5071e11192b7133d05d608481750327231c455889706da1dc49298cfa82eb07440c68e3f002230ec72a901d022a03ac2be81750e463374062898f05d22fb2084cc03118e22ac44b85750326071c0848a710e662a8a0e3ca2115c226e20c9c8c71156225c2ba93fb188a31444d68cf28213407471f8011118e22ac44b85750afa3e3c6b990230a7e33741ff8f9c81bb14cc084891d002e2a640c980dd0eb6071c00b88591f7e31fc0e2929910b6225c4af87710ae2005c9fd841b0e062c0c66a40dd81ba071e589855e81bb064c1e583e9123a215c42c885b10963efc7ed889703d20db406e837b002e0f3c1d287bb1d45037600b80dd038e33d206ec1c525320c4400b80dd06b633aa06ec3a5038a4a6406e435b97ce12fc66b41e990b621cc44b8017031a31cc640836d24a631e40bd81e9176622c42f3807318c215dc27884250e82114c38183ff25cd07a642e87e710b6225c42c8fbf002e0ba48658c61102a31ac26a86e72531064e48e801703d229e4535819324ba0d6c54b41e9802e0db41e584d117e62fec92e8255074a3a5471d8c09182606c40f444d1802e13445898c7e89a3005c1e5885710b642242a9855f038a158444b85d50afa005c2688c468ac31dc48558c468abf005c63f455380b2005c1e793f5002e1cd41848f6910b6225c42c836d0b96494c2a9874f1081154e2e58fdb1f7e005c60f8c7921461c4485f8fb302c6395c63541098a66005c6418a13142230440c68553153a07fc7f98f7502120734848814b017a036c66e85c91705154e00b81c518220f3c589885910b63efc44b929919ba154c2af942d0d9a15c49fd87030f721e122afc0170aa6071458988591f7e4a647ed885710960e941b680dd19f1154e0e28b1310b23efc94c8cdd1fb6005c0b390ab19f233b42eb857d0c8914ce00b853319ca303a299c01719ed14a64c6942a8327064c5354509a1ee05cc7c84507a40e0b1a27fc5d3217913b6118899289ab29e46398e7d18d512fe2be817b102a408c6648703237512162bb8c608837005c60740dd838a172c3a78dd901b90d6e2be81e98baa19120c9ca7904aa2a6a0b3c5cb214903768098ddb22061ddc018870d0c0502261bd8d40802f418c0b381e90112174400b858101ba1dc45b281c50eaa366c4828193208e08345bd85ff12924a8a0c9c16703d203745b281c50eaa0ea46cd8905109a0e3414d8fbf002e1dc42e28089148a0d6c94c924b16f602f436682c281bb16040b381e9011217440c980170ee22d642b880dd21aa411c1068b7516f617fc20084e70a0e2dfc212836d090a45fc1bd841b1d2d12165ba8b3f0d1a3f9c86540dd8112064c0b381e916b2005c3b8876f148a0db42428b7501ba2dec73f896d12de25ac4b8876f0a660ba459f837b0136510c11880df0d860a641278683284a0c0c1a240dd82ce07a42428b7506da064c5ac8c3b0112005c3b885c512da25c43b085d10ede142473f857116061b34381874111ca3c5429783ff097e130c24580dd0abd1216044876f1cfe005c3b8816703d229141b684d516f6100427b80c503262d642e28571075a12144468b3f1f1214bc1bd940489ab005c3b8857102ce07a40c98b5901121dbc73f843b0ec22c0c36687030e4a1d0473688eb16fe21d46e59443167d0d9e0b1899c83d30d9c823808913e6149c2e891c92062005c3b882030b0217fc0f484d518c6330465e81c50eaa2ddc6cd41e986ca0dd48d581e9012a261226ac367208e02244f985270ba2472481880170ee215c410185810bfe139c26a8c0d1eea0e8c0e081cd09da1d546cd90f3120a518c33e894917ad13b64e58c7518da2ed45848af486cf40c400b80890ee217142b8851d040617842e8836d06ce29ec0e287551b360ea48798905120e213444a889707160e3434f80ab0e820bf438984ed151e40bc7b78a9512922a4a276c921124a19d445b882305410d9e044836d2062005c3b88203031a1e3c3b78367207a13b463189c9139a3dbc7758c6d176a0ba429944ed8f1e40c41b3801701121dc42b885d1040616042ff818d0ede40f44e589cf075a39fc2428bb506f6044407f823112691216174867d1e510d9e0c9836d11dd0d6e044876f1cfd0c8676191cb1bd5059e04485d102ce16642769047011208342b08cdd002e1dc40c9820d0ac227cc2e885810bfe141c273859921aa0c8450d8ccd19ce1dac2a9842517da267433e887082cf02242e8852902ce0d6c00b877101121eac871836d06ce0ba459f837b1d3d0d9e2b8808909fe) (ReplayFast.packedGroup 6 0x8040c685d526b215f41dd85eb07aa186c1df875884bf1d743cc41f5802a04d400b8bff16da005c6168cb516fa0c9209ac1351b3a005c5b741358ede39fc5be8d9d026a06f600b8cb882eb074c7cb4015802e00545ff817518222d1c1dd8bfb038a06f20bac0151692005c5ff903104bd005600a8175065207d45ab8b8d21de2d8a0fad4090b4207341ea859d011a104470b81f50f52307a0fac5cb02d207d2208cc8324ba312a1eac9c3142243bc4d54329802e30b465a8325a1de315a0bac015054a05d41dc839705ea0eec5ab8b8b171a1c443f783692216152447a90891fd60d7c8b882f9848e3bba0bac017196630b44ed8b6d13ba32d46018e3f203a1c4400c87ef150e328c075910b1952151c2bb88f51f1e323c43f88152822326200ac01502ea097e12f82f917ba2d345ad8bab209a427c7f58f0d01190be62c085e5031a502469e83bf0b4216b40e68119022a0c1c31184510b3a0d941be808d0e5e1ce417c83250e1e308c5d383b31ac50be6957808c84bf0f545b48b9312e625dc5ae81c50e9e0bdc0b385cb06d21c4447a88fb217607b4844884b05f220ec2a285490a860e3c194835f0ef218cc12f865b0a710f562c085e5031a502469e83bf0b4216b40e68119022a0c1c31184510b3a0df4046872f0e720f546288c4506490f5638b83259d5e3a341ab8e7482eb00540ba8017237230c43da920282eb005c0ba40158bca0a942c083250772083c1f592f3072e0f942ff90b506fa0f44765830b002a006c006818b226e06dc0a280e11ca202721e8c2a50c32187c37e8dc700da1bcc26b82dc86eb3b2c4744325802e40c45b74239803202320bacb5f16e643bc5a74135802e30bc06ec01721de316200cc369255d005e09a8b51026a231c4538f3d1dbe03745b2836d026a231c45588970aea1d0c00c8325002e03741ba81750ec20f4438f83a321360dec61d83cf0ce60f5410980951d3a0a5c11c83fb07fa00446978d7087ab0c94a3e817487a30dec1e787b91d3e0f447424019826a40a41b683cf002e104493083cf002e0374192817500320dd41d183d5026a231c45588971826494c5a240198ace0dec0bd90250032084a208c01701ba0c941ba83a302ea0f541d68b4a87ab0dec61d83cf054a0f544994175a0c605d20fec6f70ec20a9476e81fc87e31c0c38790bd0ee105d60ba80dd169105d61ba83a3064a04d446388ab112e15d406e8017256e50fc84d830307e23bfc0ba86f70aea4fec3818ef112e23b720bac3cf02e90fc61d192b70606426c1b6943f187615d41e787bb07e21d9c9308ef70aae158c3788d2f0e86004411e86730d1a155423a864b25e10fc61b6857527f60eb43818b93217a494c5c343d5a76208c41bd8213028e353c74e8d4d27bd0dd68368134864b03741928135118e22cc430836d07aa229c79e8cf0864b04d446388a71e7a3b7c09a88c71166218446d80dd16b204d406e836d0aea231c455889727f61c0c19288b310c20f541d188a91e2a3efc2df901f0ee215f47bf8eff16910c9609a88c71166218406e836d07aa0e8c455889711523efc2df8575002e0f3c1ba805924c2155c39a87410e062d547bf9035109e0c2c76580230a7e408c3dd8ef70eca1bc4208865316b2333c2888e05064a39a21bacb5d15c22e4a1adc71f0dee175c7708ef127ee1224a1242c199024ae462441fd8d623bc20f4c52d0ee104d600b80dd06da3ee45c440dd81ba3fbc09a41c78532068471c413581ba04d41b68017207a300c63f413586da071c0f48311002e0eb481e8fe514f227044e28749026a32044af8c7883d3005c1d6836d1e8e40f41ea8fe5108e307c42c885b0b2a1d240b18e17255e3efc44b8c79253215f42ea90210a7631ac381840d090a1d020e3c3ad06da3f943a38e6b083506f65f98c6917f505663818b028213074472a40dd81ba04240ac81c7123a2d4453d83e900220f2c0f488c71156225c2ba836d0e8619cc9fd870316a206344808bb513962ff4118837b278a0a4c0de81711e6107a64638b5111523c540f48771203e30820f4c8c71156225c2ba93fb0e0600440c6857d0baa40840bc8173118e22ac44b857527f61c0c5a888a91f7e16fc7bf89cb2389071e0848159038e0f2c1f4891d118e22ac44b88a91fb621ec7df88a710fe16fc2ba818d06da2d449fd87430e0618bc0f48a771232245453e870f12761c1454b83ff0afa05ec7bf902303fa29d407584eb1c524af435a88d683d30fa41e581e9118e22ac44b857506da1d0c3398b5111661fa44548fbf12020b049298c84858316fc0c68c7117f21cec5d884f3018a08c41bd9249231107a646388ab112e15d49fd870316a216fc0c6857d02f64b9c81183ff12023e746338bad1162179c039848d18bd071e1e583e9123a231c455889711523c5443d8fbf0aea2d449fd870303d2071c532945b14f907a60f48c230e1e30720f4d01f28b631f20e3c0110b7e06342be8f7f03fa071c57089a118363e3c29f902307fe434460c41c78afa00444e88c771f1e14fc81183ff21a231ba0acc10902b105d66b98a5682b32d446434109831a0f3c0e88e3f203a0f14008811502121d9c42781c716fa05640ba877103d230ec47b8d7b140d07a646388a91e2a407c5fa4175878a07443b3884f0dee38fc008901d0bd6148c2be85d51f1e05d450485b50e3a)) (q (ReplayFast.packedGroup 6 0x3e2c6f986831cba3ada341c12d03ae0342330c2150bb6095c12c8ebb1cee1904828465d8292390a322c663051a443231dceb7005204a402185ed0c6e128406887d70fbe1f843e58e0d1d7e144426584d71be6015405080f88c17001409545f784f604a499c8e79005211343188d051c56231473b87d3265217261658df28b6f4d7454940c9888a03222cec0d11e9a2ce2064c49b0c6203222bfc2591d76143e6838e768913192c8ca441d889e111c75d922d1d650a766f981391c85075e24f849b1d7a47ac7594043964a0a7420e8adb03ae15fc94d850f0b9a050c75b8de900862c5a0ebc41d053a075c6f484018286390a0ebc41d053a04740eb840109122c5a20ec29d083a083494d45038d9e3c4c3d344bf893e2c5a20ecdd7083a37a414e84bf09b3051c72144bf98023adc8e58eb3088e2c3220ec5b715b50a76592829d15b5010e2b0849b1d7a010c759429d853a28da200c2a5017a167415e803526763aca14ece85079a3adc2e481d707021004230846b1d663aec20e8de920e200f46f980e1013e0aac7218e79053a208c40687c11be239dc25f82bb1cce09bc10a44bf9d763a1415f81ad04fe3a7c13c8aca883b172474283cd1d6e10042308eb308d63aec3188503002210ec0eb83811b2a366405e8121276a390c6f985f700c20a9473c82c3057a028c14e864d008206b44118f811d3e230c7ad82791a0a1d8426c8ebe880317240eb84bf1bd200f407082ab1c8610740d08eb3134e2c5c5868401164512fe25f84cb1d0a0f3475b85c903ae02f40908df300c22bbc75f82a51cf20af40518d310082209c04e88a3051a3ba475d45c99d0a375c2e480e51bd204a451445c99bae16dc6f485c9146d180e6a18d1b24d517262e4843b1d0a075c6ca8d99079a048c75b8e431be6140c2fb80ad261a038475982a500120114023811b1c06399c15f81d116fa09b47ac86cf13f6192496d45c983ae0e0425f84cb0b9228cc51882a51cf2180c6f980ad261a038475980450802269c54b460380aa49ac052863a8b933a142e481d70702048c6f980ad261a2bbc0708eb31d7e011c733826d042a202441982a51a3a39e22e4cc011d6e472c1e68eb3146628c42008a968b6f375c74281d7025200a42cec381054a39e4051829d1ea6031a2c6c0bd1d7a0b1c25085328ac3127c2508eb70abf118475944899802122475b45539d7e152e1698df2823f028408f80c68a8b3d84419926b053a0a7c6f980050c121a6c1258e731d7d14ce7a88eb289ab37cc45d8e7680bf198402f824a8913127c24d848889a3340c6eb424384860afa242cf551ced075e0eb858d16490e560c6839480a73f7402984d0879b04b4093812f0909014e1e680531d6113465b983cd0cba3ac21d3cb1b08022c420ebc53303ae135426841d78a660e9c2a2875b1b3217440eb92f90f1219242a9854b1569154e3b2822304421fec49e454b87462c1c56c8af88a8f061c81c45458a662bdc5598fd9160914e610583ee8a6714e429983a71b3a2bdc2a1d201165114e61d38d9d156514ce6ba83a7874e2c941078e42874f0e9c55a44d195562ae455483a909a10e9e1d38b248a2b1c6c76043a7a3c613543c78d931b2e2c1c57c8a37162e2cac0e583a70e9e152c2e38b1d0de23afc37291a30f8a23543ff869b1042225424082a089ab2c1ca4384d1879a3ac225fcf350a2a3ada244cebd08323aca242cdf3111637a222ec2cf1d61114e7a98d308823359425986d887bb0dbc59a432b8b020caa1eacc550e1e316a1e8c77b0af2173422e432b831a43f217cc2011711089664884011935077e9c081fa81bb0e6417c8d76802b089406e801503be30445f983b706d20c9619283d483bf077c112832b011a037400a841111e24bb20efc2250656037400a81df011a0d949578c4b076e0c920efc2250656023406e8015175217140e188f1189629ac942845320fa30dc3f886cd03be02f4964432b844a037400a832b07a24ecc19243d1a5de4ecc1b483d48657089400a80dd06561d841dc8329854a3a2419486251f910c961ee832486570cac1dc82a525e60e5c209816307a1104e2be841288a73f0c624432b8656284c508832888373e040128f1f27150cae625836919f21c442e5857d03860ee415292f3072e0bd419581630827417481043d59c663a7c1f08e9487a3070c11c907d0fe242fa112c0dd002e32c206ec015044a367406e4239876e460206ec76f01ba39fa059c5230165037600b8c2f037a0f440de80dd047206f41db858120aa070c83e91810fe2161c85f81df02c60a9405e907b0efe0b0a11cc1bd07aa08e41e8c3d10ee10f561068375802e2a2211cc0dd0472070c00b9285193508e63b080170d9a27bc5ce870306ea278411c8c9086eb15dc83e89a4847340b40b98814844b00541ea8225002a0dd4889823918990f460e187f286eb0f446098375200e31321e8d11300290896627801507aa00540e1822521560232112c015182a08941bac5cd041e1b6429185810bca0ee46b782a506fa0e5c1e8837487ab06f400b9113196d0c9674d8eb083eb1ecc1f34135877e454200ac015026a07d41928b47171a25a45ab896721de00645b1808d06531d842be85d5054a0ee495b8eff0b4e3f2430886fd0e3a2e74810938d02f241847834325864a023410083bf07ca0d949578c46864b) (ReplayFast.packedGroup 6 0xa744218eba853b3a14733826d0ab20854759411f8092375c08f8eb7053a37a408e8e851cce09b420e84818c1620bc177441d808613d458b429d823e3adc6eb8139883a2c3208fc0491bae3a14733802d0056010c2f681391bd20a7475d811f0bb50a7602185ed0056012409c8de91bae3a14733826d005a190408f933d042a089c31e8eb306223b049038f0721ba00347384139823a375c244813b1be604e43d48eba827301542448eb31d0a399c136863f0a220ae426582151cf220240528d0a8093375c7428049027237a2024ce851bae00ac021829d087601247338e850bda120475d877910850a767428dd700860a7475b83cd083a28c214ec5ed0a3500ae0158de91d7a0a7425f8eb6853b0a74250865d1bad1286273829d023a00ac6f48ebd1d0a19ec299843b09423acc22f8ebb04f618ee0a0869d1be514ce0158de91d7a18ec299467b9bd200a475e8e851cce09b469c811f90221f7408f8df302830504721429d9d0a00ac6f48ebd053a3adc1e6849f14650a7614e8dd71d0a00ac6f48ebd008617b433d82c726763acc392851a8cf70a746eb802b1bd23af402185ed15aa158428d429d805637a47428139825228da015c02b080200ac01e8e85008617b407280e101620afc3d2846900933adc1e68a3680573a1475e8dd7009208ac0238e79027200ac75d827b11fe0a72015cebd1d0a375c024822b1cf2011c09c84d90c8e1f8c12b827726fa3a7c188832f06763a3c7018157005619ec6f9803710461fac0b547e39d7a3a146eb8049045639e4023813909b223fc6f9867b9d6e010c58b84eb021a2c7209cc0430bda038404f80ad1be6048c02a8037146620943f180f9099613ac28b8eb68093375c7428ebd1cce00b41368941102221a43e9804909b23a1409c843b02a3350c14e40499bae3af47428e6704da250440887d310d200b402185ed01ca0afc05880e100923acc33d8eb702a21f9c75f47f385b237ca3f3d2c10a3637cc21d8d4282a3375c1368941101620ac4048f6102a11f16319865b1abe22fc4608f611016092c0008ec88dab34c40018ec88a1f0ae473c898b1d66143c75f86d504ae368236ac5b70876262c3e28eb28a1f1b5421d87c504b2143a3e2d27f082e202c27c8fa68dab00f4230825704b202740318e7688c349fc4048f61106616947d08e771be60a1c8fc40e39cce3a1401e86b3017a17b4273814524f23aec1378461271e038c73c809f0f8a3afc8ce851b0daa370c21d87e688c317b40a292791d7609bc27386b3017a0ae473c87c51d7e4b0428d8df30876118405287e79d6649fc4fd8417101216e45ea883311520a8443d869f094d1f1693c8ebb0c6609bc3e2843b08c2341475988c1101649fa3e2d2791d7609bc28991eb09963acc774944f24fd1e666eb8eb3033200bc3188d4325863412352c6411d6e1b4c8ce86a523b61e623b6c26d0eda015414e47a99cce375c02a8e8504da3acc0cc876c8c7f399c74286410ab21b4c8ce8eb30d4e3afc31f8e791a2a1bd23bcc63304da00b440888130fa622846a18d051be64b0475f44819cce3a142ac8eb30c7e17b428d843b09ce09b401686b3017a4d044fd8417101220442dc8bd51ec220cc3e988a91a8621ec6f984a72582120475f8d3104521de473c47a7835a390a01cc4070072380a234c257007a36546cc81450f4e3aec13282791cee3a7c031819f013a11a439c47a7828a49e23d2cebd0bda1e5475b803d25aa39e434b87a508761e9c75d862d0f1a2e6413f8e768f4f3adc1468b988f4b17b43ca85b71d6d1e56742803d1d7a051499d8eb30c6e4b5473c87a5087611ac3ca8ebb1be600dc79f8823106639dc46188291c86341417681ad1d7e0b5c6a547a5828a146a3d0c03d028a33fa24cc499082d16de2db84f91a451e6660284eb180d1e5675e8ebb0c5a011c056813b01c60ad473c86970f1a39dc16c8ebf1a0a195c28b88bf0996484a3c6c65b0cfe22842d547898452522432f462b8c563ada3bcc2cb1ced05461148e770b92048c17741399d0a3af475b841d0cf6350c7598df3245a390c75d813902a11dde177882d1052230c41982a10c0e182433f460b80521f743e9860b018d1a76014811f2336350a24ac7d3018e001403f43859cf2086405187450b760e146f9813f25823afc34d86571a62208c4618f49116e341420482790e0e49b21c2c63101461d1424a85bb006a364c6cb8f8b0fb61f5c3e08f49106637c420482a11a6249ac73b8bd50d3a3afc45382d710aa0e1475847759d0a37a475b8753893604b401a875301a2181c31887d71d7620cc40393231cf11c9621d85610c6e1f2425088690ea61d1409088cf1d6e028c6f987251cf11dae75f854b1cf11d662ed826f1022204c3ee88a11f1634146f98ebf027e4b023a9c035025a126c90780d08e8b00d46ff84068e4b11ac1698ebb11da3afa38ec27b11861f44682807f1a863afc386c0570e0b39cc6f946fd8876375c09484a11d7a00d475b849b01a21f6c3eb8f491066101c30393230d8e39e2250c03509421f247a580d08dcf37a47428129006a399c13682150eda20440028bc88dcb0b4c75f46e3827e027235ace79014634c22bfce67042a176c2bf46838cba146a064c0a3006a04b434180c90fae3aec41986450d6334c475f46619bd200d474280430bda399c33088110fba))) (q (q (ReplayFast.packedGroup 6 0x12659c822911da18dc73b8ebb1d6619a4140928c807b2b6c7428dd7007a3adc097802b01b628da01ecebd0062375c742802b092212d47598637009200f475d827b033235b4790403d9d0a3af401e8ebf096a3acc01780470c8e34846f1921b04ae0a0473b8057013239e405480a701933a146a583e717fd02a608e812323c237ca04cc0b10d5a0acc1688d191a962ffa024c02b096a3acc31b80311bae124415a8e790d2e012475d88671e41012601882b51cf200ac06d8e851bae00f475f84b51d6600bc32380490132095c40c40998062375c5138281051639dc02b8099014f0b6c6f988bb245102667428d4b07ce28ba024cdd7005e18dc742802b0922048c6f982d91cee015c13180490876101c43587d50101012674280311bae048c6f982d91cee198c323868905163a7c0918df306a20b6c75840438d2e18dc4048811102620cc43487cb1a02207c20586bd06aa02a405585c30e9e165a01ec4b51d6618dc2488b39119223347b088331e9208a47908e771d760a0469082b51cf200dc7058df28063375c742802b0922399c016826d006200f46f4812901a21f744178d44807b3a14733826d092212e425d8eb71d66111c20b40319bae3a14733826d005a00ac2488ebd04d620443ee80311c5e37a2018ce851d7a399c6eb802d04da09ac405882b0c5600ac2488e851d7a399c31c8dd7005a09b413588130f962ce475f880b1056204443488090fc220cc6c98d9709ce12d47598407089610fc018803d1be6048c02a80371cf20b3473b82d105d63ac41ac83ab0aa203dc07d8883014e133a01ece671d0a375c1368b95005a09ac404883305a60b6473c82910d2e0df414f8bff05b63612018c02b09223a1475e8e670c7200b4136826b10261f2c59c8ebf101620ac15f80db05a637cc09182a505a20bac6c28a2c805701240158e85007a193402080431d6e0f3407280310482026451b4031807a038c02180490056039421d87751d6646b42958de91d0a032475d8eb7079a010432682b71cf2028c3bb825704f244dc74f831106760cbc7018e8f0062055c0a88f6b02dd03960718de900863adc0648ebb007a01247a881d71d66111458540e38086032401e804900560aec357822b01320392021c0c91d76012401e8041005619340218d931b2e139c99d8eb30c62038c6f48035027210ec14e919d04823afc12b827f0cae19fc73b88bf11823d844328bdb00be102402e856d25ca2f5214ec1390876012401e933b1d6600ac0718de9006a032475d863107e6139c74280430bda0adc1c241398092010c2f6868281c70aec0a280e4819300f474280490056201c689898b1cf20aec7598de901c63adc3ba843b0191038e015803d0092344c15d8de913163acc01a80430bda49e4235811d027100f674280490056399c0718eb7007a37a4019829d1d66262c8f58ebb0876176c137933f1022204c75f87dd11423e2c6af8704853b399c01983cd0092126c068811f8fb620342bf403d9d0a038c75b83cd1cce0124015804320e200f46f9811f1d7618cc137822b08760a7407280e70132424c20e429d857239e405282ef105a20a446188331b0219fa115ceb71d76012401591eb1d661114586411f8092038c75b8e671d0a00ac02184010a1e0392071ce671d0a012401580430bda038c6f48033023e10ec2358ebb0c661d6208fc043009200ac07191eb0cc23aca063c4cd163901266eb8e850092047c6f480c71d6e0a7475d827b045610ec0948480853b2b6c6eb8049023e37a40638eb704563a1409480290056193410e82b702a21bf473c87d71d66028c41983f9235a34c475f86631d6a1d7476e422b9ea23acc24d84471615031e6eb8e85023e37a40948029009208ac21d80c71d7609ec31d829c87073c74701429d9bae3a14024811f1bd200a4094822b018e3aec13d843b145204a4014802b008617b415b81510d3a39e43eb8df3014620cc96086b0818f10ec6f4802b0c9a0874742804308be1b1c7598e790146031c3ed87d70fba3d24419882f264634c434786071d7e10243318a3712a21414379903b106a0bc49f68ab48457375c742811f1bd204a4014802b009219347a88eb302723aec0cc86310e3a1f6c0a8919d0bee3afa0a8c2b7018e028c73c41399bd200ac02185ed0d8e144473c80a3018e1f5c4198d311d7e403426b82570502135208fc0491d0a375c015822b0576011c44886af1cf24ccc8b18df3023e04e475b815108e609cc8d68433053a1a8c837939c853b193410e87870dad05467d282811d7e39dc34d84cd0f1104e6024802b05761364072411f809200ac15d80e51bae136409c8eb680933a146eb802b1b2a3664733826d0092047408f843b053a3adc0a88de90dce182c759881107f2192c2ed933d1afe3aec31e831108c63b0478e8e03086a0c7c11186fb1d3e44ac39886670a6a18a4185935f03a63d620a8cdd70092047c21d8e671d0a0e0c75d826d005a05444214383853a3a1401583830085107656184eb15890e0e21d8e6704da00b46ca8d990d4a107475983f902a24d04113863d06223b0478e8e03086a0c7c11186fb1d3e0e0c3408edd23c9054640887d302a1107608e876c853b10ec08e8e851cce09b4016829d1bd21b9c759845f1d7618cc2ed871d10221f6c24a429d9d0a399c136802d027637cc6a187cf1016) (ReplayFast.packedGroup 6 0x12ec3578eb304ae09fc22286310f1a39da04fc04300620adc56d4099806a3adc01880291d0a00ac24888071a2639e415d805d8d3637a4991812d014605144124043806a3adc0188e850056124473380431d7609bc029c0c71bd212ec5068eb28087399c01a8eb71d0a3afc0298df3024e010c40e8e7680a700d475b8e851d7e00c4014802b0922010c73b825900ba37a425d80531d6639e420b843b08c10176019812d1c1e0342029c2b9172a0b3c14780c8809f0d4475840358062013c3268029043a00ac25c8de909663acc01a84b71d0a124402e8ebf0d42039475d8631013239e405180cf0e8a1f6c3eb843b0f8220cc41a8381013e39dc6f88df3027e135c008851916424a3c02982db0ec9027e020821d00c609fc336809d05ae14044b040998052013c02e8ebf01ca3aec018864d008200ac25c8de909663acc01a8e85056e0b4c1208df304fe3e2c6e28e7680bb00c4027864d0052010401584b91bd212cc7598035096e12bc74284911b2a366402e8e790d4e0adc1208257051203241c982b3059e027c6f98121266901760518453019d013e018802b097237a42598eb300523a1408f804f1d7e00c401584b91bd212cc75980351d0a12447c580cf1be6028c09c404f806200ac25c8e671bd212cc759803500523a14248857f101220447b087dd1f16033c6f98005014639e41658e7704b22f6a018ce850056124475e80e31d7618b402e8eb7006237a409681511d7e013c73b82650cb63d5404c413d827a390a0a8c62d11da16744678003028b1f74066403180ba3adc75e80e31d7618b4742802b092200c40278e7704ca196c03d809882730b4c73c404f809e3af201dc7971be500c675e8ebf0d2201746f280e31d6e3a1475d80290062010410e802b092200ec47680ad026e018446487cb004a227c41881391cee099432f806509e20bba09cc061008236546cc827f013a160c0c5873880bb3af40718ebb0c5a3a1401880290056124401c8de902723afc02e8e7704ca196c0248e7905a636d46f941399d7a00ac014803101c600e46f481391d0a3aec24886910cae23b446488cf0f963d84419889f0fba20c40a28e7704ca37c42d286e105da37cc73c83ad08b90516020802b0922018c13f80fb013a37cc08e80a1019904e60148e850e4a157a01ccebd1d76124425a80390c5a3a14248805d1cee099432d80491cf20ad409c8289172904e615a82d101910176031827f1a1100e67598ebd1d763a146c98d971d7e00e473b8265042e195c34883f30c5a01944768449087a23243e58f61113e2274418824b0dc21d4417683ad00ba47d43c94039828a010475e8e8500c609fc04e843b0c5a01944768279119a3a7c7a481a7007103ee03086e281cb11ac32240e39d0a00c4014828d1a0e39dc56582610f4e3a7a063c12d00663c142ed40999be60b4c73c80498d2e49342d540319d7a3a140188eb70056399c31c8491009239dc12c805f1d7e01ec6f982d31cf21a5c35d88c9119a20cc4068d01000609aa03dc1271a520bbc7b2932480bf096431c8b39119223347b0880d17b6000413540499d7a399c31c802b09220124027c2d9059a37cc73c86971e8200da024c03100760b2c15f8ada80773afc75b802b1be6138406340319d7a3a14733802b092200c46f4803b1cee010c75d826f1e861a4434b8ebf059a39e201dc0331d0a18e4015849104b209ac4048811102620cc3ee87cb263e00ea021cd07005100ee7c58b390ed500c675e8e851cce18e4014802b0922364c6cb84b51d6600ec0188ebb04de09ac376880f102614ac3f687cb0d7e1aec3b785c30d261a54387907f1d8223d447e872f10aa223c18893a902aa05aa018ce6700763af474286391b26365c33980311cee096413584170dda2024409856f1ec21f2c59c8ebf009239e415f8b9500be0a3c0218e9e8093139c0398d931b2e017c22b886f11260d6401ec2d11d6100c603182870f4100a601e80311bae3a14015849100923adc097804f1bd200a406887db0fae1f043e8883300f6026475d827b089e04ac34e870c813300ac018803d1d0a375c024804f1bd200a42488eb7025e03443ed87c10fae20cc03d80991cf24c8c30480e31cee015c131824a81c7198c350864d043a0b64140900d01533c0c053c2d712c1026601e802b00623a146eb8049009e37a401484911d6e04bc06887db0f821f5c419807b0fc20adc16982711be6053c166876f00aa028473b8e7f04c6297c34e84ef01f101ee6f48dd71d0a3afc1148e770d6a3afc7428dd71d6e04bc15b82cb1be6053c27084cd14b9013e6eb80491d6e04bc015849109760aec3578eb3088e013c2398ad2809f00bc12b82811cee015c03f87cd0f9e3d8443284070c0a092a024c02b092212cc25c8eb31bd200bc09480d10fb61f5c3e08f490fa220cc7908ebb009239dc02b826304523afc03d8e792646182412540498cd20a047c3403d8062375c742802b09223af401e8de9005204a406887db0fae1f7c3e087d110661f2c98f8e790092130c329804f013237a4014802b092204a406887df0f961f5c3ed87c110664c7c73c9325059a39dc1318be30a95026675e8e851d7e2ce411488ed0c6a39dc75d8ec10cd20a044a286510d123a7c701843b04ee132491240498922012475f807b825200a41698df300aa0b3473b826300f5)) (q (ReplayFast.packedGroup 6 0xe601a8e671d0a0afc5ca802b84da09bc01540058002005c01a8005007609f474f8bff0462000400b9432800b39e400080171d7a00d401d8e8517fe0b0c00282d91be600dc419882905da0bc409181271bae3adc072803908d10016000801717fe0b0c7428e791d7a3afc658803d023a036c1788c9b105a20a43e888331a6200dc00180051be604ec09b8eb71bae13d403e403d8002005c01a803d1d3e3a146cc8d951512390c0d6819d0362375c3378123289637ca01ec001002e3a1401a8bc304f209dc015c02b1d7500ee0008017057e2ffa01ac04304ae000473b8017006a3a1401d803d1bd2012475d816b1be6013c0ab819a80933af47428de904ae01246f9804f05164dd2027cebd1d0a37a400080171222399a024c001002e095c7bb882d101a1f4469c8e67051a19546eb403d9d0a000400b8e7704ae00f475d80491be6013c07d813702dd013e1be82928093000400b816a807b3af47428257007a37cc0eb8dd7051e4dd201dce850002005c75e804304ae39e434b803b1bd21ef4991403b9cf23a1400080171cee3af4021825700763aec32d862d01a205ac0248dd715e237ca01dc03b057e39dc74280350002005c0218257051a0a2c6eb83e700be027c6f982db1d7d00ee7428001002e39dc0218257009e3aec068816b0076375a027ce791d0a39dc75e80430d2e000400b825705da00f44168829105637cc40687c1106622943cb80ad0542375c00289410496399c99280470922039a01ac001002e39dc0218257006a3aec74281451bd236d45ff8df3058e0b0c0cd82891d3e013c04a8064809f04b475b8e4303e6013a0cdcdb51be6000400b816f8336375a0a2c0351d763a1400080171cee010c12b8145042e05bc75b811f04560ad407d8797023a2ebc6f9422b9d7a18b432d8e790d2e012427a878c842f051401a80430f4e0a4a0a2c0351d7639dc02182571bae03467428001002e051202fce850002005c75e8e790d2e034201ac001002e010c12b8e8500be37a45ff82c7051a375c0948035105a0baa01ac001002e3a1473b8ebd00be37a4021825717fe0b1c1468dd7013e3afc3318057051600d4797405f8086017c1458e9f0002005c5ff82312865017e75e8e771d0a00f46f98001002e095c7338bff057e075c6eb907109220b4c02f8ebe83af000400b819b813e1b9201ec001002e095c0cd8e67051a0a2c6eb8e9f11fe048c73c82f3105a1f041148ebf06a200f20cdc001002e18e4176882d105620343e088a5268208545f18dd71d664c94248898a82af0a249ba41559eda08a209ec8bb1ee503ee05882b52485026604c8e2081931d6c963407b879232e2032c375146d010e75e8e771d0a032475d8265008605540208b9500f637a4161813d1b6a37cc16980fb1d7e10ec2b08064827b3a141328de91d6e04b47aa8a53027a37ca03dce851d7609945ca8ebd008605545f2862d02de0ad475b8e7900f61a5c21d878c82ab3a141328001002e399c5ca82c70f8a0bb421d882d23f21f046f88df280873a141328001002e196c6eb8043172a027c75f81551bd20b0c0948f550a9505561328b951d7a261c316865b042e011c15a81571cf21e1476086970b56109c5f540439bae3af43168e850002005c7338155005a010c75b40c9819239da03dcbcb23f213d403d8df281a3048c9a340c99d7a3a14000819b1b32365400b868b087603446eb915f08ca11b475b8eb309322f0c73380c915fd0346345843b1d0a00040cd8b95002e075c06881e9813e3afa0ebce851d7a399c15f802d128220244088f610fa608a46a185528337096413182611cce375c74f864713e20cec7018ec10d1611942368eb30a7e07a20b7c0390f2905ae7ab8df082af0cf4620834e82ab375c75e862d1d0a000400b8e67005a210c5ca913d10260b1c09188a11be619fc4fa819882a301049c341459eae22d2092cbc3002e2b2a08fccb1002e2c9202ec62507fa34bc02e40e385a21d92067c27f04fa033a068c6471031033e69683e6813302646f740cd80b62b32035c11b00ce01aa064c19f03360fba063c2030729019e033811a815304bc71e409f9eae08a204cc1231b6d01761fd8eac80a70b241f34043825e44f201ac43b1e921f443e4812b1d66117c75b40318cae375c24884bb1d66066431886e91e4100ae6838dd68053015409280f880033a1401a8eb700ba3aec0298043006200a40158491000237a409680991cf2028c06687dd105e0bbc12b82651cee018c68440998c9a010415b82d3048237cc13f84848003124425d86af1d66095c13f8631088a39dc32d867f117e23047b0886504960004203405d80a6010c01a8eb7006200a47428d13051a0aec8068de9087611943a98eb280a7399c742805d1d7609bc01a8eb7006200ac248805280bb399c742802b005200c402180991cee096401a8eb70922017473c809f1bd200cc09680d10fb61f5c40688331d92181c991409f9d0a026473b82590cc6124425d8eb3082e10ec9fc40998cc61904350821f050e403416c80a880bb010c01a8eb7006200a4742802b092201746f48033025a03443ed880d0f820b4c6f982cd1cee0964493405d8442198c32086a11b2a366425884bd11a20ae41c982d312c20324781828f2019010e01a8eb71d0a3afc01880290056124402180991d76027c73c869b00ba) (q (ReplayFast.packedGroup 6 0x5c002864100523afc01a828100621a9c01c8eb7099a329401b84e10da500e600280310d4e190401c84b905721b4a01cce67005a3a1409180550002005c6f480a11eee03e4416882b09961f443ec80e519fa032a01ace851be63afc6eb81230002005c73b8f6d1a4d00a66eb8df304ae00a473b8281059a00c67338e850246000400b8e79268e0bac30380388053198c00286a10c823a146eb8df30246015412b8031007600d411080290c521b447d280b91dca3c0c03d86f2806b034474240319d0a198c00286411bae014c34240298002005c00282b9056e039c1758de91cce1814791882c80073a140018dd7000200140148ebb04f601fc01882d901623afc5f285bf0416294c094812f1bd23adc2f986af013e27d44548e6708763acc78a8d11203e27ea018c07f1d0a375c0148ebb04f6000c0008017000a37cc09180351d7e1e6452982f3105a2034024804f006212cc0a7404f8242001201ace850246015413d8001002e19b416682d71cf2029401a8e850002005c00286af009e37a426580e280ff3a146eb80291d76000c03f81271d6e04bc07d4127800a000c03f82d91d7e3a146eb80291d7609ec07d811d025237a401889f5013e160c8cf40fb9d0a09ec000801705aa0bcc1f3882d04fa203407d407f9d0a375c0148ebb04f6000400b8df3024601fc75f86570f320bcc41688291186227c0938eb7089e13346f38d04824f3a14091827b0002005c179882d101a0014259804902431b1c07dc8431ccd01fe7428dd71be6048c014807f000503e605080e39bf23dda067ce850002005c73c80a501f21f847b9407f9d0a3aec13d8001002e033c01ace6701d2210a014c003000a19a43208f85000619a47428dd7005200d475b812f00fe512c071800280ff3afc75b80050c8219a46f984cd00fe2f5c77d8688806b19a401a8df32896038e14282d507cd00d60148ebf000a19043348e850002005c091807f006a1a2203fc28507ce0b24024ce850002005c5ec8e78805300140248fa8800739dc6eb8001002e3a1413181e91cee000c0718dd71d0a098c02b8001002e00a475d865b01f63adc097844f00fd03ee13180570002005c00280e7023a04a420f8de881cf3db412540299d0a098c02b8001002e0014014900d1d6e10ec097807f9ace0014095807f1bd200b43578e6681c7375c74282630002005c6f9812301f63aec07380e281f73a146eb812304c6000400b8bae81cf368400240538246098c0008017006b359c07240038006095c6eb8e770002005c74280351d6e02040298ebe810304bc0aa405385b64c8201ac0050006095c73b8dd700a63aec14a80350101038e0aa8ebe81033a146f481290002005c7b688b480a73a1402b800500523afc114881b1ec21f4c4148001002e3a140298257000a020425c8de902520baa040c51b0876117c759802f0101014e12b811d05d500a635084d70cc6014c37940038002005c73b82571be63a146eb812301c63adc5d78ebb02aa3afc00281f902461a8402986630de61a14265843b05d620b441487d10fc2350c001802881cb10ec22f8d43005e3aca071cdf301c639dc7428dd7024600140fc825700ae000400b80e50cc61a1421d845f1d6600bc6b540e59be639dc74280051d7e0b8417282291a66206c6f487d30ca9038e73b8e851bae048c12b80051d760a5401a8de901a219c436384b3033103460008017027a39e2058c2d507d5029e00b8b0c813f12e428d407d8cda087c37880a68087010c4a5407b8de2004411080e280df2dbc62c92b9185d018e6678cc719aa13a4670405f8ee22c8a029c3c107ce0df46d0404f8d42087432689608087005c4ed403b87f60ff426f4035912248cc357402b8d92166a002c035000a0b3401580350076001413e8053008500ee01a8005059a00d400285c9000a00d41648ebd006a00140158e851d7e000400b804f00760ad46f4805f1d664c9c7af403b9d0a000400b82cb1e8a37cc759805f1bd203ec0588d211a3e00ec75d860f0f3223840f8405f8c6e04847068f6505e1013e166804f056a37a400080171d7a3a1475f8bc3059637cc09082f1105622940378ebb04f623b46eb84910ac21632027c001002e2ffa015c04f0056399c75e8005006a095c7428001002e0b2417683e7105a0a0c40689411bad013e0028035059a010e000801717fe001401a80378002005c16582c9054a3ac462c9155076601ec5b7402b9cce3af4002803500562e5416380bd17ca00042df8e85172a18e41668ebf0d22005c6c98d9705da3d9c152882d10562ed440688a5038a1d3c6ed8851045e2ce43f8849303b100ae733802b1d09001601a8005006e095c021827f04fa375c1f3805f05aa37ca021c03704ae001475e8e790002005c01a8e670c723a1402780431d7d01261428048809f0bb44168829101a20cc36a404380860a0c024c2d707cd010e12b8dd700be1fca01cc82d101a1bd201bce790002005c75e80351d0a010c16c8df3006e00e44198ebb10520bb413c827b1d3e1e9c6eb40439d7a39e474286970432000400b8d931d7e00e475d862d0cae010c5f289871ece0bb441688291056230c45b889f0a8a229433f874b1dd2071459c857312b5010e7428d991b2a00d413c827b1d3e375c01ec063033e06ca01cc03500de00e201dcd211a3e3aec306827b09a1) (ReplayFast.packedGroup 6 0x1dc428e8a8913be278c64880c317fe08c49e283430e0648244a1816507fe089420185d7107e02f48ae830f039a1cf472c84ad0b6a19d42148ca508f603bc44a87570481087e0ac85bf0aea005c02281fb1aba17bc4548fdb196e40145ff87032789056600b804503f606642f6815f043e257c3ad87710b7e15d400b8d5d0bde22ac4398897151232445e188df23762ffc0ac8c9a843f1a2c3dd8eba83f7011400b81ff22fe06ae0af90a0833301142df80170331057e9bf8c90825313cc652410b80f2116204ec22321a501c60128f9100e101860858f78808b018402283bb013a006404689cb040206344fc85a101534d642b2409d80c20eec6108201008a01a61e18d6880c308040c68045078607ec138837911e627e42d881cd0b421bfc800405381fa0232025c3bf00a501161df8201274e0efc1388379008a08040c8818d03f617ac36085ad007a0eec183809d023a17b402581190c4614f411580910a3238b470c83571c89012e1388379008a08040c8818d1f5e07ec03080410bd61b042d6803d063901161df83bb04e20de41008191060e1b042d985b10b5a16840c68faf03f602742f58119022a0044311802526b20234025853d00d214f4008811d0bda02a428c85170b0624ac207847502be058c022856311ba131c3818b950e022f4a054ce230152374a034c68b0e4e1994233892b008a2daa025c201031a1b040fd81190c4600440c88faf022a009404e827100d216b42f585ed043e04740d58047009609a4117892b025204b428c8dd2843f16cc2d685a11b7e09743d9868b0e4e199422d858308ce199c8848d2483571a2c2c18afe80d31b042d685a1040206340fd819106f204742f585ed043e01a411581190c421ce49ac8583035602348f485191bf6391c7118dd302d209ec5d24271877e09c2020c041092d09c610083e4813b0eec04e935b201502769ad8201013a03fc10083bf032209c204ec27526b60de41dd8201031a0efc94f8115032209cc006c1b90b060274006804122b909d6100837926b606d40b8827382ee09c694f8923045509ae1118615043a189c395834484c70aac5d041898dba448c0c4842b10ed0986463805580aa22a212cc1691c0105b62ba87ee82473d4428340778b42411203ac8c71156225c4548fbf114e21fc2ba85bf00ee048c03a93191212164c2c5869909061b7c0ed908303060d4c3e387c3288a1d0c3f6862f02da1c1c44d41bf8e9e1e4c4828fbf109a3f6c0df412f8b7a04ba125c36d07b900f61be803c829f06240a7424989761222120c5df0a9d065e2e68e8a807f00fc0cb422f9b5636b2116c311061907be0bd81ee8457046400891c2845308ec1a58045057906fe3a481c5037e3ed4863838d05ea1c0c359829b1e55089e3d983ea811706342f3817102ee470c045421781fe159210ac56d21c9077e0c681df2251066e100819a83f3468c5c641f3810a2a220f8c0cf16dd07a67688b2283b3444c58341d7935251420d9ce9116dd067e1db8da682ab15d40b5870302aa0f520cecc031519066e0c691748333236465c416f8ada25ea0b5c5bd1f89055e339848e82ab05ec2be92e720460ffc7ce8c5281cb0fdc28f80e4829f0dbc1248360824f05ec09341418e061c3c0a0414582c605ec6ea808c828313fc0464005800a023209ec57b1f1904e688c808c826f070c1d88ffe825f274c98b412b8af63d8a093c5d30829048638b8eaa81f728e45168a2b1fc2289207ccab525722be207bd3311d5103a62b185571005039e1e392fa81cb1d3c0e2885481c71d243aa8afa81a3005458340cf802e2ad2065c70f0e2e2baa05cc4250aee178c0c3858e81630dc41d79427211d00de01b8cb68053170c01440a5a0623162050c76f0f69027e5398017145902062c085cd02f6218c1e8407fa346264479e870f1e1a1dc203ec36915d501ee6d98e2504ea381a02bc3b11c6901567ed800480a706445e8404f8b22474488a84a880933f6457c403b8e061c3ca078b228073005c5964037802e2caa01ac56f23dd00c63a4934f0e6500b62e38fcc8053171c66940058b8641fa001c0291d0a000c6eb8001002e001475d827b1785001601680291f520012016cdd700523a140018001002e39dc1318bc280533a140018dd7000a00a4016811d025204bc6f48eb71c8612e410981190a2d00b601680311d6e3aec0018001002e375c2278c9108e60ffc6588005006a32942758c9b081a1dc45ff85210d9a32da01aceb71d76000400b844f16023242016c02904ae00d414082851d3e0b2c7338e850006375c00080171c3a03a40168005042a089c1168eb3063e3b0425d8382806b00c475b802904ae3a140018dd70002005c73b80811d7e2ffc09c80570002005c00282eb01ce20b441486050c12203441986f52646399c15d8de8806300a40018001002e050454440299d0a000c6eb8001002e00146f9812300523aec0188eb7089e32c45448c91029e11cc25d8273193610c49b8403180523aec7428dd71be6048c02a82570006000400b800500623afc3cc865719620bcc259882d1052203441987e1113e013c73c869b014a0a8c37090f101ed00c601a8dd71be60b3433680050d423a14091805504ae00c432680cf099601f4379403580523aec7428dd71be6048c12b8001002e2ebc73b40299be6095c0018dd70002))))) (q (q (q (ReplayFast.packedGroup 6 0x14840c390cf02c621dc39e805b087a22b463140bf8ada16fc2f888a91f7e070c0618fdb114e21fc4258f3d0a3a177471b81d70e9e039450091c71bb61c0c38c870b02c605943a680bf068e0bd41c782190542208c41287bf116e10bc0c2842d120504de09b808c827304e40a8c045171d04e6022813916c903f6046815102b6064c6c5808d01fa05440ad816f047e064c9338a708333175ca404193808a275451f416f82b605440468dfd1faa02340a8815b1bfa05bc2b6851d0bba29bc2909317279a0ffc45388ab02c6225c0c390cf11261cf43a08a4b0ce610f41b28a6882df011451f8c7b148d056e0ad808d1b1602340ad815101fa15b42df816f047e48ec627416f811a056c76888a91f7e443c0468ed11156225c0a8816f06ca494c626416f82c6082c0da809704161cbc0b18e6f27c21a2c9b58e4a82b7023400c815102b301145ac415182b603f4046856d0a3a16fc2ee815906f230ec0b78ed1114e22a478a815107722a843b3823f030e456444980eb084601740c9853713fa13120c9ced11156225c54f8fb714a50176309805c83130c0c6628231047a34bc6e3416f82b60114522415982b602342b680450b7e1e3c0ac8a4482db08dc04788810325015608b805482b72f7c07e4159a4762a820a8c223043a3a82084c65102a206d207ec08d021203f40ac413d808a2d3463d8b6681fb04240aa8a7b011a070c1bc80fc821302349118109027a02342b6804516b21e046ba8b8e827b04f40848d7502120234022815b2232291a0adc3c11a2d05664ea8c2082130424643808d245604240aac04516c9054e022801916b104260469223008a04245c8413da4460232098c4050a61042610a808c81fb3ffc1d192ba814715f445887231fe9011600b80450066040c6728bfe813f0ce4199897c806700cc02281bc8067011400b803302062df45ff40338f1e011400b89e10065022e36f818880c30ffc8344055886e27f2019c045002e015465d803315c230ca019c08b008a005c02a803318ba027c08e85ed0f6e0182045c045002e015465d93171156225c2ba89eb006631740c68caf1b1a1c3c6198c3b219e2f1c29b810880ab027c2f680450f6e06342f5801700aa15f404581d1203a38fc07580111f1e03f465388c709e6229c45488b310fe21ec3f480a3027a324c40a8c9d018a44e4868813108460ffc0398d8708ea056c29f413d8a4611f498c813d1939028e46388b30fd2011471f8017194e13cc008901d01d615f40c685bf187604242d48723193a028c5e240fda03a38fc0088f8f01d607442be811d008a17ac00b93172166229c43f80611852054c612881501fa309a0a9c52308fa4c64613813d88f6174c72b87690b69018680e8e3f00223e3c1e2857d008a063461d81090b5204f42f6801700c2144c75b413d812204f48c381bb1f2e4272051c0c50fca04c4874827b1f75022e04f80450066005c62d93fd2166055460b4055813e011400b80a3196e015471f8011203a03ac1e28045002e15d498b90b3115622cc44b87e90332328439d8c2b09e603143f2808b0262054c5df4055808a005c65b80451c7e4074075811d002e01842df816f0be2229c43f81590e9201520acc01719421cec89d8c8c80ab16fc02a85f081470114019801718b60f549fe908c813f00cc02280170146027c62e89eb02b22a3204fc0a30afa01140c68017013e40741e28e3f180603ac0088a851516231c8598f8f114e299c43f8c3b021205f4541847d15022ffca1f9186813f00cc0228017137e316c04f8f750b423fe40b68c1682b307440c681ff1fe6263447c850b0a52009404a8c3b06fd028e0228033002e056405141998e9209820acc045002e040c6018a8b09462a5a081c045002e00cc62c40fd8b7e3c3a051c19d18b901c60b292a0801b00340da40619ac2322a019c1c5008a16fc00b857502b230bc0198a89250e231c12c8c9b115222ac3b88fbf112e15f40ee81631912408a019c045002e27944f08159185e06342f581ff1fe650cc8779291003232e465b87710a4615f44c688f901fa40541bf83a302c6069c0b985290206142c2d880a3006645ec284806100e24f4c7d6828504a21cd43ce832d1dba1e0a051c4370ad21e7c2724033802e324417b89e313be15d40e285bf1fa632942f7926d1f76229c45487150e1219d4844884b1f7e20e476c8ff1070e07841938183014600cc1204061831a07fc0308011012e3fcc2948103029505662ba81c5008a063400b815903322a2446388a91f7e3c545ff81fb196e257c3b8821f02c6439c65c875b04e2179c5e14271802e32dc5ff88c71156225c454887b13c6277c2ba90c9219e18bc33b87030e0e14b45818c9b018a3b34255847f0d71087e2df8017248e23740ed853119361c0c05e8e6283f701140cc8017151215d488c91b714020fc43b885d3193506660ac8045031a17b400b81ff1fe643dc260806102c605ec0bb8171067e00443b88dd5006e2784012850b00ee24743dc415982b2058c0cc85bf0aea005c0228d5d2131066648e8199012a01142f687b90005066600b85ed0b7e01140ac816302f61dc40af81ff0d16066448e87b91eea01dc381848e833317b43dd8e4c82b315d40e28381008a17ac2df85ed0bba005c0cc81fb1aba17bc45388a911563efc78a889702b20dec10f895f0eb6) (ReplayFast.packedGroup 6 0x5bc5708aa682df0a941cb82f502db061c1db9041209d05a65708aec82bb2fa459e8ac922262f9a0aac95d159d04f62ba85f1262e16242c38239165d007e0aa808c8027007c009800b0036042a065c7671cd60ef43b382a524ca0e5c0e980cb23060de482c40cb86f2032a03dcdf700f609bc1368dba8197057409e837d06ca041c04680cb164a059600c8c468197001c99880ca82bb0ef43b3926503a60a941cb905923ba1bc436d813d07c61bdc1be872f011a0c2c393815d02ab05540a9415d82ba4a247138e4b04f609946de8d031c3505760038159963a2ad422a8a3682ab001c55d8ae11599054e5d180191591032e04680071da222ac44b80cb0e7d04f63b383bd06fa0de4152813902a24bcc083813d23fa0af412482be82a30a949328175072d0506a248372827b15f47af91fd0a7e42740bc8b3b1d9504e62be85a7054a4bcc1cb812b02ba1bec90a93691a7614ec0e982bd09763dc2095d2f30afa47f48108f5f009a11e415e812b057d03f60578f7081271bdc5ef8767077a0de40bd8c97187615f407e8137116246bc2b3818f23ba1bc400892eb052e469426285a10126099a09bc767011e021c04d84c50c260fec31283fd0022508c6978e9281fb1bdc1bc817b192e15f407e80ed0e421ca47e085670376343c6818da281db0d2c076834681fb1a2c3b1860d01f903be1bc817b192e15f429183b9107a0f9ca1f8bdf060642f46ad88630f6634fc35b82b10dee26dc5e992bf01dd04ce1dc82a5107a50fc1998331065e40842a082bf057a15ec124412b897602ba093ce471c320994711410ba13635f207ec7631f0604aa077c2bd058e0ab436740ed866a477a061c073008a2e3c6c18c8500e701cc07680c3008a4a445ac407381da030c03980070aea43fc0eb870302c60de4973834b1ea241ac0e2804501de4a1c52240ef808a2dea076c04516ca030e7fd80c31ff603b498b88a71e7a03bc0e1928714f503be1bc8007041640940c080ee81db01cc6364091a1de2e42039c091190a024403980c395c23082048c09101da01cc95c8c4c81233fec076407380e632140398d8302a101ce06180070ba601142f6857d024e0de485e817b0a761c0c3908815192e0ffc0488155038603f42ba88c71156225c4398bfd18c613ec2218187219619cc0fb915900b60ddc63a80eb1a5e01cc2438c9f09c903f60e183790bda1ecc46388a71e7a4bfc1f340f18cfa318a061c0c3190a03b40618a7b0aea4304455889701e2516c61040f1841615d486088ab112e229c79e80070afa05040bd8f9501df48141d18d6881db0554061c575187a01145c780070afa02462ba91b71dda075a02ac76124c9001e0458d75000e02342b685bf0be2229c4548f15203e03bc02a4075877235e202ac00702a60232003c08b026608fc07e811d011a15b428e80450b7e17742f888a7115222ac79e8fbf112e01d40e180c32476061c50f8a19143a456490680eb01e203b49d0887700aa2fb486490cb0cb233341fa8f03000e33740b2924680ab1d841dc8dd11d1204dc02a88f680eb16fc022808d0ada03f4099808b047e17c44538feb0ec201d446e8703172202440e085950f260e8c1ce82a516910246022924716f62c0c5a440758bda16fc022808d0ada03f408e8133011617c445588970ec2058c08583b91ba225c45bd8379018a01d42c1897d098a024409b8b3f219e43243818673069646b48cf413786f205b2085c13301160ee40858b9d0d9a34fa085c045169101d60458133047e16fc022808d0ada03f42f88379172225bc4b8896b0ec20ee46e88e89115621cc44b831116ea13ec085816d00ea23dc02a8b7e826704cc2df808d0ada17c4453808b026e35d483e8c86826f04dc099c04516ca022c046856d008a16fc6ba905f1721042e59f8b750d1a042c8dd40efa0fa313a045c08d008a022c18881691b162d5446e40bf81220722045c08b189a16fc07e80bf01160ee407781330ece2fd41529265072e074c82c91dd08821bc461f4133811a15b42df80bf0be20ee445588970bda1ecc929836507cd03be0ac808b811602fc09c813d011a15b40c3915901d60174609408b827a054203ac56d0b7e17c4453887f00ea03ac077808b0b2634d436d82e305ca0abc980408b8a3a15b42df85f1114e420c0c184f3115621cc44b88a91f7e177406181db02c604cc1e9848d0cf214b43a0835324fa3fb43a8808a826714742b688a72106060c7f588ab0bba01cc72c91af0e261c1c4fe808b098a1d1c3c8407589e616fc2c2813300ea10a209ec0bf01fa02342b6851d0b7e177409c813d038617c445388a911563cf47df88970186061c8ac920d01d603c4076805d133226549e6870f0a42059439e9219112501761de909b00ba1bdc3b385e918760de4a3483e724ca35bc152815b0b5a0b7417181770342069419a879b098a485c036415b8dee0ef484d946907ce0a940c4413d817e04e43b383bd18760de4046856d008a16fc2f888ab112e25c438790cf0e7a2cfc3398537052e021c262413986f202fc2f680e5877207d205fc08d0ada01142df85f1114e3cf405f80e51846468c5ad40e5817e308409b80bf011a15b42df85f111523f6c022813d16aa440a05fc0bf190a04dc09c40bf811a15b42df80fd0be204e41bc88ab112e147402285ed0bba02fc5fe93cd0e1e)) (q (ReplayFast.packedGroup 6 0x48c5c7803d0bda37b4040801482470f040814105877e077a03fc041007a01fc0c685810bca082430d83bf129e2c5203fc0571569010602b81090082330c03f80c317662f9c2e5803d020a0e8c1e1816917d104164bf898303be35a42be8153011901fe5648acd157a4a4455d83bf1ad101061b7810900fe030c02b803d02060e8c1df83c117162d8c5c680410b9606fc5ab407f80ae042401e807f11722ada03fc36f00fe1d3c08183a3077e0f045128ab3157215d494885bd21e6455c93e8aa70cfa023427c8aad02f620545574103807a0f9203fc03d11722aa202bc103007a015c08481e5019a0f941e08109030e041403f90b717dd04165db91131771040e02b8aca819b337c06180cc80af04ec0e1803d00ae0f941e083a30212061c1b78103011a048c082824725260d82081c103190a480467d413b80ae00f41f283c10746061c1b7813b02de048c0828247252a0d820b7c08d1656032c596413b82122be2040c0810119015e084813b00ad05a60df801482ab0d741b082f504ca432439f85710e0607bc046413d8b9606fa09dc03d02760f043d983ee8277030c01e836f1d2a04b61d88c7e80af042402b4127a44204f202bc03d06de38e43d98af90782015a084c03d1add04162e6857d0102096c084856a810315f40bd8081020a205426941238b9a1b642be87270d16457c22f8643062e1cb480c41038e1e070c2b8809081970dbc8ab4091a19e47b48964067877a1d9c00940538e1e46fc8a54041971a032c5b1403d86fa0de4020803d048a02342f681071b3a1cbc03380530029019e3458ae926621c5c75c405384221ebc945403d807a014c0b78066807b0104033805326b600f41bc8103022e02445ac4117a4ce04ea081c575190e3a445b2406786f22c940298041007a0d940338abd159e2aec3aa83b305ee1e4c4838845020e0d742a4933121e5019e020935b0082014c0818365020e15d49988117165a507c55a40539aea014c01e806706f2016a03dcb632226320a02dc0c30029014e01e80670186010403d8be700b60de41e18bb31746260c4bf925d00a501de03b8c7e822f2bb455393cf15c5040e01e8af8808301040818123022e040a020c37d008104662ad8b2c80830104565410386f20df402081270232010401e812d020635d400a410382aa040c5d290e7038a4ae49438b371c3e2d0a0aacbb302062ccc9338d75177104b65268a511496040c95c8a3c824f0df45654119807a01041bc83650232030c1be812717662f9c0658ba2824f030c1be8bb319be25fc5f48ba3040206344fc925d0b4202a4046411986fa2af45668abb25222b22020c379008200f409381191b3a04b20a8c5bf0aea22bc2f8412d825a011400a412d825a0544873801482a32e4409dd2b9189d04b66438b6524ce31fa08cc127008200f46ce811907c606c40d1820104ae04b42ea875d0a760c247af843515ce04cc553411980823674093803d02320fac1df812b025a1d741848e3115d104666ce836507be04ec0c681910d824a7c2d081150232004431188e726b2023457c815115ce496459441518ada16e40a88b2d0eaa0ecc93e84f3163905465159255147504ee0958ab502664ae45734133a4ce2cb2096c12b011a04b42a18ab2825b3b444538b2d20fa2ad2095cafd15ee499c55441279aea010208dd1070b3e3552082c23b001615e42e6812680830104082811b02470de4091412782fa0502091c5ed0029046e02081178f5e0f0410783ea820b0de401e8041020a12741b2820f1b120fac046872f07460f040b4851515f63dec55b4105965601043d7803d06ca2be45748b2d01970ecc92d854924dd0106020806702de01ee1bc8067008200f467a836518fe01dc94f83e90402063447980110e22059c0f688fb0cfa20ec5058cc71dae012c0b1892a80ef1fe46234067964a010601e837901862be4595929115d100f61dc803d00821d840a8404187720102023c10d00220412020c03d1dfe43ec36180770f620f8c0e982a50ec2004c84d8b03008208fc1be8379020e3f2406584190c3218940468dc70de642449f3931b057601ec023806680f70234345807a81971d8458185d523fa41ec7788249009b0134091406795762b24561937b158101061bc803d0ec208fc1be8b7d07723bfc15292b702a2004c0e98fc902562c0c03b8d9d0c32187c3128727011a0f8c6e386db0de6032c16e84d7022e13140208067008f001c0a94041808e0af47af8041045e11cc0938269025a16dc5218a9d073228d2023c047257e0972065cd0925023a0489b406782aa2b2201ec3b9054a0e5c2d78e890196019c108817513e600f4180832f020a3cb415e82bf28f64cac350866d28061bca01ec0cb07720a949798211048a0e5c2f2837d216a1604823803d0bfe04ec9649137272a49ea033c3bb07720a941cb92f3019617941be8379041e160409990b50bfe04e401e806719a2135c6e382df0c1a185c940824280cf046c0339349192a06da01ec37905c60b74336803d1a1201b464a91cc82eb0ef43d783ea82d32bac8ab8aec8267075400d826281970eec06582a5026605a40b7c379002905a655983b9072e0bd45948b2706ca05b2099c0cb02d2022c09983b9054a0e5c97984130346089a0b4c3b9054a0e5c17a80cb06ca0de40b48b2f138e2ada0b4c3b902d2) (ReplayFast.packedGroup 6 0xfe013800b1b3a2c92013c05d001600fc020813b1aea0044100802680bb00fc020803d07ce016e1d181c312b101060088201156a002c6ba8132807f0044100800b0f5a0f8401f8041000e006c013c0271721010601f801104022ad201fc01107c2002c3d68d9d003e001c4af801b24ce045c643401b92be1d841944011820600fc00d800b00222e2201fc01b007a002c6ba8d6f07ca0efc5c88ab5004f439c5b2401b8016006c008c7b10021006e00d803d1ade0f941d18187003e481479e88a7118e008e79b8cf6803f2cb49338b24803735d40054011807a0fba005c03d003e006c0058231002201dc005c023003e006c1188027001600f401f83ef265e08041d1805b018632045c5818723461ffc4008f15108a010202dc13b007f00fc00d87b300b60804034405b8016008c0618c81003e006c1188027007a2e2c1d8818723461ffc4008f15108a048c020c0410a4615f40bd93c50686457439482f503160d8c2f38247015d0106118803d011a17142b88ea105ea0d8c12384ed01be0684487403f803630ec011801f0462002c01e93ad0f660f8403380ef213614dc0458a0f007d00460208010807f0454012401b8046006c01e85ed041e0fbc3d780148047002c595401b80ba006c011800b007a016c575807d007e0234397812080bb008c09d403f8afa254c4aa85a304020412011c7b30037006c01e80232116002c100803f02160b045c5403f95d64fc455b402380b2007c01e83bd21361bdc15292b724ca4bcc7e483050826356c308812b026e01740bc810927ad006e005808d00360064593807d1f79006e575808b1891002e00d801f007a008c0058231007e01062bc820f008100fe00d80230016004601e826b003e08c4107858101fe0c8c03f8171007e3344008802501ae0a9c9d8403f803e08c401e8b85272a4e14843400b803600f4005820f07dd002e00d87af004617942f6801f007a083c2c083e500fe0efc04393cb0b9a039401f800b043a08d411983d102e6009415380ad0132065c6a982c30df202ca04cc5ed01ca026c04c40ad8b9a17940568dc11ee20b0a01fc5cd2796148c01e820f0b0201fc2f28f6f19a216a49ea80cd02e6009406b82a709160b0c20891f10df24ef421c85b5007e02d41b540e5802a03ea066c20f0db200f4985877b031612cc25a8abf13d9021e00d87af0bda021c00a8ae8810f006c107803d07ca0e8c3d785ed010e058c06640878036083c01e8312801717342bc808700160502066c08d002a01ea043c5cd0bca0c5407e8372804700f4011801a80ff021c598407b9112170c57683690e364aaa03bc03d0047083c6b7401b803601dc011801f0f66247a011c0cd00fe030c00f8077046200f400d8daf00f60d2409e87ff03f1006e03b8123019a172c00f801b02c605ec0d0808d06ee1c3c0ab401b80ee048c03f801f0462009c01e8c97278a0d0c8ae86fb061e006c011818b0bce4dbc0d780e50e524f74276824f0c520aa415f82bd17a64afa072c077003e08c401e93c500fe1c0c06680c31a6e4eac05e885118fd02be9ee84ec80ff0ee403f408f971a336405b8ce280ff01dc03f8127003d01fe03b801f007a01fc1de8767213603bc29b94431dfa49940ad80af03421b1425c837708de4f7a03bc0cd00ee016c072807780b2007c047812d019a042c03b412d877a426c02c801f007a0a9493286f71f92074c3088625025608cc02e8087031e0934797810902fe3c6a095c625057e0af49ca80d7022b021c90b410b80b217a400f803d0186001c03f83bd0a4615f415292b724ca4bcc7e4841303a6356c308873502f20654085918d0ad2042426d866a8213426c2f485a103a6356c08593d30e6a42041568fc8819b045408483bf003e0334093c7b3265d033608a8109077e033401e81e50f6604e41f6411582120804091408f877e00f4100929f031a0fa40c881151dce00449ea88e703be023c119855722ce0a42084c145019b04ec15280cd1e321eca066c13b0f662c943b3926503a628dc01e83b9256e0334077815b22a60232066c5bd0ece41648c686f115c22a9c2208ae480bb426c11a8233083501060bd8322803f0104107804102120804093801f025a2cf200fc1e5024e007c096815c803f049c0f280cd00820ef409d86f71b8e04ac3cd86f100ba007a09dc03d245d04e61008ab3156e2a9c9488aa8824f0104107812704020102093c109008204b40938139002a00f409d8b8d17162d8c1d9813c82770dbc00a8187276632b49028801112e21140aa4139824e039601e80e4825b030c00383b90255049e084812701860dbc192812d1711049e01e93730782010408486f71b8e1e6c378812b011a022c0b2805d8ece49942d680670bd200f40ad805d034a01aa084c041041e01041008109007a049a095c0ef0271049e3d983e7077204ac55a81270a85042601e81090082080409d815314722bec55b8b2723460ec40e581eb1e7a3ffc58f88a7011a265c8e7857d161e2c642188815081a13f40d0847082a70104100813b028b2c9455a9317114e3cf48d18af882770ef437b8dc70db61bc402b41098f5e4dca03fc03d2759015e0ac8b248083010401e807f07de1ebc1f283a30bda015c08483bf16662d045528b430b9605a203fc07f02070efc0814081828a005203fc10900ae010403f836f16ca))) (q (q (ReplayFast.packedGroup 6 0x6600d801712a6008c03380170031008e00d8067001e426c1d180170442088c4a9802312ae0e843b3893100d2151a011d09b0746088410e93650b7a431c35980728037006c0118017001e255c93389308037005c1108223003624f40e88d468047008c00dc00f00a600c400d4023801e005c1108223127a0e84a1d8930804351a4003400f8086014c00d8023002e0084110821d0446003c3d5895327d20c6c02889311e32006612a893c801f008c00b80530036003c101893107560104029801b001e08741118019063501a611082230382072c1cf893c8033174400c80068047008402989db134601a4011896500ea4ae44de4075878e426a034c0531346087411187ab13ce4fa4388831b1c81008e02989a30406003e0f1800e8043014c0118074801f0874010800f044605fc034831880eb005449f404380a6010a00cc00b043a088403986270c3a18543bf8599003101ce15f800680d3189c30a873080cf014c00d405d80ba014c617405d802e2ba202ac3bb00aa2be45749291001a0464595405580160804004804b033602341bc8c9719de0272006cc6903825022004c009031a0eec1bc80ff02ee2214006400b80aa2794005899a80ab005c4a840538016001a026c2c5000d00c62ba83a516260bdc42b885f1096405c02e85f0800f2b6c003804d002a014c0038adb00ce00c400b8bff0f5e304c02a872f17e2393a033c04d181d014e56d801717fe35d456d804d000e0052026cadb008a2d2456d801717fe499c0268d751829013656d80070aea430445588971826516c5fa400780a6013456d801717fe0e0460780c312be001a026c05315b6005c5ff804d1826257c033404d95b6014c034804d00e62b6c00b8bff02f615f41bc8075172a03b4381815115b6005c5ff876f00a6024c00b8bff077601da039c76f002e2ffc0398bfa80eb2b6c00b8bff0ede014c049807480ef2d1c8898c1080eb1dbc00b905b17fd01a62958adb002e2ffc0298067800e303a029cadb002e01540298e43002e2ffc3d78c15002e39fc5ff911316920eec5fe4053802e014c02a8e7f0e1e172c5ff8dd52206058c47e88fb112e014c73f874f0e1e0de42c0832b1f2a39fc029870f0ae2223c2978a610a3a22f421e886d0bc62d2202ec5890b0e0e2a02ac20f17fd014e02680318062014c5a440318b9a0634101935900622bcc5ff8017126e1592018c2030b9a06349ac8e7f0ede356c2f6803117fe01548ba801480ab24dc0254031840629842bb843b0b9a06349ac8e7f0ede15e41e780170d522b7456a91450b8e05ec0188ad080a7014c56d8e7f22263052029c05317fe17345794053802e2b6a026c08d17fe005c56b4041802e254c9a98930807f17549f7403d808a24fa013c9e10047005c4a7401b9346005c49c401189e23242005c0410036009c0088d750016008c5c4400b80ce002a013c00b007a08449a54011803600444af808d0b72001c005803d04160f941d18885020e15d40208027007e2be458b9361161900fe06d85d70d9a44844af80db0bae1b349da82c705863d3c1538f39098e3fdc19b83410b620582013c01b0022257c00380530015004600d803f0baa15d4008800b020e2ba4022805500ee05e40b980271d222d62013c01b001600f429c87ad041600444dd89b900d24b84013403f800e2ba4008c05d000e006c2ea800b007a041c188804100aa01dc0b9817902c6082c2ba801105fe08b405e93d5007e27da008c05d008200440228bdc8023006c02e80070baa0c44005803d041614e41f287ad020e015403a8077009a47f43bf82c3058e004416789f680ef15f4005803d1302451203ac57d01b245140b9806880ab002c10585d501b61b342d49121276a0b1c0088e6f012a0152034c163008a02f406980690aea0bfa034c97512f20d3202ec00b00ba019e102810280bb01749338ab480bb006c596855b047e03e202ac17324e9014e01e85390f5a2cb2020c00b007a2ea200dc00b007a04d400d4027801600f41f289f7004e052a01fc10d1eb9009e9da9137054e0b3c16890272121006e005803f048a00f410883e50746009c135801b13e60104083904711961a2c03b805319f62fac5c7916900aa440448388970ef901560788c6506de3a92029c00b007a091413589f3119602340298bb50196321a029c00b048a0234387803d04221604041904704d627cc2f6808110a64c2c0da82f5031642447e3932b054e4e5416140418082002c01e803f04220f941d18027048a09ac00d89f31196002c122808d159615c408390472662014c59780e316c1014e2e1870f01960e9c8fd4041801600f401f82111add00fe00d802700161ecc2864027801600f429c80270f5e17b400a800b048a023401e821107ca0e8c595800b020e15c403d81631cde4cc40298b2c804f1ecc00dc00b0416048a00cc02700360062013c5d70d9a4ddc00c401d8baa4faa00dc01d001e03849da40198ebe4bda008c57d1ebe4c1c9c391fc8017002c6ce802700320be40084019804e0064005813b1aea3674011401980220f840058d75007e009c1008d9d0082008c6ba8d9d007a015415292b71d12006c03a85a103a60bd4502808d0d661b24361877f003203741528a131896023c114830311ee044c314825305b901060c38a9d243a48041db839914f21b6c95b860105bd) (ReplayFast.packedGroup 6 0x14c0028b070072005400280d1000a2c1c01c8009002b00cc2ba81b28013001401d801d00122dbc01891b88013001400e8b070072070c4af903f196d001600b8039000a0eb4004801f002e00e40028009075a005401a8af91b36242c80b895f03d100d600b8005001250ec55a8c0300c9007e5f08b2a802b0014004805d0a4a00e2002c36d000a00e400a805d002e453c595941b15f217b400f809b1569005601c83ad000a17b400b87b913fe3be42ba94730ce61d04a1e870315960dec03a81c70149001600b8039007600540028b2b0b9a15e43da8b21156a15341d79353121a2ba4430817b287a14ec565837b00ea4d0c17a836d02d9001600b836d269a001200ac03b002e00e45918015006a2cac0258af924020012003c03f000d002e0058006812b025400340138026001a054c0c9000d022e0458006814b4f1400340a39dfa001a041c083000d02867358006808f011c003402b8056001a03dc07b000d01de03b800680d301a4003409d9132001a048d2f1000d023e931800681134adc00340858c9e001a040d443000d0106020800680ff3bfc003407d9e02001a012c025000d01d6118800680e31b2c00340618d92001a02ac23d000d013e15e80068097005c025805d000e2df40588ab480970eb400b836d00960f6442b907d0009012e00b82e9000e2b2c3669442806b015401c80170b9e14742c080a116423bcc6cf8ab5161a00d458e401d80760054029801d007200dc3a48b070b9e012c590819f16dd012e01c80370e922c1c0cf8022805b2c0c00340298d9a001a00ec053160e005402a803b007200740148c59209a242c40290f5009500a6583804b0ae2070c1db80070d9a2e74a2187030122049200ec05301a10056029803b001200e400a8037005200b4025801d2402316200ec055193630ec3b08b070096070c2b880c50b8a1474013811d20fa0e641ed8187076e08e44718879110e1b6c21191990b22058c00e8c9b142e0894252401d8b0215c42e2804f0d66007438187410e7a14bc1b294370ce60182027c591018a129c05b804f09ce02fc652404b80622dba016c00900a600ec00a803701a200a602a8039009600a4058805c8053015401c804b002e2c5c2e08571075e005c83e836d138e215c44382f5287a2b2c0448006802b014c02a803b001200e40148015002e2ad458b807100ba1c6c0164071840601fc60583a31aa2160401380751446049200ac76f0076014c01c8b0716de00543da80270b02080c6a88c0b00ea0e8c06581248053014c050802900a600e43a48055007600240388017075e2c5c4a69201207e41f46d2805d15f2164c42b887901d603cca1e8b1d000e2b2c40b82a504622c3427b90ea80e3014c0ec803880ab0ed4591400980a6002403240318046438a004c0310076083401d8053010a012c0428b6f160e081c62c800921c5012e00b8005956a0014871403180a600ec01b87b500ca00c401cc039197100c61068085006221240f88c0b018e0e8c09f8367111100c60f1805e804700c40028023001a011401dc053023d008e01880230076014c052403b80620032011c00500620024006c05316dd002610180090f5e1eac4f08037001a01742b28203031a05dc07f892b035500364f08203031a059c47e888f203e32ac2e680a8801317b400a818d0bda002465c87b106f233ec040930a801300343aa85e1040607142c083b3209a2414483884d1e2a225c422821b071a0e2c17e82fb001227843da895f0ee214742e2889501561a7c01d8023024900ee2e2857113c6053c86590cf2192324438986771ede448c03881311935002610187b100122854025400d840616043b787b506f2066c13583bf011d00160188b07156a0eec02a8af9164a1ec41048b2b165a1d24826800d120a01747ed819b000900c61e7801700fa2cb455a8031006e2474032809d0f76005c6c88af9040606344a783cf0796114410b856506ca04940bb82e9074a00ec49593311e4d027600b805d079e00c401b87bb1b22095457c4031802e1eac018805d013a005c4af8b23164a15d476888ab1166225c43092b527f619cc38180a301362be2051c017129e0e94a1e80071596085c1bd8231053206849e240318f5600c204ec91d146d00c600b8b250062026e5be80068063005c0188af880fb02743c78017079e2ad43dc801700fe28dc4a78581208e149c58b8b1d20623dd457c81c1039a1d54826807d120a2524591817b18d2017203fc78f079e1ed43c783cf01361ee2011c18d06f61c8c0dc807f02e208ac6e48022813717442c085ff002e026c8198af88137063400b894f0752506c6cd805d121a2184a1e8acb000e0dec03a8723037201fc0b8802301360a9c24581cf021e02ea04ec78f002e0f3c55a82030f7100762e8878a8017002c00e409b8016035a04cc00b033102560058de08097002c02540938016028a047c00b03bd0236005835a8117002c0fe4087801640ea041c00b1e5901f60058af48057002c015407b80160e2203bc00b0d8901d6005811080d3002c2aa4067801603d2021c00b27ed0106005932a807b002c7c0402580163b72011c00b0049006e152800680333f4c658400f80a60064007803d0032014c4b2801b13ce003c2ba89a3127e275446389d7115222ac7df8897191251ac83d401b80a600644d18ae1001d)) (q (ReplayFast.packedGroup 6 0x47403888c70386229c4558f3d112e01bc0c38d59173644b49e180150e060e8c075807f0de200b42ec401d8026013c4af8391004600ec01e8013009e257c1c8803b1da2229c79e80710012000c2dc807b000a17a4011871f0062155c2b3855d0ac61cdc043879b030e3564012801d236a0054075808500360084040806d1de20b9c04f8738807b488c03940318ece11048d48014805f1bc497c851680331d6c3c5400980ca000e00c803b000a000ca1d891d0019000e00c803b00e200cc00681c3118e229c79e92ff003200ec03888c7114e3cf4019800d038644b40028003003200ec019800d005e00c404b811d012a002402985bb1ffa0304008803b00e2231c455889711523efc45390890aea00cc00681c3000a1d6c2f4802700ba2754045805f030e2e6c29185d528ee06a48ac9053136e074c01e80eb06be3e4412392dc805f01340174031800a000c01891a90de204342b184e50b6201fa018c069003200ec03888c7114e21fc0048053002a3ccc21291390db603ac03e402f800a000c00c803b00e200cc00681c30012014c46388a71e7a21fc017912f1fae1b6c896808f0072039c9208dc3002a1dcc7998068805f006401d80710066016c0064019800a000c3d585d10b31000e001800d123a0012001c037000600c40384003803200dc0048053002e070c01780730e9e00fc02f804b0076000c7218b9f025e052424f8eb6807f1d3c3878571007e05ac01d402f805e005c002811d00220252018c051041a4cb2017c03700ba00640179353003200bc02e803700e2070c08d805f00962b8401d402f800a01641d187a30e6a023c00d8fc8803300fc0274009a08e0022006c0cf00190056022806a8013124401380050076002400c807100660034017801500623b4445388ab1b163cf444b805d012e000c04c879b011a0222017c01900e600640388033001a002401d8491004e035491180308033005c00c8af9001200ec01380d526222c8a00cc017265a300c55a40158012009c06a4009813600140178b530076001400a8017156a01a42b98b1d003217d44538f3d10fe002204dc02f007601a42b98005002a1774038800d2182229c455887f0136061c378806b084a4c3c69a409b80e200ec0348573000a005404d402f807601a42b98005002a1b6c01780710137003486088a711563cf444b809980e2070c01d8027000a468c896807307461bdc8c6876701221cd4046809900ba1c0c5cd402f8076001400a8017005d014e58b801700f10136029804c812b014c0f9401f80a6007a018c0530061024e02994368123014c6e6401d80a60072037c05300dd01960298064811f014c8aa408b80a650ca044c05324c1021e02986aa8107014c109407b80a6278203cc053193501ae0298ca480cf014c65b401580a6005401987bb00ce01aa036d01b09c5005600a875b00d60e04036906f00ba0bdc12f406d80da01ac03c805f262200ea03cc03300db4be402386490f56021c013c053004d00de029803680d7014c036806b18b101ce0298c5880d701b4035407180a62c1a036c01b1e3101ae00b8af880d3029c0298c9080cf0f2c6c2405780a60492019c053006501560298f168033014c00c8017161a2c74277803a809f014c3dd404da2aa008a023c5d100e1011600b8b1c80831d9c2e887ab202201c4324806680730f1c84d8066806b13e401d403380760114583402fa8762ad200fc03b00ca015c00b8ca508aa2dba00ac1e50045004e01d943b004500461e3909b0ece374437b8085003602241ce83030b5a16c404580111a5e0154009807b008e023c04882dd017a050c0208147049a1bac2818f1300360f1c16e86f100a60e0401985570f3635242fe80151d0e0c847628df51ba639ec226802f003d00ce37b85e924c23f2c2fc806c80270f1c04483032136004469780550de202143b380130142014c37b85e9042616040198fcb006a0dec04080a300ee35247638e52806b014c05082130b02004c00d839d0b5a01ac03682dc8067014c3b380a1042616041e380890606426c0088d2f00aa1bac378808500360e742d8808b0dee158c3cd803500720dec01981ad009e01cc04a8da108422e5a01cc7670142014c3cd85630ace0f1c0448303213634bc02a86f10036024c026868b0072005c1b680f680731a2c01c815f1d5100e601c836f149d01362c0839d1ba23bcc0348f1b02ee05ec893804d1b420532008c3c70ece006c1ce85b10142014c84d86f71dee477404185670ac6084c2fd84dd00ca026c00883650126029401cc36f049600e45dd40118136014c1e3909b01061d9c05082131dee17ec032801b073a16c48ee856309ba1bdc055837b035a02940088dd3178601e464840ab8ace014c37b83c70ece024c052868b0022057c753401180223292052c5630aae374403480e90d0e11da049c3c701120c0c84d80850ece006c1ce85b10116004c6e880750102028c03b80931d8e34da04dc3c70ece005c00d839d0142070404482f5156a061c1d5836d20863b52038c7ab270500e601c8bbc80c705ec9ec404b848a478a01fc05323c500e607984f1017100d62c085fc8067068ca078333082500c600b873b1951007e13d8602803b007c00e9238803f00ec27c8a88803b00ec00e8101193500760948a88802b01c4030850300c500268158d34800b) (q (ReplayFast.packedGroup 4 0x19c98b88a71e7a003400291a3003201ca004c003000e003401b800900160142003c00f001a001c00b8048801f003400383ab000a000c01b935300a2004402e40078012001c03c800300ce00340c3800500e2070c0628e0900e61d9c1e3800f241a079c03580eb0de246a42b184e50b62006c1ce400f801a01c400393b700f1001e00485cf0006019c006800700e63f8402e807107e22642003c005078e1d9c00785cf00f6000c03380710b96004c3ff88011f7e225c00d8015073a017c2bc80071f563dfa003c07700ae432c0038062802700340e18187000a48340f38b7900d5003e03d800300ce0014006808b012601c4007807700e5003e8d183b10ffe01d47df884d0139002e08e8082800f103403440038012001408e800300260152001c00300f617443d592f90082003c0374003800600143d580128007001c3c28029004e000c004800500a64be40158035010600bc7244007800a1c0c003805d001600ec2e88027001f010c00e400b8eb641bc054800e800f02a4381800d000e002c007c57507360f5a005c0170076011c030942100722be2003c311001e1d6c2ea800700161bbc00ec02b270500662f683c70006024436d86f1003d00562b8874124a61c0c01b85d700520062009c03b000a008c0f28013003a0174027875b0012) (ReplayFast.packedGroup 1 0x181e50046001400b8000800b001400183cb006607940118c0a8007001c01d80030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32771 : (runProg 6 (evenMask 217) (s32771,get4 s32771 0) p32771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h56 h60 h64 h76 h78 h87 h88 h91 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s32771 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3463,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z809 76),Z4676,(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1742,(R Z5472 u22 22),Z1742,Z1742⟩,⟨Z2484,(R (R Z7263 u30 30) u94 94),Z2484,Z2484⟩⟩,⟨⟨(R Z165 u12 12),Z3683,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1019,Z4859,Z1019,Z1019⟩,⟨(R u45 Z1899 45),Z5745,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2664,(R (R (R Z7652 u30 30) u88 88) u94 94),Z2664,Z2664⟩⟩,⟨⟨Z330,Z3880,Z330,Z330⟩,⟨Z1286,(R Z5149 u78 78),Z1286,Z1286⟩,⟨Z2079,Z5972,Z2079,Z2079⟩,Z2942⟩,⟨⟨Z512,Z4295,Z512,Z512⟩,⟨Z1466,Z5298,Z1466,Z1466⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R Z6572 u30 30) u94 94),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3519,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4730,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1782,(R (R Z5604 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u113 Z2516 113),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3737,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z4900 u56 56) u120 120),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1962,Z5768,Z1962,Z1962⟩,⟨(R u113 Z2708 113),Z7742,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z356,(R (R Z4033 u56 56) u120 120),Z356,Z356⟩,⟨Z1322,(R Z5178 u78 78),Z1322,Z1322⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6108 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2982⟩,⟨⟨(R u76 Z602 76),Z4426,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1518,Z5346,Z1518,Z1518⟩,⟨(R u109 Z2317 109),Z6684,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z932,Z4773,Z932,Z932⟩,⟨Z1843,Z5638,Z1843,Z1843⟩,⟨(R u113 Z2549 113),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z256,Z3794,Z256,Z256⟩,⟨(R Z1144 u88 88),(R Z5079 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1991,(R (R Z5798 u56 56) u120 120),Z1991,Z1991⟩,⟨Z2768,(R (R (R Z7796 u30 30) u64 64) u94 94),Z2768,Z2768⟩⟩,⟨⟨Z388,(R Z4152 u78 78),Z388,Z388⟩,⟨Z1353,Z5206,Z1353,Z1353⟩,⟨Z2206,(R Z6268 u16 16),Z2206,Z2206⟩,(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩,⟨⟨Z618,Z4533,Z618,Z618⟩,⟨(R u87 Z1607 87),Z5377,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2334 45),Z6779,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z994,(R (R (R Z4809 u22 22) u56 56) u120 120),Z994,Z994⟩,⟨Z1876,Z5720,Z1876,Z1876⟩,⟨(R u49 Z2591 49),Z7448,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3854,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5117 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2046,(R (R Z5843 u56 56) u120 120),Z2046,Z2046⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨Z455,(R Z4195 u22 22),Z455,Z455⟩,⟨(R (R u27 Z1385 27) u59 59),Z5262,(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u107 Z2237 107),Z6372,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u109 Z3141 109)⟩,⟨⟨(R Z696 u30 30),(R (R Z4574 u56 56) u120 120),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1661,Z5406,Z1661,Z1661⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6926 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z813,Z4692,Z813,Z813⟩,⟨Z1755,(R Z5494 u22 22),Z1755,Z1755⟩,⟨(R u49 Z2495 49),(R Z7297 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3708,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1029,(R (R Z4864 u56 56) u120 120),Z1029,Z1029⟩,⟨(R u109 Z1924 109),Z5753,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2677 u120 120),(R (R Z7688 u30 30) u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u87 Z334 87),Z3884,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1302 u91 91),(R Z5156 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨Z2086,(R (R Z5996 u30 30) u94 94),Z2086,Z2086⟩,(R u60 Z2950 60)⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4312,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R Z1488 u30 30),(R (R Z5303 u56 56) u120 120),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u45 Z2301 45),(R (R Z6584 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3208 u94 94)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z905 u22 22),(R (R Z4753 u22 22) u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u43 Z1801 43),Z5610,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2521 113),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3759,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u87 Z1072 87),(R Z5062 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1968,Z5774,Z1968,Z1968⟩,⟨(R u113 Z2718 113),(R Z7762 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z365,Z4042,Z365,Z365⟩,⟨(R Z1329 u30 30),(R Z5186 u78 78),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6148,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2992⟩,⟨⟨(R u76 Z606 76),Z4448,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1576,Z5351,Z1576,Z1576⟩,⟨(R u109 Z2322 109),(R Z6715 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u27 Z944 27),Z4783,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨Z1851,Z5645,Z1851,Z1851⟩,⟨(R u113 Z2553 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z269,Z3810,Z269,Z269⟩,⟨(R u87 Z1185 87),(R Z5083 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1995,Z5809,Z1995,Z1995⟩,Z2778⟩,⟨⟨Z397,(R Z4168 u78 78),Z397,Z397⟩,⟨Z1357,(R (R (R Z5218 u22 22) u56 56) u120 120),Z1357,Z1357⟩,⟨(R u43 Z2214 43),(R (R Z6289 u16 16) u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u45 Z633 45),(R (R Z4537 u56 56) u120 120),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1614,Z5382,Z1614,Z1614⟩,⟨(R u45 Z2338 45),Z6801,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z999,Z4829,Z999,Z999⟩,⟨Z1881,Z5726,Z1881,Z1881⟩,⟨(R u113 Z2605 113),(R Z7478 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3861,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1218,(R (R (R Z5123 u56 56) u78 78) u120 120),Z1218,Z1218⟩,⟨Z2050,(R (R Z5853 u56 56) u120 120),Z2050,Z2050⟩,Z2827⟩,⟨⟨Z478,Z4236,Z478,Z478⟩,⟨(R u60 (R u27 Z1417 27) 60),Z5267,(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u107 Z2241 107),Z6424,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z747 u16 16),Z4584,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1674 u94 94),Z5411,(R Z1674 u94 94),(R Z1674 u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z823,Z4706,Z823,Z823⟩,⟨Z1771,(R Z5502 u22 22),Z1771,Z1771⟩,⟨(R u113 Z2508 113),(R Z7305 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3715,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1036 u88 88),Z4874,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1943,(R (R Z5757 u56 56) u120 120),Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z7718,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z341,(R Z3992 u22 22),Z341,Z341⟩,⟨Z1307,(R Z5164 u78 78),Z1307,Z1307⟩,⟨(R Z2096 u120 120),Z6024,(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u107 Z551 107),(R Z4348 u22 22),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1492,(R (R Z5309 u56 56) u120 120),Z1492,Z1492⟩,⟨(R u45 Z2309 45),(R (R Z6596 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3551,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z920,(R Z4759 u78 78),Z920,Z920⟩,⟨(R u107 Z1815 107),Z5615,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2525 49),(R (R Z7352 u16 16) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1083 87),(R Z5067 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1979,(R (R Z5779 u56 56) u120 120),Z1979,Z1979⟩,⟨Z2731,(R (R (R Z7775 u30 30) u64 64) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R Z375 u16 16),(R Z4122 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1336,Z5195,Z1336,Z1336⟩,⟨Z2177,Z6184,Z2177,Z2177⟩,(R Z2996 u124 124)⟩,⟨⟨(R u76 Z610 76),(R (R Z4454 u56 56) u120 120),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u27 Z1584 27),Z5367,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u109 Z2326 109),(R Z6732 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3306⟩⟩,⟨⟨⟨Z87,Z3595,Z87,Z87⟩,⟨Z972,Z4794,Z972,Z972⟩,⟨Z1858,Z5652,Z1858,Z1858⟩,⟨(R u113 Z2557 113),(R Z7399 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3817,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u87 Z1189 87),(R (R Z5089 u22 22) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2018,Z5823,Z2018,Z2018⟩,(R Z2782 u120 120)⟩,⟨⟨(R Z404 u88 88),(R (R (R Z4176 u56 56) u78 78) u120 120),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u27 Z1365 27),Z5239,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R u43 Z2225 43) u59 59),Z6312,(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u109 Z660 109),Z4546,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1630,(R (R Z5393 u56 56) u120 120),Z1630,Z1630⟩,⟨(R u109 Z2358 109),(R (R Z6848 u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3353⟩⟩,⟨⟨⟨Z139,Z3653,Z139,Z139⟩,⟨Z1003,Z4837,Z1003,Z1003⟩,⟨Z1885,Z5732,Z1885,Z1885⟩,⟨(R u113 Z2617 113),Z7526,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z305,Z3866,Z305,Z305⟩,⟨(R (R (R Z1225 u22 22) u23 23) u56 56),(R Z5140 u78 78),(R (R (R Z1225 u22 22) u23 23) u56 56),(R (R (R Z1225 u22 22) u23 23) u56 56)⟩,⟨Z2056,(R (R Z5859 u56 56) u120 120),Z2056,Z2056⟩,(R u87 Z2833 87)⟩,⟨⟨(R u76 Z488 76),(R (R Z4240 u56 56) u120 120),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u60 Z1426 60),Z5275,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6456 u88 88),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,(R Z3179 u64 64)⟩,⟨⟨Z755,(R (R Z4608 u56 56) u120 120),Z755,Z755⟩,⟨Z1678,(R Z5437 u22 22),Z1678,Z1678⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7066 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4717 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1778,Z5600,Z1778,Z1778⟩,⟨(R u113 Z2512 113),(R Z7314 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z186,Z3721,Z186,Z186⟩,⟨(R Z1041 u88 88),(R (R Z4894 u56 56) u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1955,Z5763,Z1955,Z1955⟩,⟨(R u49 Z2693 49),(R (R Z7735 u30 30) u94 94),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u87 Z346 87),Z4007,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1315,(R Z5170 u78 78),Z1315,Z1315⟩,⟨(R Z2100 u120 120),Z6048,(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z2963⟩,⟨⟨(R u76 Z594 76),(R (R (R Z4355 u22 22) u56 56) u120 120),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1514 u94 94),Z5342,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2313 109),(R (R (R Z6600 u30 30) u64 64) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3241⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z924,(R Z4766 u78 78),Z924,Z924⟩,⟨Z1833,(R (R Z5628 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u49 Z2529 49),(R (R Z7361 u16 16) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3771,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1131,(R Z5072 u78 78),Z1131,Z1131⟩,⟨Z1985,(R (R Z5785 u56 56) u120 120),Z1985,Z1985⟩,⟨(R (R Z2756 u22 22) u56 56),(R (R Z7789 u30 30) u94 94),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨Z381,(R Z4138 u78 78),Z381,Z381⟩,⟨Z1343,Z5201,Z1343,Z1343⟩,⟨Z2202,(R Z6240 u16 16),Z2202,Z2202⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R u76 Z614 76),Z4466,(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u87 Z1600 87),Z5372,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2330 45),(R Z6773 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z990,(R Z4800 u22 22),Z990,Z990⟩,⟨Z1863,(R (R Z5713 u56 56) u120 120),Z1863,Z1863⟩,⟨(R u49 Z2578 49),(R Z7429 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z285,Z3823,Z285,Z285⟩,⟨(R u87 Z1193 87),(R (R Z5097 u22 22) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2038,Z5831,Z2038,Z2038⟩,(R Z2786 u120 120)⟩,⟨⟨(R u1 Z420 1),(R Z4188 u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u27 Z1377 27),(R (R Z5243 u56 56) u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u107 Z2230 107),(R Z6348 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u45 Z3125 45)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4568,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5401,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2381 u78 78),Z6863,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3373⟩⟩,⟨⟨⟨Z160,Z3671,Z160,Z160⟩,⟨Z1007,Z4854,Z1007,Z1007⟩,⟨Z1889,Z5738,Z1889,Z1889⟩,⟨(R u60 Z2642 60),(R (R (R Z7604 u30 30) u64 64) u94 94),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R Z323 u23 23),Z3875,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u27 Z1258 27),(R (R (R Z5144 u56 56) u78 78) u120 120),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨Z2064,Z5868,Z2064,Z2064⟩,(R u113 Z2924 113)⟩,⟨⟨(R u76 Z500 76),Z4252,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u76 Z1451 76),Z5287,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u107 Z2269 107),(R (R Z6492 u64 64) u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3183 u30 30)⟩,⟨⟨Z774,Z4632,Z774,Z774⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5458 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2480,(R (R (R Z7179 u16 16) u30 30) u94 94),Z2480,Z2480⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3464,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z810 76),(R (R Z4678 u56 56) u120 120),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1745,(R (R (R Z5477 u22 22) u56 56) u120 120),Z1745,Z1745⟩,⟨Z2486,(R (R (R Z7264 u30 30) u64 64) u94 94),Z2486,Z2486⟩⟩,⟨⟨(R u76 Z172 76),Z3684,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1023,Z4860,Z1023,Z1023⟩,⟨(R u45 Z1905 45),Z5746,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2670,(R (R (R Z7658 u30 30) u88 88) u94 94),Z2670,Z2670⟩⟩,⟨⟨Z331,Z3881,Z331,Z331⟩,⟨Z1287,(R Z5151 u78 78),Z1287,Z1287⟩,⟨Z2080,Z5976,Z2080,Z2080⟩,Z2946⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4296,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨Z1477,(R (R Z5299 u56 56) u120 120),Z1477,Z1477⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z6573 u30 30) u94 94),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4732,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1784,Z5606,Z1784,Z1784⟩,⟨(R u113 Z2517 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3739,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1068 u23 23),Z4903,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1964,Z5769,Z1964,Z1964⟩,⟨(R u113 Z2712 113),(R Z7747 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z359,(R (R Z4034 u56 56) u120 120),Z359,Z359⟩,⟨Z1323,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1323,Z1323⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6116,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2989⟩,⟨⟨(R u76 Z603 76),Z4430,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1572,Z5347,Z1572,Z1572⟩,⟨(R u109 Z2319 109),Z6696,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z933,Z4779,Z933,Z933⟩,⟨Z1847,(R (R Z5639 u56 56) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2550 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z258,Z3795,Z258,Z258⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5080 u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1992,(R (R Z5803 u56 56) u120 120),Z1992,Z1992⟩,⟨Z2769,(R Z7822 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z390,(R Z4154 u78 78),Z390,Z390⟩,⟨(R Z1354 u94 94),Z5207,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u43 Z2210 43),(R Z6280 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩,⟨⟨(R u45 Z622 45),Z4534,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1608,(R (R Z5378 u56 56) u120 120),Z1608,Z1608⟩,⟨(R u45 Z2335 45),(R Z6781 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z995,(R Z4812 u22 22),Z995,Z995⟩,⟨Z1877,(R (R Z5721 u56 56) u120 120),Z1877,Z1877⟩,⟨(R u113 Z2602 113),(R (R Z7453 u30 30) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z296,Z3858,Z296,Z296⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5118 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2047,Z5846,Z2047,Z2047⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨Z459,Z4204,Z459,Z459⟩,⟨(R (R u27 Z1386 27) u59 59),Z5263,(R (R u27 Z1386 27) u59 59),(R (R u27 Z1386 27) u59 59)⟩,⟨(R u107 Z2238 107),Z6380,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z4575 u56 56) u120 120),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1670,Z5407,Z1670,Z1670⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6947 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z820 76),(R (R Z4694 u56 56) u120 120),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1756,(R (R (R Z5495 u22 22) u56 56) u120 120),Z1756,Z1756⟩,⟨(R u49 Z2505 49),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z177,Z3710,Z177,Z177⟩,⟨Z1030,Z4866,Z1030,Z1030⟩,⟨(R u109 Z1925 109),Z5754,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R Z7697 u30 30) u94 94),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z335,Z3885,Z335,Z335⟩,⟨(R Z1304 u91 91),(R Z5157 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2088,Z6000,Z2088,Z2088⟩,Z2952⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R Z4318 u22 22),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R Z1489 u30 30),Z5305,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2306 45),(R (R Z6588 u30 30) u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z906 u22 22),(R Z4755 u78 78),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u43 Z1802 43),Z5611,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2522,(R (R (R Z7344 u16 16) u30 30) u94 94),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z213 1),Z3760,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1076,(R Z5063 u78 78),Z1076,Z1076⟩,⟨Z1969,(R (R Z5775 u56 56) u120 120),Z1969,Z1969⟩,⟨(R u113 Z2719 113),(R Z7768 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z366,Z4044,Z366,Z366⟩,⟨(R Z1330 u30 30),(R (R (R Z5188 u56 56) u78 78) u120 120),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2155,Z6152,Z2155,Z2155⟩,(R Z2993 u124 124)⟩,⟨⟨(R u76 Z607 76),Z4450,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u27 Z1578 27),Z5363,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2323 109),Z6717,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z959 u23 23),Z4786,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1852,Z5646,Z1852,Z1852⟩,⟨(R u113 Z2554 113),(R Z7390 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3811,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u87 Z1186 87),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1996,(R (R Z5812 u56 56) u120 120),Z1996,Z1996⟩,Z2779⟩,⟨⟨(R Z400 u88 88),(R Z4170 u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1359 u94 94),(R Z5221 u22 22),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u43 Z2216 43),(R (R Z6292 u16 16) u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u45 Z3111 45)⟩,⟨⟨(R u45 Z634 45),(R (R Z4538 u56 56) u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u87 Z1618 87),(R (R Z5386 u56 56) u120 120),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2339 45),(R Z6821 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1000,Z4833,Z1000,Z1000⟩,⟨Z1882,Z5727,Z1882,Z1882⟩,⟨(R u113 Z2613 113),(R Z7502 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z3862,Z300,Z300⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z5125 u78 78),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨Z2051,Z5855,Z2051,Z2051⟩,(R u87 Z2828 87)⟩,⟨⟨(R Z480 u12 12),(R (R Z4237 u56 56) u120 120),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u27 Z1418 27),Z5271,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨Z2242,Z6428,Z2242,Z2242⟩,(R u109 Z3151 109)⟩,⟨⟨(R Z748 u16 16),Z4588,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1675 u88 88) u94 94),(R (R Z5413 u56 56) u120 120),(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7026 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z827 u78 78),Z4708,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1772,(R (R (R Z5504 u22 22) u56 56) u120 120),Z1772,Z1772⟩,⟨(R u113 Z2509 113),(R (R Z7306 u16 16) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z183,Z3716,Z183,Z183⟩,⟨(R Z1037 u88 88),(R (R Z4879 u56 56) u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1946,Z5759,Z1946,Z1946⟩,⟨(R u49 Z2686 49),(R Z7722 u64 64),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3998,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1309,(R Z5166 u78 78),Z1309,Z1309⟩,⟨Z2097,(R Z6028 u64 64),Z2097,Z2097⟩,(R u60 Z2960 60)⟩,⟨⟨(R u107 Z556 107),(R Z4352 u22 22),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1506,Z5312,Z1506,Z1506⟩,⟨(R u45 Z2310 45),(R (R (R Z6597 u30 30) u64 64) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3555,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z921,(R Z4760 u78 78),Z921,Z921⟩,⟨(R u107 Z1818 107),Z5616,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2526 49),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1093,(R Z5068 u78 78),Z1093,Z1093⟩,⟨Z1981,Z5781,Z1981,Z1981⟩,⟨Z2734,(R (R (R Z7781 u30 30) u64 64) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R Z377 u16 16),(R Z4126 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1337,Z5197,Z1337,Z1337⟩,⟨Z2178,(R (R Z6200 u30 30) u94 94),Z2178,Z2178⟩,(R Z2998 u124 124)⟩,⟨⟨(R u76 Z611 76),(R (R Z4455 u56 56) u120 120),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u27 Z1585 27),Z5368,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 Z2327 109),(R (R Z6767 u16 16) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨⟨Z88,Z3596,Z88,Z88⟩,⟨(R u87 Z981 87),(R (R Z4795 u56 56) u120 120),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1859,Z5709,Z1859,Z1859⟩,⟨(R u113 Z2558 113),Z7401,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z276,Z3818,Z276,Z276⟩,⟨(R u87 Z1190 87),(R (R Z5093 u22 22) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2020,(R (R Z5824 u56 56) u120 120),Z2020,Z2020⟩,(R Z2783 u120 120)⟩,⟨⟨(R Z405 u88 88),(R Z4182 u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u27 Z1366 27),Z5240,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u107 Z2227 107),(R (R Z6316 u30 30) u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u109 Z663 109),Z4558,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5396,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u109 Z2360 109),(R (R Z6850 u30 30) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3357⟩⟩,⟨⟨⟨Z141,Z3654,Z141,Z141⟩,⟨Z1004,Z4849,Z1004,Z1004⟩,⟨Z1886,Z5733,Z1886,Z1886⟩,⟨Z2628,(R (R Z7531 u30 30) u94 94),Z2628,Z2628⟩⟩,⟨⟨Z309,Z3868,Z309,Z309⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5141 u78 78),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2058,Z5862,Z2058,Z2058⟩,(R Z2834 u120 120)⟩,⟨⟨(R u76 Z489 76),Z4249,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u60 Z1428 60),Z5276,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u43 Z2247 43),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z758,Z4616,Z758,Z758⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5438 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z7144 u30 30) u64 64) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3505,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4718 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1779,Z5601,Z1779,Z1779⟩,⟨(R u113 Z2513 113),(R Z7318 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3722,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1042,Z4896,Z1042,Z1042⟩,⟨Z1956,(R (R Z5764 u56 56) u120 120),Z1956,Z1956⟩,⟨(R u49 Z2694 49),(R (R Z7736 u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z348,Z4008,Z348,Z348⟩,⟨Z1316,(R Z5171 u78 78),Z1316,Z1316⟩,⟨(R Z2101 u120 120),(R (R Z6068 u30 30) u94 94),(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z2965⟩,⟨⟨(R u76 Z596 76),(R (R (R Z4356 u22 22) u56 56) u120 120),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1515 u94 94),Z5343,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2314 109),Z6612,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3242⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,(R Z4767 u78 78),Z926,Z926⟩,⟨Z1837,Z5630,Z1837,Z1837⟩,⟨(R u49 Z2530 49),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z3773,Z244,Z244⟩,⟨Z1140,(R Z5075 u78 78),Z1140,Z1140⟩,⟨Z1988,Z5788,Z1988,Z1988⟩,⟨(R (R Z2757 u22 22) u56 56),(R (R (R Z7790 u30 30) u64 64) u94 94),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z383,(R Z4140 u78 78),Z383,Z383⟩,⟨Z1347,Z5202,Z1347,Z1347⟩,⟨Z2203,(R (R Z6248 u16 16) u88 88),Z2203,Z2203⟩,(R u60 Z3067 60)⟩,⟨⟨(R u76 Z615 76),Z4468,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1601,Z5373,Z1601,Z1601⟩,⟨(R u45 Z2331 45),(R Z6774 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3316 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3616,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z991,(R Z4804 u22 22),Z991,Z991⟩,⟨Z1866,Z5715,Z1866,Z1866⟩,⟨(R u49 Z2579 49),(R (R Z7435 u30 30) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z289,Z3825,Z289,Z289⟩,⟨(R u87 Z1194 87),(R (R (R (R Z5098 u22 22) u56 56) u78 78) u120 120),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2041,(R (R Z5833 u56 56) u120 120),Z2041,Z2041⟩,Z2787⟩,⟨⟨(R u65 Z437 65),Z4190,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u27 Z1382 27) u59 59),Z5245,(R (R u27 Z1382 27) u59 59),(R (R u27 Z1382 27) u59 59)⟩,⟨(R u107 Z2232 107),(R Z6356 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z693 u16 16),Z4570,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5402,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2382,(R Z6885 u16 16),Z2382,Z2382⟩,Z3375⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3672,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1008,(R (R Z4855 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1890,(R (R Z5739 u56 56) u120 120),Z1890,Z1890⟩,⟨(R u60 Z2643 60),(R Z7622 u64 64),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R Z325 u23 23),Z3876,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u27 Z1266 27),(R Z5146 u78 78),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2067,(R (R Z5871 u56 56) u120 120),Z2067,Z2067⟩,(R u113 Z2928 113)⟩,⟨⟨(R u76 Z501 76),Z4280,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u76 Z1453 76),(R (R Z5288 u56 56) u120 120),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u107 Z2270 107),(R (R Z6536 u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z775,(R (R Z4636 u56 56) u120 120),Z775,Z775⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5459 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2481,(R Z7182 u16 16),Z2481,Z2481⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z811,(R (R Z4680 u56 56) u120 120),Z811,Z811⟩,⟨Z1749,(R (R (R Z5484 u22 22) u56 56) u120 120),Z1749,Z1749⟩,⟨(R u49 Z2490 49),(R Z7282 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z173,Z3688,Z173,Z173⟩,⟨Z1024,Z4861,Z1024,Z1024⟩,⟨Z1913,(R (R Z5748 u56 56) u120 120),Z1913,Z1913⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z332 87),Z3882,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1299,(R Z5152 u78 78),Z1299,Z1299⟩,⟨Z2082,Z5980,Z2082,Z2082⟩,(R u60 Z2947 60)⟩,⟨⟨(R u43 Z530 43),(R (R Z4298 u56 56) u120 120),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1480,Z5301,Z1480,Z1480⟩,⟨(R u45 Z2299 45),(R (R Z6576 u30 30) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3206 u94 94)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3524,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z883,(R Z4751 u78 78),Z883,Z883⟩,⟨(R u43 Z1789 43),Z5608,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3756,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u87 Z1070 87),(R Z5057 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1965,(R (R Z5770 u56 56) u120 120),Z1965,Z1965⟩,⟨(R u113 Z2713 113),Z7749,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z360,(R (R Z4035 u56 56) u120 120),Z360,Z360⟩,⟨Z1327,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6136 u30 30) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2990⟩,⟨⟨(R u76 Z604 76),Z4432,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u27 Z1573 27),(R (R Z5348 u56 56) u120 120),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u109 Z2320 109),(R Z6708 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z934,(R (R Z4780 u56 56) u120 120),Z934,Z934⟩,⟨Z1849,Z5642,Z1849,Z1849⟩,⟨(R u113 Z2551 113),(R Z7371 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z262,Z3799,Z262,Z262⟩,⟨(R Z1146 u94 94),(R Z5081 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1993,Z5805,Z1993,Z1993⟩,⟨Z2770,(R Z7836 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z392,(R Z4160 u78 78),Z392,Z392⟩,⟨(R Z1355 u94 94),(R Z5216 u22 22),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u43 Z2211 43),(R Z6284 u16 16),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u45 Z628 45),Z4535,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u87 Z1612 87),Z5380,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2336 45),Z6788,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z996,Z4827,Z996,Z996⟩,⟨Z1879,Z5723,Z1879,Z1879⟩,⟨(R u113 Z2603 113),(R (R Z7459 u30 30) u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3859,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5120 u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2048,(R (R Z5848 u56 56) u120 120),Z2048,Z2048⟩,(R (R Z2811 u23 23) u56 56)⟩,⟨⟨Z466,Z4214,Z466,Z466⟩,⟨Z1413,(R (R Z5264 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u107 Z2239 107),(R Z6400 u64 64),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z724,(R (R Z4576 u56 56) u120 120),Z724,Z724⟩,⟨(R (R Z1672 u88 88) u94 94),(R (R Z5408 u56 56) u120 120),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6954,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z821 76),(R (R Z4696 u56 56) u120 120),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1768,(R Z5498 u22 22),Z1768,Z1768⟩,⟨(R u113 Z2506 113),(R Z7300 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3712,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1031,Z4867,Z1031,Z1031⟩,⟨(R u109 Z1931 109),Z5755,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z7703 u30 30) u94 94),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z336 87),Z3886,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1305,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1305,Z1305⟩,⟨Z2090,Z6008,Z2090,Z2090⟩,(R u60 Z2957 60)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R Z4326 u22 22),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R Z1490 u30 30),Z5306,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2307 45),(R (R Z6592 u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R Z3210 u94 94)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3547,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z907,(R Z4757 u78 78),Z907,Z907⟩,⟨(R u43 Z1804 43),Z5612,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2523 49),(R Z7347 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3761,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1077,(R Z5064 u78 78),Z1077,Z1077⟩,⟨Z1970,Z5777,Z1970,Z1970⟩,⟨(R u113 Z2720 113),(R (R Z7771 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z369,Z4046,Z369,Z369⟩,⟨(R Z1333 u30 30),(R (R (R Z5189 u56 56) u78 78) u120 120),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2175,Z6156,Z2175,Z2175⟩,(R Z2994 u124 124)⟩,⟨⟨(R u76 Z608 76),Z4452,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u27 Z1579 27),Z5365,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 Z2324 109),(R Z6719 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z968 87),Z4788,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1853,(R (R Z5648 u56 56) u120 120),Z1853,Z1853⟩,⟨(R u113 Z2555 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3813,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u87 Z1187 87),(R Z5086 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2006,(R (R Z5813 u56 56) u120 120),Z2006,Z2006⟩,Z2780⟩,⟨⟨Z401,(R Z4172 u78 78),Z401,Z401⟩,⟨(R u27 Z1361 27),Z5236,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u43 Z2218 43),Z6296,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u109 Z657 109),(R (R Z4539 u56 56) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1621 u91 91),Z5391,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u109 Z2356 109),(R Z6824 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3651,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1001,(R (R Z4834 u56 56) u120 120),Z1001,Z1001⟩,⟨Z1883,(R (R Z5728 u56 56) u120 120),Z1883,Z1883⟩,⟨(R u113 Z2614 113),(R Z7507 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z302,Z3863,Z302,Z302⟩,⟨(R (R (R Z1223 u22 22) u23 23) u56 56),(R Z5126 u78 78),(R (R (R Z1223 u22 22) u23 23) u56 56),(R (R (R Z1223 u22 22) u23 23) u56 56)⟩,⟨Z2053,Z5856,Z2053,Z2053⟩,Z2830⟩,⟨⟨(R Z483 u12 12),(R (R Z4238 u56 56) u120 120),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u60 (R u27 Z1420 27) 60),Z5272,(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u43 Z2243 43),Z6432,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3153⟩,⟨⟨(R Z749 u16 16),Z4592,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1676 u88 88),(R (R Z5414 u56 56) u120 120),(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨Z2435,(R (R Z7056 u16 16) u88 88),Z2435,Z2435⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4714 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1774,(R (R (R Z5505 u22 22) u56 56) u120 120),Z1774,Z1774⟩,⟨(R u113 Z2510 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3718,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R Z1038 u88 88),(R (R Z4885 u56 56) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1950,Z5760,Z1950,Z1950⟩,⟨(R u49 Z2687 49),(R (R Z7733 u30 30) u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u87 Z343 87),Z4005,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1310,(R Z5167 u78 78),Z1310,Z1310⟩,⟨(R Z2098 u120 120),Z6032,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u60 Z2961 60)⟩,⟨⟨(R u76 Z592 76),(R (R (R Z4353 u22 22) u56 56) u120 120),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1507,(R (R (R Z5323 u22 22) u56 56) u120 120),Z1507,Z1507⟩,⟨(R u45 Z2311 45),(R (R (R Z6598 u30 30) u64 64) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3559,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z922,(R Z4763 u78 78),Z922,Z922⟩,⟨(R u107 Z1819 107),(R (R Z5621 u56 56) u120 120),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2527 49),(R Z7354 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3765,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1127,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1127,Z1127⟩,⟨Z1982,Z5782,Z1982,Z1982⟩,⟨Z2742,(R (R Z7782 u30 30) u94 94),Z2742,Z2742⟩⟩,⟨⟨(R Z378 u16 16),(R Z4128 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1341,Z5198,Z1341,Z1341⟩,⟨Z2198,Z6216,Z2198,Z2198⟩,(R u107 Z3037 107)⟩,⟨⟨(R u76 Z612 76),(R (R Z4456 u56 56) u120 120),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1588,(R (R Z5369 u56 56) u120 120),Z1588,Z1588⟩,⟨(R u109 Z2328 109),(R Z6769 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R (R Z3312 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z986 u91 91),Z4797,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1861,Z5711,Z1861,Z1861⟩,⟨Z2575,Z7406,Z2575,Z2575⟩⟩,⟨⟨Z277,Z3820,Z277,Z277⟩,⟨(R u87 Z1191 87),(R (R Z5094 u22 22) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2021,(R (R Z5828 u56 56) u120 120),Z2021,Z2021⟩,(R Z2784 u120 120)⟩,⟨⟨(R u1 Z411 1),(R Z4184 u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u27 Z1368 27),Z5241,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u107 Z2228 107),Z6320,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u109 Z664 109),Z4560,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5398,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2361 109),(R (R Z6854 u30 30) u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3359⟩⟩,⟨⟨⟨Z148,Z3656,Z148,Z148⟩,⟨Z1005,Z4851,Z1005,Z1005⟩,⟨Z1887,(R (R Z5734 u56 56) u120 120),Z1887,Z1887⟩,⟨(R u60 Z2636 60),(R (R Z7537 u30 30) u94 94),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z315,Z3873,Z315,Z315⟩,⟨Z1254,(R Z5142 u78 78),Z1254,Z1254⟩,⟨Z2060,(R (R Z5864 u56 56) u120 120),Z2060,Z2060⟩,(R Z2916 u59 59)⟩,⟨⟨Z495,Z4250,Z495,Z495⟩,⟨(R u60 Z1431 60),(R (R Z5281 u56 56) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z6464 u88 88),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z772,Z4620,Z772,Z772⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R Z5439 u22 22) u56 56) u120 120),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7162 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3506,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4719 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1780,Z5602,Z1780,Z1780⟩,⟨(R u113 Z2514 113),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z190,Z3733,Z190,Z190⟩,⟨(R (R Z1063 u22 22) u23 23),Z4897,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z1957,Z5766,Z1957,Z1957⟩,⟨(R u49 Z2699 49),(R (R Z7739 u30 30) u94 94),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z353,Z4020,Z353,Z353⟩,⟨Z1317,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1317,Z1317⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6084,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2978⟩,⟨⟨(R u76 Z597 76),(R Z4364 u22 22),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1516 u94 94),Z5344,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2315 109),Z6640,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3244⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3569,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z927,Z4768,Z927,Z927⟩,⟨Z1840,Z5633,Z1840,Z1840⟩,⟨(R u49 Z2531 49),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z3774,Z247,Z247⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5077 u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1989,(R (R Z5792 u56 56) u120 120),Z1989,Z1989⟩,⟨(R Z2759 u22 22),(R (R (R Z7793 u30 30) u64 64) u94 94),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z384,(R Z4146 u78 78),Z384,Z384⟩,⟨Z1348,Z5203,Z1348,Z1348⟩,⟨Z2204,(R (R (R Z6257 u16 16) u30 30) u94 94),Z2204,Z2204⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨(R u76 Z616 76),Z4514,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1602,Z5375,Z1602,Z1602⟩,⟨(R u45 Z2332 45),(R Z6777 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3617,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z992,(R Z4806 u22 22),Z992,Z992⟩,⟨Z1869,Z5716,Z1869,Z1869⟩,⟨(R u49 Z2587 49),Z7438,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z292,Z3830,Z292,Z292⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z5101 u22 22) u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2043,(R (R Z5834 u56 56) u120 120),Z2043,Z2043⟩,Z2801⟩,⟨⟨(R u65 Z440 65),Z4192,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R u27 Z1383 27) u59 59),Z5246,(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u107 Z2233 107),Z6364,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3137 109)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4572,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1657,Z5403,Z1657,Z1657⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6920 u16 16) u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3378⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3675,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1017,Z4857,Z1017,Z1017⟩,⟨(R u45 Z1892 45),Z5741,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u60 Z2648 60),(R Z7644 u88 88),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z328,Z3878,Z328,Z328⟩,⟨(R u27 Z1267 27),(R Z5147 u78 78),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2076,Z5882,Z2076,Z2076⟩,(R u113 Z2934 113)⟩,⟨⟨Z505,Z4293,Z505,Z505⟩,⟨(R u76 Z1456 76),Z5290,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6540,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,Z3185⟩,⟨⟨Z776,Z4648,Z776,Z776⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5460 u22 22) u56 56) u120 120),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2482,(R (R Z7193 u30 30) u94 94),Z2482,Z2482⟩,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3467,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z812,Z4688,Z812,Z812⟩,⟨Z1754,(R (R (R Z5490 u22 22) u56 56) u120 120),Z1754,Z1754⟩,⟨(R u49 Z2491 49),(R (R Z7295 u16 16) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3707,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1025,Z4863,Z1025,Z1025⟩,⟨(R u109 Z1918 109),(R (R Z5749 u56 56) u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R Z7677 u64 64) u88 88),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z333,Z3883,Z333,Z333⟩,⟨(R Z1301 u91 91),(R (R (R Z5153 u56 56) u78 78) u120 120),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨Z2084,(R Z5984 u88 88),Z2084,Z2084⟩,(R u60 Z2949 60)⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4299 u56 56) u120 120),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R Z1487 u30 30),Z5302,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u45 Z2300 45),(R (R Z6580 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3207 u94 94)⟩⟩,⟨⟨⟨Z35,Z3525,Z35,Z35⟩,⟨(R Z904 u22 22),(R Z4752 u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u43 Z1792 43),Z5609,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2519 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3758,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u87 Z1071 87),(R Z5060 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1967,Z5772,Z1967,Z1967⟩,⟨(R u113 Z2714 113),Z7754,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z363,(R (R Z4036 u56 56) u120 120),Z363,Z363⟩,⟨(R Z1328 u30 30),(R Z5185 u78 78),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6144,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2991⟩,⟨⟨(R u76 Z605 76),Z4436,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1575,Z5350,Z1575,Z1575⟩,⟨(R u109 Z2321 109),(R Z6712 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3262⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3578,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,Z4782,Z936,Z936⟩,⟨Z1850,(R (R Z5643 u56 56) u120 120),Z1850,Z1850⟩,⟨(R u113 Z2552 113),(R Z7383 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3800,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5082 u78 78),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1994,(R (R Z5807 u56 56) u120 120),Z1994,Z1994⟩,Z2777⟩,⟨⟨Z394,(R Z4166 u78 78),Z394,Z394⟩,⟨(R Z1356 u94 94),(R Z5217 u22 22),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u43 Z2212 43),(R Z6285 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3105⟩,⟨⟨(R u45 Z631 45),Z4536,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u87 Z1613 87),Z5381,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2337 45),(R Z6794 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z998,Z4828,Z998,Z998⟩,⟨Z1880,Z5725,Z1880,Z1880⟩,⟨(R u113 Z2604 113),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3860,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1200 87),(R Z5122 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2049,(R (R Z5849 u56 56) u120 120),Z2049,Z2049⟩,(R (R Z2812 u23 23) u56 56)⟩,⟨⟨Z477,Z4234,Z477,Z477⟩,⟨(R u27 Z1414 27),Z5266,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u107 Z2240 107),(R (R Z6416 u30 30) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z746 u16 16),Z4582,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1673 u88 88) u94 94),Z5410,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6977 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z822 76),Z4704,(R u76 Z822 76),(R u76 Z822 76)⟩,⟨Z1770,(R (R (R Z5499 u22 22) u56 56) u120 120),Z1770,Z1770⟩,⟨(R u113 Z2507 113),(R Z7302 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3713,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1035,(R (R Z4872 u56 56) u120 120),Z1035,Z1035⟩,⟨Z1939,Z5756,Z1939,Z1939⟩,⟨Z2681,(R (R (R Z7704 u30 30) u64 64) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u87 Z340 87),Z3970,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1306 u91 91),(R Z5163 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2093,Z6016,Z2093,Z2093⟩,(R u60 Z2958 60)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R Z4340 u22 22),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R Z1491 u30 30),(R (R Z5308 u56 56) u120 120),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2308 45),(R (R Z6594 u30 30) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3550,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z908 u22 22),(R Z4758 u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1807,(R (R Z5613 u56 56) u120 120),Z1807,Z1807⟩,⟨(R u49 Z2524 49),(R Z7351 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3762,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1082 87),(R Z5065 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1972,Z5778,Z1972,Z1972⟩,⟨(R u113 Z2726 113),(R (R Z7774 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z372,Z4048,Z372,Z372⟩,⟨Z1335,(R Z5192 u78 78),Z1335,Z1335⟩,⟨Z2176,(R Z6168 u64 64),Z2176,Z2176⟩,(R Z2995 u124 124)⟩,⟨⟨(R u76 Z609 76),(R (R Z4453 u56 56) u120 120),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1582,Z5366,Z1582,Z1582⟩,⟨(R u109 Z2325 109),Z6726,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3593,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z969 87),Z4789,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1856,(R (R Z5649 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2556 113),(R (R Z7397 u16 16) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3816,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u87 Z1188 87),(R Z5087 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2017,(R (R Z5819 u56 56) u120 120),Z2017,Z2017⟩,(R Z2781 u120 120)⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4174 u56 56) u78 78) u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u27 Z1362 27),Z5237,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u43 Z2223 43),(R Z6304 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u109 Z659 109),(R (R Z4540 u56 56) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1625,Z5392,Z1625,Z1625⟩,⟨(R u109 Z2357 109),(R (R Z6839 u30 30) u94 94),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3652,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1002,Z4836,Z1002,Z1002⟩,⟨Z1884,Z5730,Z1884,Z1884⟩,⟨(R u113 Z2616 113),(R (R Z7522 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z304,Z3864,Z304,Z304⟩,⟨(R (R (R Z1224 u22 22) u23 23) u56 56),(R Z5138 u78 78),(R (R (R Z1224 u22 22) u23 23) u56 56),(R (R (R Z1224 u22 22) u23 23) u56 56)⟩,⟨Z2054,(R (R Z5858 u56 56) u120 120),Z2054,Z2054⟩,(R u87 Z2831 87)⟩,⟨⟨Z484,(R (R Z4239 u56 56) u120 120),Z484,Z484⟩,⟨(R u60 (R u27 Z1422 27) 60),(R (R Z5273 u56 56) u120 120),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u43 Z2244 43),Z6444,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3158⟩,⟨⟨Z750,Z4596,Z750,Z750⟩,⟨(R (R Z1677 u88 88) u94 94),Z5417,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R Z2457 u16 16),(R (R (R Z7059 u16 16) u30 30) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3500,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4716 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1775,Z5598,Z1775,Z1775⟩,⟨(R u113 Z2511 113),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3719,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1040 u88 88),(R (R Z4890 u56 56) u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1953,Z5762,Z1953,Z1953⟩,⟨(R u49 Z2688 49),(R (R Z7734 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z345 87),Z4006,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1311,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1311,Z1311⟩,⟨(R Z2099 u120 120),(R Z6037 u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u76 Z593 76),(R (R (R Z4354 u22 22) u56 56) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1513 u94 94),Z5341,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2312 45),(R (R (R Z6599 u30 30) u64 64) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3238⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3561,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z923,(R (R (R Z4764 u56 56) u78 78) u120 120),Z923,Z923⟩,⟨(R u107 Z1828 107),Z5627,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),(R Z7357 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3769,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1128,(R Z5071 u78 78),Z1128,Z1128⟩,⟨Z1983,(R (R Z5784 u56 56) u120 120),Z1983,Z1983⟩,⟨Z2751,(R (R (R Z7786 u30 30) u64 64) u94 94),Z2751,Z2751⟩⟩,⟨⟨Z380,(R (R Z4130 u22 22) u78 78),Z380,Z380⟩,⟨Z1342,Z5200,Z1342,Z1342⟩,⟨Z2201,Z6220,Z2201,Z2201⟩,(R u107 Z3042 107)⟩,⟨⟨(R u76 Z613 76),Z4464,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u27 Z1591 27),Z5371,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨Z2329,(R (R (R Z6770 u16 16) u30 30) u94 94),Z2329,Z2329⟩,(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z989,Z4798,Z989,Z989⟩,⟨Z1862,Z5712,Z1862,Z1862⟩,⟨(R u49 Z2576 49),(R Z7424 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z283,Z3821,Z283,Z283⟩,⟨(R u87 Z1192 87),(R (R Z5096 u22 22) u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2032,Z5830,Z2032,Z2032⟩,Z2785⟩,⟨⟨(R u1 Z414 1),(R Z4186 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1371 27),Z5242,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2229 107),Z6332,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u45 Z3124 45)⟩,⟨⟨(R Z665 u78 78),Z4566,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5399 u56 56) u120 120),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2363 109),(R (R (R Z6855 u30 30) u64 64) u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3372⟩⟩,⟨⟨⟨Z154,Z3668,Z154,Z154⟩,⟨Z1006,Z4852,Z1006,Z1006⟩,⟨Z1888,Z5736,Z1888,Z1888⟩,⟨(R u60 Z2637 60),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z321 u23 23),Z3874,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u27 Z1255 27),(R Z5143 u78 78),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2062,(R (R Z5865 u56 56) u120 120),Z2062,Z2062⟩,(R u113 Z2921 113)⟩,⟨⟨(R u76 Z499 76),Z4251,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1450,Z5286,Z1450,Z1450⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z6476 u88 88),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z773,Z4624,Z773,Z773⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5442 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2476,(R Z7173 u16 16),Z2476,Z2476⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3517,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4720 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1781,Z5603,Z1781,Z1781⟩,⟨(R u113 Z2515 113),(R (R Z7333 u16 16) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z194,Z3735,Z194,Z194⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z4899 u56 56) u120 120),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z1959,Z5767,Z1959,Z1959⟩,⟨(R u49 Z2700 49),(R (R (R Z7740 u30 30) u64 64) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z354,Z4032,Z354,Z354⟩,⟨Z1321,(R Z5176 u78 78),Z1321,Z1321⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6092,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,Z2979⟩,⟨⟨(R u76 Z599 76),(R Z4366 u22 22),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R Z1517 u94 94),Z5345,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2316 109),Z6676,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3570,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z930,Z4771,Z930,Z930⟩,⟨Z1841,(R (R Z5634 u56 56) u120 120),Z1841,Z1841⟩,⟨(R u49 Z2532 49),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z249,Z3793,Z249,Z249⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5078 u78 78),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1990,Z5797,Z1990,Z1990⟩,⟨(R (R Z2760 u22 22) u56 56),(R (R (R Z7795 u30 30) u64 64) u94 94),(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨Z386,(R Z4150 u78 78),Z386,Z386⟩,⟨Z1349,(R (R Z5204 u56 56) u120 120),Z1349,Z1349⟩,⟨Z2205,(R (R (R Z6260 u16 16) u30 30) u94 94),Z2205,Z2205⟩,(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩,⟨⟨(R u76 Z617 76),Z4516,(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u87 Z1606 87),Z5376,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2333 45),(R (R Z6778 u16 16) u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3618,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z993,(R Z4808 u22 22),Z993,Z993⟩,⟨Z1875,Z5717,Z1875,Z1875⟩,⟨(R u49 Z2588 49),(R (R Z7444 u30 30) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3833,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5116 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2044,(R (R Z5839 u56 56) u120 120),Z2044,Z2044⟩,Z2804⟩,⟨⟨(R u65 Z446 65),(R Z4193 u22 22),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R u27 Z1384 27) u59 59),Z5258,(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨(R u107 Z2235 107),(R (R Z6368 u30 30) u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z4573 u56 56) u120 120),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1658,(R (R Z5404 u56 56) u120 120),Z1658,Z1658⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3380⟩⟩,⟨⟨⟨Z164,Z3680,Z164,Z164⟩,⟨Z1018,Z4858,Z1018,Z1018⟩,⟨(R u45 Z1898 45),(R (R Z5743 u56 56) u120 120),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2651 u56 56),(R Z7647 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u87 Z329 87),Z3879,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1279,(R Z5148 u78 78),Z1279,Z1279⟩,⟨Z2077,Z5964,Z2077,Z2077⟩,(R u113 Z2937 113)⟩,⟨⟨(R Z510 u78 78),Z4294,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R Z5294 u56 56) u120 120),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u107 Z2273 107),Z6552,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3195⟩,⟨⟨(R u76 Z808 76),(R (R Z4660 u56 56) u120 120),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1731,(R (R (R Z5469 u22 22) u56 56) u120 120),Z1731,Z1731⟩,⟨Z2483,(R (R Z7239 u30 30) u94 94),Z2483,Z2483⟩,Z3462⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32771 ok32771)
