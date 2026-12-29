import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s12548 : Store4 := (N (N (N (N (L 9735 50691256 29679183 33864349726) (L 39660179 63292111 13237654827085880 16385210637354) (L 25812090008 6237280849675981850 201009 43016228) (L 29655601 118375 22588444696 29655601)) (N (L 51712645 15696548432516 15195230769 34146942036) (L 8138259 6128983214411523140 130811 62504558) (L 30914203270 47701 211277 25549634616) (L 32797451428 32407670473 86056 32797451428)) (N (L 5509485061 20748875 13097123769017444 58527752) (L 7612490269928596 111315 130687 21512085518) (L 14107824677 114383 215393 14107824677) (L 65896115 29153899 33339535436 65896115)) (N (L 44898955 31863445133 31780467 29974151206) (L 19528695165964 31765017 211225 25543343152) (L 61950092 28627557 214393 61950092) (L 50691743 34020383467 7892864646271000 50691743))) (N (N (L 71303 11428729413 34288819947 25813876776) (L 22293011 16522793294024 17144231342264 114224) (L 15418974878872 113307 205117 15965226033190) (L 91795 61197991 27688737816 91795)) (N (L 51726981 52792967 25303962931248 33885845616) (L 41758355 8600134121530564 16807942717 11288260397064) (L 7661178405 59095765 215375 61921340) (L 8739115545 32407669449 98368 8739115545)) (N (L 27022135943 53843595 66448115 29972569102) (L 79387 126675 13449173378055230 42018836) (L 14105727497 24202299619416 221537 14105727497) (L 33604330666 65919723 33878505556 33604330666)) (N (L 72205 31867640517 33353319 32002359406) (L 10069198377858070 56994457 212253 13081438616632) (L 16540199 28625445 201607 16540199) (L 34141732510 34020383461 33325903896 34141732510))) (N (N (L 9703941 30791799493 34288291535 8951009304419368) (L 55913107 32271079624 128635 16385215880254) (L 20079519484420 128715 215361 43546662) (L 64320179 60657319 33862776856 64320179)) (N (L 39654023 11547632701049924 6669628066400871474 8954177916565600) (L 9855475836790792 8600133718083732 13378667731269692 8174200038640648) (L 6587436553 66435797 214357 6587436553) (L 50688681 33483510473 108628 50688681)) (N (L 11565309168772 14649955853 33484557013 29967802382) (L 81563 8670640303869078 17556546632894 13078754262052) (L 15967659052196 15491736383648 199021 15967659052196) (L 17205417301146 62772939 33885845616 17205417301146)) (N (L 8134151 11759152057322510 66973427 15972892200996) (L 7821947101064334 65385161 217375 51462212) (L 29130289 62247653 215421 29130289) (L 8740696625 63298253 8881875362824216 8740696625))) (N (N (L 9710085 30791797381 17486886587598 28507678796) (L 14588969297028 124627 66976507 60931688) (L 117413 32817757 222127 48263216) (L 64320165 16270021161 32253730846 64320165)) (N (L 52240007 31325522569 16807945813 15346759126024) (L 9857679021582344 48663 34022746332 24731742216) (L 7663276581 48719 212315 7663276581) (L 65368745 8742248285587624 129148 65368745)) (N (L 13766483841668 53843653 66448085 58530830) (L 16001549 23374361 206089 16377557605414) (L 62215845 120551 212339 62215845) (L 17071647 16806894187 22588444696 17071647)) (N (L 27686409350 32132402831 16271069753 29974093862) (L 25946308249 47643 199973 8174203796737060) (L 29117967 62245573 213375 29117967) (L 21998972989488 8882986311862476 27421874206 21998972989488)))) (N (N (N (L 17732043541508 50691232 33349227 34132786206) (L 47000211 59087561 13237654558650424 58488880) (L 30107057304 113363 204081 8175440747327524) (L 15183667753 29151847 77848 15183667753)) (N (L 39131781 20746823 25303962933352 33344778336) (L 8138247 6128138514200037396 128755 64077428) (L 60378758 32815693 212301 49839164) (L 32795871380 33481412297 30108860456 32795871380)) (N (L 9808654857 11618137542792714 13096848487663700 15343538936844) (L 7612489329617032 111303 13449173917031518 21512091662) (L 14103628297 130783 217441 14103628297) (L 50157211 28628555 33876408396 50157211)) (N (L 44899979 62233285 33354359 58540080) (L 19528695162892 59093717 213273 31985818672) (L 12867111 27576901 215971 12867111) (L 66945727 63298283 27688737816 66945727))) (N (N (L 75399 13578312261 34288819943 30108860456) (L 22295061 30118877384 8777846451450040 55406648) (L 30115185304 128735 209815 43540518) (L 124595 62770887 30104666136 124595)) (N (L 3936775 15833181032070 32409246441 33887942776) (L 41758343 7755433910044820 13378667733375068 8174062599686152) (L 5513169417 59095757 216399 62446652) (L 16257413673 32407669417 102472 16257413673)) (N (L 22722974341 16108059989642 64349909 15346492262414) (L 15899 108183 17557085609182 38821908) (L 14107824649 47270116444 197987 14107824649) (L 33604330650 62248651 32271032416 33604330650)) (N (L 18427023725572 31867640461 65400563 114336) (L 10069198377858062 59093705 215325 25543343164) (L 12865039 30722629 211325 12865039) (L 98881 63298277 33862776856 98881))) (N (N (L 18092549 28641168005 16524813913294 8459665042096168) (L 40184453 43603 33356411 16247778498628) (L 86693 128667 217409 24740655146) (L 47008405 8671741968485542 34131213336 47008405)) (N (L 43848327 61182663 64349875 15343269451784) (L 9857674860046344 61017 13378666925963324 22315813896) (L 14105727527 66435789 217429 14105727527) (L 50688665 33483510441 114784 50688665)) (N (L 13764332424324 14649952781 65399525 15348371317774) (L 79507 25473621 8989227831901374 43073572) (L 15967659051144 24342023425124 205711 15967659051144) (L 32801341 62772907 34154282096 32801341)) (N (L 10611334663 62758599 66973415 16385209064484) (L 7824008820896918 56988313 218399 64045172) (L 29123087 64344805 219517 29123087) (L 8740172337 34019330765 8954168252889112 8740172337))) (N (N (L 18106885 15696548434117 123505 34144844876) (L 77335 108179 129787 16386969361516) (L 20217226874374 49757 206149 51415088) (L 64320149 16267907625 33327476766 64320149)) (N (L 43855495 61190857 16808995413 29966229512) (L 20574972553 60999 34022742236 26342361096) (L 6587435529 65119 207763 6587435529) (L 65368729 8460291869348008 130174 65368729)) (N (L 3938827 62233291 64342741 29969375252) (L 19524391282700 31769177 208137 43597862) (L 62215821 124647 199029 62215821) (L 33325631 16806894181 7048439709847576 33325631)) (N (L 27690344074 8389164117101710 13237654830239832 15349988228134) (L 30241275545 63051 202021 22323153956) (L 29130255 64342725 215423 29130255) (L 21998972465200 122479 28495620126 21998972465200)))) (N (N (N (L 69253 50688160 33349223 8881051534403614) (L 7400970914441363 63292109 17144231350488 29980392496) (L 15418974878872 113355 197939 24739082276) (L 20905770115624 62771943 26883428376 20905770115624)) (N (L 51714693 54366919 12955629021876272 33881651296) (L 40185491 6128983214411523092 128747 42012680) (L 86569 47693 216397 51415100) (L 32797444244 33481412265 33866971176 32797444244)) (N (L 9293627404848132 54368971 34022484723 15346760174604) (L 7612490269928584 126681 13449173917023294 16376747580430) (L 7663276553 114335 218465 7663276553) (L 65896107 29152843 33340059726 65896107)) (N (L 53288587 53840525 31780455 58540092) (L 81439 56994505 214297 81968) (L 12867087 27576869 219513 12867087) (L 34276212383 34019333837 28494047256 34276212383))) (N (N (L 75403 11406618723912196 34288819919 33330098216) (L 22292997 32271080652 17144228196536 58552376) (L 39202081284 114331 211265 8175441015762982) (L 48588453 62770855 32252157976 48588453)) (N (L 10228231 102985 63298281 34156379256) (L 10878118077574 8600134121530516 13378667733375036 22047377416) (L 14103629349 66437853 221519 14103629349) (L 16257413657 33481411241 104524 16257413657)) (N (L 27022135941 105037 34022484693 15346760698894) (L 41760403 126663 17557085600958 25540197396) (L 31317118601 47270116440 207203 31317118601) (L 33604326554 62248619 33881651296 33604326554)) (N (L 27417449604 11759152057324614 66974455 15346766466084) (L 10069198377856014 65389273 210207 81980) (L 29123111 30722597 212349 29123111) (L 8740698681 34020383437 34131213336 8740698681))) (N (N (L 9705989 30791801541 17487022118094 8741140020903976) (L 55915157 58963 33355379 16248993536104) (L 60117669 8811378329097370 219457 44595242) (L 64317077 119401 22590017566 64317077)) (N (L 52236935 52792969 8813030826419378 15343537888264) (L 9857679021583380 45591 17419646130396 15961199501320) (L 14107824679 17347430951116 218453 14107824679) (L 65372857 33481396905 122992 65372857)) (N (L 13766479907972 11688645605233732 65399509 15349981936654) (L 79499 23374409 201987 22322110502) (L 87691 118501 216433 87691) (L 42445340733 61707947 34157427836 42445340733)) (N (L 20725263 62758543 17488097961190 58542116) (L 7824008820896910 65385113 220447 11429457447972) (L 29120039 61196997 210303 29120039) (L 21998972991544 66444005 22590017566 21998972991544))) (N (N (L 37032581 15695473642116 15195757161 30120394836) (L 8139287 109141 66975475 16799286225004) (L 44125830 24422989 214345 64022576) (L 64309909 6489131342348980264 33864349726 64309909)) (N (L 6977933276680327 61182601 16271067733 16247762769928) (L 21649238665 36375 17419646130396 25538100236) (L 14105727525 48671 211297 14105727525) (L 50161323 8742248285573288 27432884296 50161323)) (N (L 19667467 53843597 8883537143515348 16247765915668) (L 19528686249996 25473561 203021 24738033712) (L 44648588 124651 203659 44648588) (L 17062723103 16806894157 7189177199251480 17062723103)) (N (L 27690344070 59088589 13237654830231608 15972892725286) (L 30249665183 38427 207141 12666410131492) (L 17064489 60132005 217471 17064489) (L 25954185889 17075330639 30106239006 25954185889)))) (N (N (N (L 71301 100933 33349199 8954169058195486) (L 76309 63292105 17144231350456 31197024304) (L 30115185310 128733 203069 12666678566950) (L 80242194 64869095 27420301336 80242194)) (N (L 51718789 60658375 25303962933296 34150087776) (L 41759383 32939281045 129661 5851894024521736) (L 6587436581 64093 210255 60870716) (L 94777 33483510501 34135407656 94777)) (N (L 22722974343 61709003 65399539 16385202773004) (L 7612490269927560 111255 13449173914926142 37255182) (L 14107828777 115297 220075 14107828777) (L 25548117146 62773995 33876932686 25548117146)) (N (L 53302923 62233229 33353331 29980442686) (L 10069194215795726 65385173 211229 24738035768) (L 29123115 30726757 199555 29123115) (L 66944671 66444011 30104666136 66944671))) (N (N (L 19632032900 28642218693 34288293583 34135407656) (L 40184467 32271080648 17143959761080 114236) (L 39217811493 108187 213313 24739606566) (L 48588437 64868007 33325903896 48588437)) (N (L 37556871 14112033289 32408983784 34157427836) (L 78361 8599858840176788 13378667733366844 11425699351560) (L 7663276583 58043085 212309 7663276583) (L 16255308313 31332864681 105550 16255308313)) (N (L 27022144137 14649955909 66450165 15347297571854) (L 41760395 126615 17557083503806 22053675044) (L 12667110115464 59093665 209257 12667110115464) (L 33601180826 65920747 33348972656 33601180826)) (N (L 8134155 11759152057324558 65400551 29973569572) (L 5155429569463331854 59093657 213279 16793095694398) (L 16540175 26511909 213919 16540175) (L 8740698673 66446061 7895063669542936 8740698673))) (N (N (L 18094597 28642216581 17487022116046 8952246255009832) (L 55913093 109267 33355371 16386432490600) (L 84613 25475669 220481 15967641956400) (L 48581269 16270021193 80926 48581269)) (N (L 43851399 61182661 125557 15346490689544) (L 9857679021583368 61011 34022746348 35676168) (L 14103629321 49759 210267 14103629321) (L 48583321 8742248285587656 127096 48583321)) (N (L 13766483841670 11687544079550476 66448101 16385203297294) (L 16004629 31765077 206083 22322116646) (L 120491 124645 218023 120491) (L 97855 121453 21246262296 97855)) (N (L 27824823943 32132404879 127609 15347303863334) (L 7824008685366414 63069 198949 6485353923890212) (L 29130279 64346853 211867 29130279) (L 21998972991536 66443981 7892865451577374 21998972991536))) (N (N (L 39129733 15696547383940 15195755057 33878505556) (L 6565383 15725791765 66975467 61980268) (L 60379303 32815701 197963 48265272) (L 24742807700 33483510503 34132786206 24742807700)) (N (L 70153 104011 16807938645 16385201724424) (L 6484940155332744 60951 34021169372 11428945218574) (L 7661177353 115423 213345 7661177353) (L 50161307 8742248285049000 33875359816 50161307)) (N (L 40704651 31863445189 126583 58533908) (L 19528695165972 31765065 206093 41973808) (L 61953188 32542149860 213369 61953188) (L 33324575 12814822679300172 7470652178059288 33324575)) (N (L 14177456166022 59088585 6777679273082794040 58543142) (L 30249665177 63003 197927 15964957597732) (L 29647401 8601235784829092 219519 29647401) (L 25953923232 33350255 33327476766 25953923232)))))
set_option maxRecDepth 524288 in
private def p12548 : Prog := (q (q (q (packedGroup 6 0x26a4a472b78a45180caee1804a172858a9d26cca7626c46a72b386a5121cace12148632ac88611a9ca961a94a3f2a686a5180ca6e18049ab29c8601121ca3e121400726a8005074c67a074441f172865e107499319d899121ac6863ad482f1a1882d14dc53221a410b14d81091a8c67e1a8456314b8561155c52e155455f14b855d13dc68213d49a71a189a5265c686265499f1a1899d078c68a07841e71a281e507ac68a07a499b1a18999268c6862684ea324c8ea1374c8e2374419b1a2819907bc68a07b47631d889091f0c7c23c34f77244891a2238ebd2a2c66e2a248ff17088761cd8f7623f4737170864e3e2416f170835e021873605b4fef0538f551a4c66e1a44feb0ef83913f9c67a04e81d13f8c7f6214446b11a80ad3f7c10e1544fdb28683ed28ecac628e4f433d0816105bcfd605b4acb19f8eb5240caca2404f1b3c6856a1598391156c5d2156454714985453aac67a3aa4fd715f89013bcc5ce3bc49d719089d53f4c8da24449af0018a7626b4fcf18d81963d2c67a3d2455b22c85591b8c6e21af416b04e81693f2c10e06f4a8f149810e1524a6b2a38a69293caee293417319689362278971058c17215a81613f1c65a3dfc67e07d8f7d3f0c5fe17b81bd3bcc52e3bc441f14b841d1c8c52e1c84fbf2a48a2e0fd4eb32148aab2ab8aa9163c58e3ac4fbb237873e2424fb319b8fb13edc376227896e3ed89113bcc89a3bc4f5f16c8f5d156c52e19885593edc7d21f08f1d3ebc3563eb4fb328c8f593ebc2fa0fc4fab04581bd3abc67a3ab4fa714b85593e8c8c62498adb0ed8eed2afc8fa2af8ad93e7cee2287439319d83913e6cf7623e4eef19d8eed3e2c5260458f893e5c66225e448b12286293e4c3b63c0c66e18c89263c04a5f18f8a5d2afcade2af4a5f24988c614985ae21d8a5d0e4c3920744f671a18f653e3c60e18483953e2c8761524eab0748eaa0fc4f8719f8f7d3e0c4ea03d4f7f17786a13decaea0fb4a5f1528a5e29a8ade2a38abe2bc8ae623d898620e89553ddce722af4edb2318ed93dccabe23e4f0f23888e61af4a333c383f128bca3228b4f6f2be8a572ab8a553dac11621d8ed53d9c9322664f6322c866225c4f5f04581693d6c5b618d86913c0c98a3c086913d5c68a0f381e5156c12a1564f5316f872e2404eeb19d83be3ba4f4f14c86293b2c58e3cd422306f82223b24f371a283c20794ef319885592a2c6363bc49db2868a2a2bb8a8e2768a8a3cd81d1247c52e2474f4b3bc813a2a481d227aca3227a4f4718d85ba3bc816a3d0ca82272cac62724f1f23788d61af4eaf3ab81d13c2c93625c4ea72868a2a2bb8a8e2768a8a07485f21a44aeb3a98ae924fcf1e276493b24f893a1af4dd314c893a21a49e72798f0a0fb4dc314b865e156455314b8559107c41e15443e737483e63704f3f14b8551271ca8e2a2462727489c5114c62605a40b3055845216840af02b800a02c4f3b19689713afc74e3af4f3715a8691229c88e22986bd3ccc3020fc4f2f04589d714989d53cac3a63764f2720488161af4f2317a81813c6c6763c64f1f2bb8a793b2c6763b24f1b1a48a7a2bb8ecb2768aea3b24ee719d8ee53b3c64e3b34ed716c85263b54f173978f130fa8f0f2a28f0b2a38a293c1c10e0cf4f0329e8eff2bb8ae91f6c93619987da25d4efb0e98e9d3bdca7a3974ecf0ee8ecd3bcc5ba1a44eef2628aea2bb8a1a0fa4eeb1ff898d3b9c6323a78eda2b685662b78a7e1a44ee32b78ad9298cac62984edf14985a61528e763974edb19d89263a7898a2b68ade2bc4ed7152816a3b4ca5e2b789c53b3c6762498e9e2b68ade2778af23b2c1d215f89893b1c9422368ec31a183c626649d71528a622b189d606f4e6b39a8ad93afc8da1a1873e1af893e20489953aeca8e27949d32b789d13adc65a1a84eb316789112b2ca8a2a38ac93abc3ea3aac9da3a9caee2864ea31a188da2664e9f249895d088caee273403700d82211c8c65e10785551c7c7221c785a12a9c6e61dc4a371c48a09284caa6284491f1948559135ca7628d44c313084d618a46db1b6821d243c90e162891d3a6c1aa069801d282c06e09144d3069839512fc4d212f862925fcace282496f25b860e25f4e971c2877127fcace27f4e932a887bd13cc07213c871611547971fc87931e4879618a4e8f01486fa10e4e8b01486fa10f49bf29d89bd27dcaba27d40fb2bb89d903dc0f600480f93a1c3560d68bb13a0c8661b988b91dfc71a1e388311dec77e1aa877939fc67e14b85c61684d57099824e355494b19f85da1a849471e988251e8c94a25186bd067c19a07b819e007479f1e8879e18a45e7179818539ec5e60624e7729f8e732b78a5d39bc9d239acade29f44af12084ad15cc57e15c898920bc942267482b20b86b220a46272768aee2704393262818f2798a8e2bf417f063858e05f438f0e486260e3419b054819a07b4e671f287e61af4e631f387ea1af41e706881e5397c66e169862e1a44e5b01180d9) (packedGroup 6 0x18589520868d3d000c00206c8cbd086c2b20e740571a0868a03d805500cc30a20d882a35086821a1803105eccda0b68ce5015c00203482ba00a80220f586821a1805605e8d4220a907a20d909a41b89f2280830a344417b01582e634440570f58c96328906e27c8a021a086860c2883620a8cae00cc802086402b008800203482260b083620ae82360b28cb200a82e6350402b02d8cea41b89fa26c89be00a868219f8d0600c82a631d805602280d6116849a0b1403306c8cc632d817a00c42cb35780c610f829d0b1c85a144421f30783be2fa40ff0fe8cd500cc67e1a28205008c03203f800203482ba0878cc60de8cce00882d20b78cd233081c63244237215907a0a8402300882e20bd40230088d09086c7fe30840ff186861603f854e0e640ff03f80320de821a087c67e1a2820d086ccca33183de333403318686161a1868a00c40ff0898c11016c9263c640330f48395008c2e60b68caa3578cf5000cd120878002427802208689ee27f909200c86821a180fe1e9907a20c870233f805a08d40ff0878d41000c21e344909200080330af80321a0868603f877e0b28c9e0b18c990b2c2ca33b40ff34082ca32b40331a0868a03d40030878d1200082b63238c661a086861a2877e32282d632180c603f40030878d1242790921a0867e0b080c200c89ee27c89fe25f8a020008c7e34d843e32b82de34886ca0c288362108d2e11e851d1b2c6861a283d60f4400303086821a2907a0008c720b580f631a40031e986821a188321c0907a10f8cfe0b582d232a837a3298236000830d10fc6821a280ff01780fd087c83e344403300d821a08786da00c86ca1b4843d20fc6821a282e603d8cb11cec83e1c1873910fc43e34a454f1a1868a0f442f70bb8cf235782f6328443f31e8cba34e8d26153843d215c6821a1885620a509f4248ce941ec6821a19079426ccda0b58cdd41ec7a641e470b1a086861e9870a20c5097065863606e50930898b4141ec71a20c4cef0b58ced41bc02a0864d5f1a0868a031806e03f417705d810111cc5ce198889a3cf443f11c86ea010843d354c06e41f443b01086ea11c8439353c36610046f716d869a41e8a850a1c6f21bd896d09bc26e09e82660a48d4d09bc26e0a1825a357481b41b8f6623888e622b8e6225b426f09b8d51145c81a145506f3d989322678f0e1e387a641b8975423c00e0068131422c00a0058131421cf8e25d4a0b0d88401240c1fe2b2426f09b8de917cc5b61cc89021a441c71c68a0906dc1b617c81c5420c0c2036507f09188e61c689a541ecaaa213507718c8691136c5f61365073068820541bc60e18483991c8c5ca1c84db30b58db1011c04601285553b0c9423b0506b0f081a20e541eb06881e9419c3c21014ecf18b8ecd418c13a2a7505f00e80d9137c48213741530558151056c7de0b0410304081593f9c7de0af445304e84523f9447717b8691119c47611985a12f7c5a616c85aa2f7505b2318b75415c41215150532318c4d12bc41212b46a317586a11f0c99a26788e21f08f26413c8ae25b504b0f08401411c1162a750433af890d40fc7120914ea70ef8ea540ec9d206f5037031801d40cc89e2434a3f1ec89ad073c0ea07348fb16781ed135c8c623e441b28f84d61064e372508395365c35e1cc8905296c27638c482338d853e365481f208881e1af49eb1bc8439138c99626687f60eb89ea1384a4b06581d112bc63a12b8a4a15049eb29689ea0754e6f39b869140bc9c61a447c31f487c140ac59e0604e931a98e913ddc8da3dd493f24f8691409c8da26546fb1be84413a0c33e3a08349062c14e0624abb1718ab9408c0660a8501f103886e3cf4f9b3e685493dbc4da3db8671406c7660dc890d405c76a1d68439404c93625a500324988c6400500f0f38a55402c8aa0dc8911295c94226649e329589e12a3c86e2a3500715f88f9400c7fa19c41633b48161262c5fe2624fff2498ffb23186713fdc03e02946b71ad88b93f7c8c6262479f21b8fdd13bc79e13b84953fcc8c63c04fd712386293e2c3be3f34f7306881ed39dc62e21d8e5e39d8541299c6361a4819629e80fa0734a4b2928a65054c1520074f5b2318f4724989893cbc6f610e4efb16c887618f854a3b58e7215f8f713b7c62e21d8ecf1a48e761524eb71e7882526bc9ae28f4ea73f98eba2bf8d571ff89912bbc6ea10e4adf2728a6e1708fd63d74ad324c89952b3c4821364ac73cf855204b84392b0c0d600189b92aec6521a84ab310a8f3d2abc10e1574a9f19b8f452a6c66e3a94a971908f2d276c66e276419f1a2819d29dc62e3b746df0e98ecd00dc6de00d4a731938ef9263c66e3d640b31a280b119ec26235541d719e81d51a6c66e1a6454b1498549150c526150469719b8695262c67626241df19e81dd073c67a07341db19e81d9261c676263467319d8985138c67213844db19c84d9137c67213740072ae800527ccad227c4a4b2ab8a4929bcac62b048632b7886126acade)) (q (packedGroup 6 0x1618376246486708f824221942eb3958e2a0ba8e2118fc63e21d8ed9332c3be3ba818e292409f0278e7900dc352045808600d46933d08691331cf122a240bf02f80d9330c57e3ab42a30f18819019c2d60a8806641f47c73a687c51f4c7d24134a4f19987ee40444f317a88da053868a07d8f86181860e18485a240984f207849672938efe2594cbf0aa801d32ec5ea3ed4cb71f7845932cc8c632749fb16d8ff1047c11e0fb48870ed892618c85ba0bc86923c08a7a29f88d22338efe3b88986258895e20186ce27e8885279c3b206583a62794caf07d8fed2bbcfd61af40330d68031276c8da403498b23689951c0c3763c8447728684762768efe15989890f8c7fe2a642f3231835a3bb42db19687de09dc93625d42570ee8a9a3f641632bb83de0f88dcd03cc0f23718db236240f303c82e60bc8da903ccd820b68d7d028c01200380a1008c026008808900dc1621c0401b09582763854017005801a03c4023008803523ec0ca23e4cab41f8d5205581ed329c5d23e94b930438b91259c96619c491317a8911099cdfa381826637b4ca324c8f39327c3b635549972508995114c11611441db0ee8efe03e81d92acc8a21738ab1150c5a6150470316a8701144c6321444c9b0ef87fe32645730ee8c41076c1d607685fe15c4c9b29e8a9b03e8efe261899217f843d11dc3ba2868a2a2a68efe271847615c4c970d38915324c8de2464c8f2498961220c9fa2204c8b1738dc11d4c36a10045e70db85e51d0c7521d049b30ec8fad1d0c7421af497b04e89b11bec6fa29e46831fb897918bce6a258454318b8541179c09e179448b1a0848910bc42e1554c870ef8d55320c0ae1de826d31fc3ae2824c7b0d785f131dc87623d4c731af87a23d34c6f18d8e6e4254a030db8a01152c116152456315485621728e8d126c49a26644431bc844131acda60938db5319c3b22794c5327683ed309c5563cb8551047d02e28a410b0478109308cfca1544b9321b891d2e1c11a26b43e30f683e236f4aef0f78dd52bac8b23e54acf0ec8f3123cc13a23c4ab718389992a5c3be0754a5f265854e3c946ef1bc86ee3cf47231c883361074a3718c8f49284c05e0074a0704e8bd5069cb922df84122e1410b0698109280c096049817d27fc30231449fb1a98ab5256cf2a2dc456b2568bd50fac56a0fa495b0ec8fcd011c04603644ab12a895a25549e727981d127cc3b203a830213b49ef0c08b1926fc5b641d442b10a82f526cc3b20c08ea915ac56a3ab49a70ec81d517dc64625885f612a49073728d4a09d8da515aca2215a89a515dc72e16f8a6e24185763d448f306583b207447ab0c183f518ec35617c446316f863a104854223c8461125c7aa12549a729b9005247c5c6247496715d8acd241ca6e28e89064078461256c40e21b82f5254c3ba313493b0be83023094903089815922ec34a1bb83e5219c8e626948631cb8851137c0ea13741df03a81de27884dd1acc6aa1ac485f0a78a360a9485716b8f991becefe264405301486f9210c4120218d750a1c28610d447b11e87791c7c2260d2409314880920a9407708e823e01d871d20fc37a0af483308982c1200c46e2bb47f30ae87a71e687f11acc6b21fc45970a885960a946bb1e986af1ab86ba1fc47c70aa83991e9c6ee22e452314882a51e0c7c61af471b0b58226148d02202945171ba851621744f70f18401127cee239c864616b8876150849e1c6444b13d844a148449f1278955165c06609140330c088c61ff83b600c44df20084dd160cf9e0fb414b1ee8249042c3120528109060c58216581811dfc58a40a471b149863a26a470b2dc8f5a2dd470318e90551b7c5c236542d70d882d51b4c5a639d46cb173900914ac52a218467b06586dd05dc06205d461b1768fd1185c67629741f305381f10a6c5c60a645df177890117bc9363d8454f0c58dd1147c64e3da451324983ba3c644ef27981d507cc1f23cd449b23988e224e8f2626740cb18a80ca13b43e70d2833e21988b90f7c3e60f683de36e445b227896d0bdc5c61948f3d09bc26e0bd867a37c8276358443f15f81d10c9c38618a430b1f7896d0bdc26e35a8dfe0958e110b5c2260a942cb22785ea0dd8fd10b1c2260d0429b19485550a4c5b22a5424b25685ee259417b16d8edd03fc196016405714d86bd00cc3f22ba899100ac29a00a402326c89f9000c002015831a1a1868a008861a1858395008c0fe0f4400334480020088032092824e05e424b0008d1233f8033092823e08e87120198032338829231b4033092827a09d8031090c71a08f406f01b823908dc7821ef40ab00f80a9086c06608e4057000824a3448d1a0a2828e0978c8234c802a33f40333208066090871234c402b0198712090402300a82be1c2907a008402b1a08686215877e008c02200a8cda09e8cf900ac2660938ce1008ccde343825a33c4003008802a0f586821a18d1e0008a122818032344400300880560f580020c9833a35183aa015861a) (packedGroup 6 0x9ac5e22f788da295848215383ae410834e11484ea0e98a0609a8be113acf162f3445703988da403848211584670e98c01115c8da4038a560eb84560d38465120c8da22787d209e44673c58bf9115c98a205881211588a62434457236898a20588121d388a609e40e72da80e61158466236899617a8376246872a186888e13a82ca12081962dc83a620784f327c8b5d139c7ae286448323689961fd8cfe0eb8b3a0e983020fb8eb2289446717a88da1a1814e13c8f7e18185a21198585115cb6a2d980e627682ca2cb88fa2dc43db1ca88510e7c72a23683020fb83ae3f889a1040c3a631240e703981022c6810217683d6276820221a8ab625283ae183865640987f627b8b220e983ee1208b0d040c3d6276820225286121838606045853a364902617688da1a1908a04085a21c584e61158946119839e0c78919039cb0603989da0f68b2d039c63227683d603940cb19a80c90f6c13a0658fce0f68a89077c0ea07748530c08851120c7ba2878a263b88aaa052848221245330c087ba14c49630ec89d2287896103bc0ee007455708585550bcc3b624983a60bc41eb0f381e912ac1a224d865a19f83ce3d984aa20b859223984fa3ad49e304e84df0c089e5073c4de27881cd296c7660898595290d0820af4a3f1468d0d25cc31a0af451b0028ced112c44a146462327e82e23ff460b182862225c4a2b0658ea5286c22634445670ed8565025c08e0258cbd264cc421448c3d25ac8fa2da49670dd85ea3dd49631e783ed24fc20e37642ef2498f4619c82ee0b88e1523ec3b20c08c5103fc63603f47a71ed8a3d1e6c4ca0b043e30ef83e1155c5563d5469325084a9191c3c628244ab068868a0f3900e1e6882d120c86e1ca8495095c7fe0c08255104c4122ed433b0b082ba1bb87a50a2c28e04c427f3a38339084c7fa24986461ee84822598a422b584a9039c212372402b00a80e509cc5ba1a4425324d82523c2425f24d839d094c6120e7402b097827200a825238c824e38742530948d21097ce0a380828a0978d5a00a8df509cc27e35c827235b427f09f8a59134c312134488b0da9031138c19604e84e233a483b31a8dc91adc6aa1ad47733b183c61dc8e9623989a11bdc7f61bd468319986811fbcbee0ef8c2d104cbba1048bbd1b3c3660d880ad15bc6ce3a4443f0ee8f4623388d215b892619d864e065867a10f85be2778ee226a88221e186ce1288e9110fc19610f479f0c08b69126c94212643a325083a1159c3ee2868a2a3bf89c6159410704183411b9c6e63a183522f4479b16488f91d8c36e33845e317888da1d8470307d814e1c046eb0f3893d08dc83a08d46e73048e8630645372228535010c7ee01040570de80551b8c65e122469b22d8551160c6ea1b98f3d14cc58225844eb23685da18686e624641c70718e21110c64e248860e2748ee206f879e257443f0ee843e3d1438b14c879a1b8432713a8945010c042110416f29b89ca05b41330e28325041c10604c46330c08b9518bc69a18c862d24fc1a238d44770ee8475220c5a626448231938d291cfc5b225a454b07e873d125c8da31d442f16c85490a3c0ce12542831978ab109ec9422974093002809109ac63624f4267197842d096c82238e40e709680e6099825e09a8dfd096c25a09e82720a08e11096cdee37a828e37c40e7093825a22040b702d80e62b04af7089836e0a7402f31b802e15149a703a89a5294c2263a0480f04e8cc9063cd0a063880d0bdc29a0cd82f5155c59e40344db2948af6136433b3cf833a15549930458ecd203c80e0ed899107acd0607a424b0e988760924abf2318abe29c463f0ed863d075c1960754d0b03a8a950f6ca7e27490460f68d0934ac3a632341cf04e81960734d0b18d8fa917cc35e17c493f24f8a491eac3521ea45d322a85d234240ff0ef80fd349c93642147831f5878131dc5da24245f318d85f215f8a9d16ac5aa1cb8c75159d0761598f45348c2723854d0f0a7903e0a948030c0880112fc93612f497b0d6819625e44db11187fa1368ff9220c25238b46d71b58881342c12a1574cf73428ef52b2c12a33d48033de89851ddc35a343473f3b28ac911bc91e0bd86ea013880211b850a1dd4627237873e24644e31898f5d077c1de15e84e109ece1a09e8e0d114c19616c8451347c2022ae4d1b14f8de1344c0d20b04d0f0458ef9314c1960e986363144d0b0ee8a99341c216083814e3dc496b045854512fc66214b8ef2226847225a804e12f89e9340c3ba3f346fb1be8a8933fc8da2954cd719485c622a82f63358ac50e4c13a06583ba0e447f31fc82c1152c6421524cfb0e983f533dc8aa3224cf300e80a633bc0120364ceb190811606e45130658511061c5ea0dd8185339c8be24449cf19987ee09d45bf06583ba0e981c227380fa3bf8a4a15f8f4512bc5be21d84ad338c0960614cdf22a8ca5336c98e0d58fbd019c2260194cd71ba89092adc8da2ad8949334c1a225083ce0e64ccf2318991161c59a))) (q (q (packedGroup 6 0x13282f5052ce3e0b0832e0cc891d007c14a136401719483d608086920f381a2250865214b801e1228015052c652171857501cc65214b867e18a828e0e6401f19f865214b81a2250862a12384920f385c604081520078f7201c8e7e3c388b610a412f160876d040c12e09940e70e9864e06583ba19e892621b891e043822102dc30219385320fb85fe28789d23b881be2e4814902acb6e013c0aa02d804e1948cdd013c0aa02d804e0f58d1d02dc0362d840ab02a8cb602a804e00d80b60398102056818a3bc810e156819a2da83ba06586363c6892234084763bc812e15685ce11c866222786822ba89ea1bb87ce2ec83163988f1e0c1874632583f1066cc1e2f68352418418b15686322da8bae2fa8a8a0c1835228c415b0dc8ef204b85ce11c8662227901215187ce1bb90161b5410302d80e62fd8b6a15c86361a58a7a03e8efe2928c4215f8c85039c9323d882ca3a883ae02d8bf63f38bc902dc0b630e8bfa254855a039815a2f3819604e893a3aa40e72fe80e60dc83d6156820a0f483dd039c25631340b724c8f6230e40ab01383d6083803602d81ee03983a6062846602a8101062c0e60e981da2d8819a2f9818a31841db303819a30240e70768b2e2d880e62608281076cb622dd819b22a88da0a4827902dc04e0f5820e00d81da26080b6078819902dc0b609783a60398c49097c3d624f40b72d880b62fe41db01383d6083803607681ef2d881e30dd85ea22a812a2b285d205f877e07b41db07681e20e9856a31241e3078819628189fe31941e325a81e1076c04e00d8b62076825e2cf429317388a21d38909061c37622a81850a0c2820a488be1b281590a4c9520658cc20a0415b0568bcd0a0cc4a3138bce2498391075ce9a00782aa0e8418b3408c5d02dcc022eb8b6a18d83a622a85ce2a28a7e27480b62a48a2e3b88a4616e800206287aa2fa86ca23788d60758bf1097cc0222a825e0d38bae2a28a9228b879e33e425f17388da2458bae2da83a62a28a862aa8a9228b839d078cc4a2da89e22f341871638185076c04e2fe419b30e89922fd404f013817200d804e2dc8b6207881da0e9892609740170058199097c50e14285da22a901a3358fba22f846e243834e2b641db07681e1013c036097804e2d8425f00d8b62097814e061425f2dc81e200d8b660e988862c1418722a812a17483762b2818610e890d07bc43a24541e32768b75075c52e0a0865e1e88aed06ec52e17e847e1108629048c42615740b71848192308404f22680b6107804d033c52e1bb8795013c68a19881a214b893618a8ef211c804e22685ce0c5901204889ea1e486ee3c786be02c87460078916033831e09741b70e98149062c3a61ee862e17d8fc21038aad056c352305411f108855d02ec7ba21340b71a281a212f405f1f7814e04281a2089805e0af815a07b82aa217803a284405f08981b900dcb6e00d866a01782e602d8b2e32e8456142850e32e8b720ee81960dd864214e867a21b890e244874e22f84363d18e4a2bc853e40e40b719a82e6017803632e845606283ba20d864202d811e32e8c4902dc3ba0658676190852619e892621f85be10f8af22bf89d23b889aa3ae81be32380ba1e181d6046811212887be02d84862a8418b32e84660ed8cba30083762fe85a63b98f0221b8ce5058c20e05840e714480ab3408bd5017c2e600d8cba00d82e6039814e07d8f7e18481e214385ea0dd8702189818a0178a5a02a40e700d82e60398b762d985a63978a7e3b88b720e98a7221b81b62d082fa15941b70dd85ea1d9891622f8f9100dc1b605c8b06039803621b842e2988ae22dd8a722dc40370b981b6142850e0b9901a2d68b5600d8b4106dc1b632d82e506dc2e60398b722dd83a60a48b0621c89260e98836190811616c8b6641d8a7a29f8efe2748e723b881b61cf882212983b63c08986234880615b42e70f681720b943db0f68b6914dc3b230143db2d98e5e2a18aaa29e8efe14d83760b9889e17a866a1ff8c9e22f83da24545470c5889e19990121f98e661f28f1e1d2891514dc0e62dd8b060b9894e19081160ed87fe2d98e5e1be8a7a23488ce3bf898624b85450c5c936235831614d471708982c62a3833d1b5cf1e245466b0398b75151ce5e29f8e7216985450b9c0e60b98b71151ca761b585450b9cb6a0e9861a2dd42570958b69076c3a6249866a2da411f1698cf6397811e29e82e607646330ed8c05186c7fe0ed89262004293190861a0a48ae617f86310a4c6420a4861a2f58bda2b98e9d19ac7fe0ed880118cc95e31288822f5461b2718a6a397842e2f341df26683ae07741bb0b082be034837a3c181b9153c89215344eb1aa875616541270498761039c0e62db448340384ea120460f25087c1178c2163d545871908f5e3b4873d13ac8e625144972b487ce3c344830f3882d09ad00e0f3859e3dc40e709a896603944570e98b7109ac0e609a898a204881622984961538ebd09ac0e6115826a262881220588a5) (packedGroup 6 0x4585f2307400b2da8b7200280820bf807e2d3408324980822a28a7a3bf82fe1ff898631f8b41020c2fe01f8b01002c00a2da407f0f08a09002cb722c18a8a29e8efe0028b761ff8ffe2db400b2dd8a8a29e8efe24987fe19c857e23388d22a28a862aa80ba2a089ca29f8e7202985ba0da8b5a00281662a7807e02a8b4202080860a58b56212841e1ed87b22d8841a02d40ab0f08226343885e02a40c301b823a02ac1563dc40a721b88aa2208b61027c23e00a408b3268e5d01cd036067406b1728121018c5ca047405f3648d1a3794057029806201a8e7d013c5c609f403b20588123c3805612640270a9803a14840230988df5002c10e0458c8a2d840070178026035804e2da830202a800a0d680722a48a2e0fc83ae0228a7e39c8a8218d815e00183d60278b6241181162b780b604d813e09c85f21cb85e20828bea0898022367409f2da89322ba87ae1fa87ce3c386f6268408b002897a02a404f24c800a0c28f6221b804e2d8402701780d601c8a7a3bf80aa0098b6a32c8b75009c936002807229f8e722a0863602a835a05780060f587de2ba8b624118116013887a2b780b604d857e04f8272117802602283ae0ed853608581e5022c0722a48a2e00280aa0d680e63eb808a26d8a161ce86fa2dd409708980c1023c22a13a405f017800a05780060f580d601c8a7a03e808e0e988f21558c01023c0d601c8a9228b800a02a835a0fd8cc60eb805e05780060f582de0b48942023820a3618d5236b408f25081a232a821636b405f115800a02a835a01780723318a9228b83f60b882de0b48e560718d8d017c00600280aa0d68c4e3e88c49002c0ea2c1805e1568b62035809602a819618d807229e80fa2da8a9228b8ace031836e0ec81d215e81362698a8228e8a7e39c85b600280060f587160db820e2d78a02027808e2d584622d640eb03180960178b060db80d601c8a7e274800a00183d608989023f980d2425810e0cf837a05840c703580722a48a2e02580aa26c8b41025c00a2cb408f29380960ca8e9a023817d025c9361998a4e122832a060405f00280060f5820e256400b2c1800a03583b602a80960d5834e01c8a7e2748a7a3bf863627e8fde17f80aa2318c9e2dc8b6a0178b41025c0c602a80722a08a6e16d84d621b88c62a48a2e29f89d229e8efe18d83b63278fae1888cce3f782ce17f80ea2d0836e02540eb2d2836e0b18e420de8e25031c3b603940970178b69002c0d62c18b7600283d600181ea02a863640388be2da863a33480c62d0400b0f3860e11589420f381a232a810a0028b422bd809633440c703182ae25083ce042814e267900e16288e604980ee20940d70018b65002c2fa04a400700180aa00280d6231819632783021ff818e2be8aaa2d7886213f8b5500cc6421928c31001c0d6001893600281961968b76328897622b854e24d89ce1f38b5a1258f0e20781de2d7400b0028b2e0018fc602a80d600c8b05035cb6a0b68005030c1061c7404f190819a02a401f3988275002c00a06e8b75002c0060b68006062864202a801e0028116064886e3288b75007c35a002cbda12a8bad001cb7200183a600280aa18f8b61001cb7206f818a001801e02a819621d83a60ec83ea0d585ae275810e2da8b420c084de0fb813615f8a221798a6e16a8b55007c1ca0e9850203d8b5e03a8d8d001c1be06283a602a85ae0658876275811204686420ec801e2588b6a07084de0c081460fb84ee28780de3b8800606d89ba035401f013819602a88760e983b20fa814a03086421408bc626989de2748ee207084e600741bf2dd818a0308b0606eccae2cb419b045835a064ced615f8855062cb62002c5ee002415b1b08235052c3d61b9412b33680a9039cfb202a40c31dd80a902dc6421cf407326380a9013c8ee01340670d8806500dc3621c6401f0928035002c00a2ae401719485c60b082be0308045002cb7200581f600280b5005cb722c180160bc80a9005cb76002cb72005801e1948ca622d8896171850a143812a3098f2601c83a614b800a140850a19f828a26588e609182e9007c016140850a0f5801e347407317186521a68499005cb6a2dc807200581f602dcb2e0398b7501ccb7200583a607d814a01c80b62d6414b00589420e981f6194867e14b84fa04a829a12c862a06484f22cb40730ec8b2d007c1a225083ce01c401702a80160078b222e880322ea401f0f5801608080aa0e9814a05684fe0e9867e1718652068801e033818a1868b25062c3a619485c602a835a170818a2af886e2b185823948e4e1ee872e2de414b0e9801602a815a0f580aa0058202007867e171865206880ce0528032062c3a630d87ba394414b2c38b120848b25007c0aa14184fa0528b222e88b8e2ea8b7e0d6801d052c0aa0e9814a056cb1a2e9835a3e8414b02a850617184fa0e981a2194867e0528b122c98b0a1fe88c624990021118f6e06e8af1052c3a602a835a05284c60bd8e3d052c0aa0d683a60528e3e)) (q (packedGroup 6 0xb6854a0a8865a3c2886e09d89ce24d838e0e5801e0ad861e006821e3918d9a06c8d79006c4062d8801a1a78075006cc8200684fe113882a11e872622f803200e80222c7403b21581162c1400b0d9801224d82a20d8834e00e800a22c832241a8061002c03a0d9801224d82a20d8834e00283c23d88061002c01224d868200e83660a88362010800a2d140430d9894e0d383d6081821e3778dd601883aa1988a0e27d86da368832e158403b0d8803a0cc80420fe883a0868905010c03a0c880120d989360e59072101403b00489360d886820c2860a00e824201b844900ec012010896e0fe803a0c68839010c01224d8f62004893601a81a20e5831a0c7836203083662d8830a25b8042002807d008cb9e2cd8b8a0738b81006c086012801a0084043012804209640632d8802e2fb8bc21fb845100ec2520ac8839004c01200e81fa41940130da8011017c4520188b75004c3622d0801200e805e07f83620fe867e01e8b6214b85c602d8076142850e00580ae216826d01ec07a00e8012142834e02040870128d5a0938d65020cb2e143853a04e8586069851e2db407b00e805e07f8b05012cd6e0068e01004c05e00e81fe0128b62004834e01e8b05012c3fa00e867e17186520bd80b6020804a00581aa0334083131879901ec11616c807a05a89c23bf80662db407b0208b31004c03a01781fe0d883fa0d38942295899e219801223988e201e8502142849a204878208c82c200580d24178b620218bb21388be9021c26e1d080861388b2d021cb122c38b222c784ae2c2407b01783fa00e81fe0d88b42295894226788e6021859a16784d22198f8213f80ae1de807a09b831a08b81d5021c946209838e1e38971017c36a00e83621018aba2d880860cb8332025850e01740972ae8b62025805f3a2805d025c3c619f84fe1a885d603d882a181807603c40870d9803a10183620d380862ae8b620eb89062c084522ca40870d9803a2ae83c619f83621b380a214385061a885d641786060ae82c211a837a1ab86b21ae834623a817616840832cf8b3a1858b3501fc2fe2e540672dd870a018c3be2cb403b2d980a600e8366019836a01840670d9803a01f8c5e3008f8a019407f0168b2d018cbfa313806604e8c4a065892631190523fa403b0d883c62508ec600e801202181a21ba80b232a83220c7831a01f8082018809502dc32e0cc831a3e3855101fc03a3b1807d02cc0a630a407f00b8c45004c01200387c500ec3c625086860d3807e2d8808607c81a21ba8cd20c8831a2678a5609a859222f80ca02c803a1f882c202d872a00b8b1623f8b9902dc4ca1bf40b302183c62958942267826a2398326334406b0d9806901fc3c602186ea0c8831e0c68a56162855e0208cd20aa8942068848201f8049025c26e1b385ca1c8804a15740870d98095018cec60f180621de40672f380662f540470118339012c08610c804a1fc408703680861bc87f102ac0be033405b019836613d819602a83ae01640ab3538065022c0fe316405b18d805a2dd406702280a61a38066025c3c601a408b06580a61a38a360eb806b0818405018c5ca0da83621dc86aa16080620c78f8d018c7722a98061019c0fe2f6402f02c8b62022836613d8b6201980ba0398b763978a8229b8a7e39c8a7a03e8196169863601a8b721f68b5a02a83be2a58f1a2a68a4a03880de24b892a2028142025802e26b408b02e8e5e29f8e7202282a20318b6d022cb763e28b05019c08a2dd83c60228b6202c80ba3978b760a889420398a862aa8a8229b80d60d985a62da8b7221d817a043811a04480b62d08a5201940b71cc80b623d40e702c8b6d035ce5e29f8e722db8b760a880c72c187362dc408b2da8b6202280b902dc8be15f88ca23089a229987f60bf80e203787a621240b302d8ec62dd80ba0ef80fe02c8cba2dc40b73b18b6202e8e5e29e80b62dd40bb0298b2d02dc3e22da406b2318ee23bf85a6149863619b887605e8ffe1b489263a788f604487061b1860201a878a2a8897e1a9830e14a40b33f38b0502ac41621e8541029c00601c8b51025c1122e1408729082c101cc1f201c407f14b86e101cc00a0018b51002c00a01c87de0c283c2349832210040732dc83c22828b06002868e01c89be29f8e721cd8b6201f8b76020c3c225086ea33484f63b0882e0c8831e162803a370855e1f58062145407f01c83c203089be29e8efe23182ed01cc3c21d48b6d01ac9be2a08a6e29f8ee216d863619b887605e895623d81ae1278159002c00a2da404f3fd8d0d002c00a01383ca282404f0028b060f2881a0138b6e33486ea0aa83122a28a8229b8a7e39c86362d08b7231e85f205b86de1cd88be0438b5621b8b62172806a14b80b20548071013c3ca33f403f194804d002cb6a0028b0601f808217b803d020ca8a29e8efe2318d5631f808101fcb762a28a862aa8b6e1ff888a116872a1eb884500fcb62220807e21b8362025871e00f80a9020c6362318c7a2d0407f) (q (packedGroup 4 0xf9400f0078226002801600985c6194800e00d812e1c38712015829d009c01e089800a00e82d602480263fd88ba20c403b0898a5200cd08a0134017007822617580320038506194867e00580aa0ce40330078226002850600c8226294875e4238e5a1fc40330b5809a16586aa1ad81060f9402b33c8a3d004c00a00081fe10240032d9802a007800a00b80a614b8002089818622a82060b1901a0d283fe0de837e0e080120ae84c214686b234385961da8ff500ac02a00e803e2d983ae016803227e8b3d00fca0a007403b191801d00ac00a412401f0078b41008c00a100401f006802207e81fe002802a3b185da2c1801e142850e18980ae027803e0148b622d688422d5402b006802200281fa07f84f62c1803a19f8b2e0108d160178b62171850a01d850e00f8029010c35e2db403b07f81fa007c01e2c1402300e8b660068022081818600b4023008803b01c8b65008cb6600880322638a7a3bf806500ccbfe0228c55008c00a13d401f2dc8b762498b6a2038b2d006c00a102401320f8341003c22e00385c61948102011400b0da8366000801224d83620d3800a19689ce3c28f6222483360c883322d8801a0fe86a21b382862418de23648116104401b) (packedGroup 3 0x18b52000800e05c8009003c012002801a07e8b2d002c00a0298b65002c00a00340130028b6e00082a200482da2da8b062dd905a28a4013072800f0818019002c00a00085de2d9400b000855a00b40032dc8002007800a003840a17681fe10082260088a5a1768022165876a004802a00540131768012008c74a3244017165875a1fc4013195867e165875a00482c20ae838a12d8131004c65619f84ce12e82be0ab838631c400f0028002007867e00482260038022023850e005852e194850a140802a0a282b9005c032)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12548 : (runProg 6 (evenMask 217) (s12548,get4 s12548 0) p12548).2 = 0 := by rfl
set_option maxRecDepth 524288 in
private def s34443 : Store4 := (N (N (N (N (N (L 3589 202041 3589 3589) (L 14103629321 22588444696 14103629321 14103629321) (L 31863442061 32267886676 31863442061 31863442061) (L 62248651 64077428 62248651 62248651)) (N (L 22722974343 207209 22722974343 22722974343) (L 10633247847369742 14591099686940 10633247847369742 10633247847369742) (L 48711 29972566024 48711 48711) (L 15195757105 26343409676 15195757105 15195757105)) (N (L 7400970914441363 27691621404 7400970914441363 7400970914441363) (L 17205419926698 8737290388000798 17205419926698 17205419926698) (L 113245 14524544479252 113245 113245) (L 13237654827085880 25543343152 13237654827085880 13237654827085880)) (N (L 9998691925764108 66668158 9998691925764108 9998691925764108) (L 30791799493 8951009304419368 30791799493 30791799493) (L 30722629 28368203824 30722629 30722629) (L 206083 6697697377021990 206083 206083))) (N (N (L 83603 204101 83603 83603) (L 31317118601 32252157976 31317118601 31317118601) (L 54368969 8458018995867712 54368969 54368969) (L 34020383467 16239307053064 34020383467 34020383467)) (N (L 37558923 199029 37558923 37558923) (L 64320179 62971932 64320179 64320179) (L 102039 16383591111688 102039 102039) (L 64349875 13488094208014 64349875 64349875)) (N (L 28628560517 14590448019486 28628560517 28628560517) (L 66419373 33327476766 66419373 66419373) (L 66435789 28368257080 66435789 66435789) (L 33355379 16243071440956 33355379 33355379)) (N (L 30241275545 17343530989632 30241275545 30241275545) (L 8106588688450694 54089806 8106588688450694 8106588688450694) (L 31252071 16246163167282 31252071 31252071) (L 197903 15967641956400 197903 197903))) (N (N (L 51712645 216399 51712645 51712645) (L 25412589221 8950594840072216 25412589221 25412589221) (L 63292105 8951424842508352 63292105 63292105) (L 8882986311862444 15961199501320 8882986311862444 8882986311862444)) (N (L 73231 201607 73231 73231) (L 16792833582244 16519547359260 16792833582244 16792833582244) (L 65385173 16246153205772 65385173 65385173) (L 66448115 42018836 66448115 66448115)) (N (L 78361 33331146819 78361 78361) (L 8740698681 8459663699918878 8740698681 8740698681) (L 59093665 15346766466084 59093665 59093665) (L 13378667733375068 5992772710976548 13378667733375068 13378667733375068)) (N (L 91811 17345805088852 91811 91811) (L 61182601 16522784333920 61182601 61182601) (L 16267907625 16383604743228 16267907625 16267907625) (L 217373 64022576 217373 217373))) (N (N (L 52236935 211297 52236935 52236935) (L 29123115 8953893374980120 29123115 29123115) (L 29719112389 8741145926484052 29719112389 29719112389) (L 29150799 10189285632012 29150799 29150799)) (N (L 42278537 39880216 42278537 42278537) (L 65368745 17345794844700 65368745 65368745) (L 63003 14525079779342 63003 63003) (L 33353331 43073572 33353331 33353331)) (N (L 79387 58803808 79387 79387) (L 25953923232 33866971176 25953923232 25953923232) (L 124647 14523743888422 124647 124647) (L 13449173917031518 25275955236 13449173917031518 13449173917031518)) (N (L 31048683143 14176633763864 31048683143 31048683143) (L 14649952781 33338486856 14649952781 14649952781) (L 33483510441 55412804 33483510441 33483510441) (L 197931 31188373566 197931 197931)))) (N (N (N (L 9739 205117 9739 9739) (L 7661177353 8737289582694424 7661177353 7661177353) (L 14918915599 32271032416 14918915599 14918915599) (L 62772907 5780013451320328 62772907 62772907)) (N (L 52761221 200045 52761221 52761221) (L 15183667753 17339889242140 15183667753 15183667753) (L 60951 15346759126024 60951 60951) (L 12955629021876272 19901458446 12955629021876272 12955629021876272)) (N (L 11416119827 30115938332 11416119827 11416119827) (L 17205417301146 14591655979038 17205417301146 17205417301146) (L 25475613 15971277393940 25475613 25475613) (L 33484550841 31985818672 33484550841 33484550841)) (N (L 10069198377858062 13770118172736 10069198377858062 10069198377858062) (L 8036632798268098 8881052876580904 8036632798268098 8036632798268098) (L 64344805 28371355696 64344805 64344805) (L 222127 31987391526 222127 222127))) (N (N (L 3412485 214345 3412485 3412485) (L 31321313929 7050088977301528 31321313929 31321313929) (L 59088585 7895343916161088 59088585 59088585) (L 31871310509 11288260397064 31871310509 31871310509)) (N (L 53302923 201079 53302923 53302923) (L 64317077 13769684058140 64317077 64317077) (L 25473621 58527752 25473621 25473621) (L 16271074901 25538624526 16271074901 16271074901)) (N (L 77335 51204136 77335 77335) (L 66419373 7190827272011806 66419373 66419373) (L 65119 29980442686 65119 65119) (L 66451187 15968461967422 66451187 66451187)) (N (L 50676377 14595423774792 50676377 50676377) (L 14112033289 65099896 14112033289 14112033289) (L 61198023 14525359225912 61198023 61198023) (L 199957 49313840 199957 199957))) (N (N (L 43330181 212309 43330181 43330181) (L 31855040141 8739900922829848 31855040141 31855040141) (L 16522793294024 7473132521691208 16522793294024 16522793294024) (L 8882986310277292 8175436989231112 8882986310277292 8882986310277292)) (N (L 10611334663 215421 10611334663 10611334663) (L 16792833575060 15420568410140 16792833575060 16792833575060) (L 59093657 58529804 59093657 59093657) (L 33484557013 8598475701782548 33484557013 33484557013)) (N (L 9857674860046344 51216448 9857674860046344 9857674860046344) (L 11263474171670576 8883525435584542 11263474171670576 11263474171670576) (L 58981 14525353983012 58981 58981) (L 13378666925963324 22323153956 13378666925963324 13378666925963324)) (N (L 10280713976038404 17347424090208 10280713976038404 10280713976038404) (L 20748875 27699223616 20748875 20748875) (L 33483510503 14526166108222 33483510503 33483510503) (L 215327 25281198136 215327 215327))) (N (N (L 6977933276680327 218465 6977933276680327 6977933276680327) (L 16540175 13765120637980 16540175 16540175) (L 32939281045 8954176305952852 32939281045 32939281045) (L 34288819943 12940773193740 34288819943 34288819943)) (N (L 72329 14044985595928 72329 72329) (L 33468797593 17484844941340 33468797593 33468797593) (L 113355 16383592684558 113355 113355) (L 66974455 12666705834022 66974455 66974455)) (N (L 41760403 62998128 41760403 41760403) (L 101059 7261197358891048 101059 101059) (L 120515 15349988228134 120515 120515) (L 6885977045520137278 26349701156 6885977045520137278 6885977045520137278)) (N (L 15828072088710 17062862796824 15828072088710 15828072088710) (L 11688645605233676 30118297676 11688645605233676 11688645605233676) (L 8460291869348008 16798746208360 8460291869348008 8460291869348008) (L 220463 31995255876 220463 220463)))) (N (N (N (L 83589 213313 83589 83589) (L 14107828777 16515799769112 14107828777 14107828777) (L 11759152057324558 33348972656 11759152057324558 11759152057324558) (L 16806894187 19899885576 16806894187 16806894187)) (N (L 52777609 209261 52777609 52777609) (L 41100535330 32257400860 41100535330 41100535330) (L 111303 14523736024072 111303 111303) (L 32409246441 16239308625934 32409246441 32409246441)) (N (L 11416119813 34142485532 11416119813 11416119813) (L 42445340733 17340435068958 42445340733 42445340733) (L 32815693 16795911120916 32815693 32815693) (L 17144231342264 46743602 17144231342264 17144231342264)) (N (L 25677872783 14182002492992 25677872783 25677872783) (L 8036632797480068 8881877510307880 8036632797480068 8036632797480068) (L 62245573 32804497456 62245573 62245573) (L 206089 8386822664648746 206089 206089))) (N (N (L 9705989 197963 9705989 9705989) (L 15967659052168 7894513913724952 15967659052168 15967659052168) (L 115407 7473268886903872 115407 115407) (L 34020383437 8385168833792008 34020383437 34020383437)) (N (L 18427023725572 213369 18427023725572 18427023725572) (L 48581269 15418957791260 48581269 48581269) (L 25473609 14522126453772 25473609 25473609) (L 16271067733 31175790606 16271067733 16271067733)) (N (L 8138259 15419379335208 8138259 8138259) (L 17062723103 8457464676646942 17062723103 17062723103) (L 130783 31999213678 130783 130783) (L 66975467 16248977021032 66975467 66975467)) (N (L 15418974878872 17481641819208 15418974878872 15418974878872) (L 11547632701049864 17069318926408 11547632701049864 11547632701049864) (L 60657319 16383603694648 60657319 60657319) (L 211225 16793889441840 211225 211225))) (N (N (L 69127 221525 69127 69127) (L 16243074880676 8459662894612504 16243074880676 16243074880676) (L 108227 8881882342146124 108227 108227) (L 17075330639 26342361096 17075330639 17075330639)) (N (L 54337163 211867 54337163 54337163) (L 16257413657 14596199980060 16257413657 16257413657) (L 8741146621743256 15346492262414 8741146621743256 8741146621743256) (L 66448101 31982672916 66448101 66448101)) (N (L 24872563351 53560908 24872563351 24872563351) (L 21998972989488 25813876776 21998972989488 21998972989488) (L 54851 16246159497252 54851 54851) (L 17419646130396 15964957597732 17419646130396 17419646130396)) (N (L 30781297317 17488621141116 30781297317 30781297317) (L 61709003 33336389696 61709003 61709003) (L 33481412265 16795922131006 33481412265 33481412265) (L 198949 6909218880781372 198949 198949))) (N (N (L 9808654857 200035 9808654857 9808654857) (L 29120039 15414394371100 29120039 29120039) (L 8599858840176788 8954177916565600 8599858840176788 8599858840176788) (L 8953355324476622 8385169370662924 8953355324476622 8953355324476622)) (N (L 6040083 17480959458328 6040083 6040083) (L 50166427 17350626701340 50166427 50166427) (L 114331 58530830 114331 114331) (L 17488097961190 16789874468902 17488097961190 17488097961190)) (N (L 79499 65095288 79499 79499) (L 11428729413 8879678487035944 11428729413 11428729413) (L 117349 16383598976038 117349 117349) (L 17556546632894 8596691411293222 17556546632894 17556546632894)) (N (L 7661178405 21246262296 7661178405 7661178405) (L 62233291 34144844876 62233291 62233291) (L 120427 16799283079276 120427 120427) (L 207153 32005741676 207153 207153)))) (N (N (N (L 83591 220481 83591 83591) (L 22726658697 27420301336 22726658697 22726658697) (L 54367887 34156379256 54367887 54367887) (L 16806894157 21510512648 16806894157 16806894157)) (N (L 3938827 215409 3938827 3938827) (L 124595 53516316 124595 124595) (L 126675 15971274248200 126675 126675) (L 32408983784 6626088460504078 32408983784 32408983784)) (N (L 40184467 41453086 40184467 40184467) (L 50690733 27690310686 50690733 50690733) (L 59095757 29974151206 59095757 59095757) (L 128635 48316472 128635 128635)) (N (L 7824008820894862 16518487007296 7824008820894862 7824008820894862) (L 54366919 8883526777761832 54366919 54366919) (L 60132005 14525089216562 60132005 60132005) (L 203021 31988440106 203021 203021))) (N (N (L 18106885 216397 18106885 18106885) (L 45438603 7472851201331224 45438603 45438603) (L 105161 8951012525644864 105161 105161) (L 34019330733 6485350165793800 34019330733 34019330733)) (N (L 45423243 219513 45423243 45423243) (L 64322213 14045636759580 64322213 64322213) (L 23368217 14524542382092 23368217 23368217) (L 13097123365570644 21513658388 13097123365570644 13097123365570644)) (N (L 40185479 88227 40185479 40185479) (L 34276212383 7895339352758302 34276212383 34276212383) (L 24202299619416 82003 24202299619416 24202299619416) (L 129661 16386952846444 129661 129661)) (N (L 26147 17482178690124 26147 26147) (L 61182661 16520368414798 61182661 61182661) (L 14119899689 14525360274492 14119899689 14119899689) (L 220441 60870704 220441 220441))) (N (N (L 10231303 210267 10231303 10231303) (L 16243074877580 8742237385056280 16243074877580 16243074877580) (L 15725791765 8951426721556558 15725791765 15725791765) (L 33349227 5780013988191244 33349227 33349227)) (N (L 14177456166022 219519 14177456166022 14177456166022) (L 50688681 17482429013020 50688681 50688681) (L 63059 29967802382 63059 63059) (L 126583 13491071125540 126583 126583)) (N (L 7612490269928596 55658068 7612490269928596 7612490269928596) (L 13288409755808 28498241576 13288409755808 13288409755808) (L 124645 55396388 124645 124645) (L 8918858818762940 23933772836 8918858818762940 8918858818762940)) (N (L 60119717 39860248 60119717 60119717) (L 105037 27701320776 105037 105037) (L 32407669417 16246167885892 32407669417 32407669417) (L 207141 31187849276 207141 207141))) (N (N (L 9293627408781828 199017 9293627408781828 9293627408781828) (L 29130279 17475986537500 29130279 29130279) (L 45591 14518904167432 45591 45591) (L 17487022116046 16786373238796 17487022116046 17487022116046)) (N (L 39660179 34332 39660179 39660179) (L 65896107 6766965536346142 65896107 65896107) (L 128715 14522128550932 128715 128715) (L 13237654830239832 44646442 13237654830239832 13237654830239832)) (N (L 9996488740972556 66143868 9996488740972556 9996488740972556) (L 5840188786643076100 8458015774642216 5840188786643076100 5840188786643076100) (L 27576869 16385210637354 27576869 27576869) (L 201987 16377544466470 201987 201987)) (N (L 6587436553 8455127409114136 6587436553 6587436553) (L 53840525 33340059726 53840525 53840525) (L 32300651 16799551514734 32300651 32300651) (lf 207155))))) (N (N (N (N (L 5637 198973 5637 5637) (L 7663276581 6766964731039768 7663276581 7663276581) (L 8318657665534092 33341632596 8318657665534092 8318657665534092) (L 62248619 9638992943112 62248619 62248619)) (N (L 27017941639 209257 27017941639 27017941639) (L 17064489 15415736553500 17064489 17064489) (L 48663 14521856968712 48663 48663) (L 15195755057 31175266316 15195755057 15195755057)) (N (L 76309 27669333532 76309 76309) (L 17205419926682 8948396622106654 17205419926682 17205419926682) (L 25475669 14525081352212 25475669 25475669) (L 13237654558650424 26348652592 13237654558650424 13237654558650424)) (N (L 81439 66649155 81439 81439) (L 28641168005 7895890450753576 28641168005 28641168005) (L 30722597 28369254448 30722597 30722597) (L 207763 8175441015762982 207763 207763))) (N (N (L 99987 206149 99987 99987) (L 24874666633 33325903896 24874666633 24874666633) (L 59088589 8950600208781376 59088589 59088589) (L 32408721069 16789062871048 32408721069 32408721069)) (N (L 44898955 202101 44898955 44898955) (L 49637029 65073180 49637029 49637029) (L 126615 16385201724424 126615 126615) (L 8813030826419378 15962004807694 8813030826419378 8813030826419378)) (N (L 55915157 17480961031198 55915157 55915157) (L 50690733 33864349726 50690733 50690733) (L 17347430951116 25274918460 17347430951116 17347430951116) (L 33355371 16380510395452 33355371 33355371)) (N (L 50676383 17480559688768 50676383 50676383) (L 102985 55662676 102985 102985) (L 29150759 16795918985266 29150759 29150759) (L 212243 48263216 212243 212243))) (N (N (L 39131781 218447 39131781 39131781) (L 23264578189 7895338547451928 23264578189 23264578189) (L 115401 8459668263321664 115401 115401) (L 8460567284127916 16373517934600 8460567284127916 8460567284127916)) (N (L 8134155 211325 8134155 8134155) (L 16792833582228 17481623703580 16792833582228 16792833582228) (L 56994457 16383592160268 56994457 56994457) (L 64349909 38821908 64349909 64349909)) (N (L 7656975881 50364451 7656975881 7656975881) (L 8740698673 8741138678726686 8740698673 8740698673) (L 15491736383648 29973569572 15491736383648 15491736383648) (L 13378667733375036 11429457447972 13378667733375036 13378667733375036)) (N (L 84517 17345813477460 84517 84517) (L 31329718921 17074687635568 31329718921 31329718921) (L 6489413298765219880 16795921606716 6489413298765219880 6489413298765219880) (L 220445 25279625266 220445 220445))) (N (N (L 43851399 213345 43851399 43851399) (L 16540199 8954168252889112 16540199 16540199) (L 32940337861 8952252160589908 32940337861 32940337861) (L 33349199 11291505739788 33349199 33349199)) (N (L 73353 51195928 73353 73353) (L 65368729 17483234322460 65368729 65368729) (L 6237280849675981850 14525348215822 6237280849675981850 6237280849675981850) (L 33353319 11704633152550 33353319 33353319)) (N (L 8141339 58769475 8141339 8141339) (L 25953398944 34135407656 25953398944 25953398944) (L 118467 14524549197862 118467 118467) (L 13449173917023294 25544391716 13449173917023294 13449173917023294)) (N (L 22592439430 14588952197144 22592439430 22592439430) (L 11688645605233732 33875359816 11688645605233732 11688645605233732) (L 33481396905 16248990390376 33481396905 33481396905) (L 203051 8600956045414468 203051 203051)))) (N (N (N (L 4650039322884967428 207165 4650039322884967428 4650039322884967428) (L 14107824677 45166616 14107824677 14107824677) (L 14918913551 33344778336 14918913551 14918913551) (L 61707947 9776431897608 61707947 61707947)) (N (L 22722974341 203117 22722974341 22722974341) (L 20905770115624 88092 20905770115624 20905770115624) (L 6165082517612825622 15347295998984 6165082517612825622 6165082517612825622) (L 25303962933296 11428945218574 25303962933296 25303962933296)) (N (L 3898878469 33855407644 3898878469 3898878469) (L 96829 15416289706014 96829 96829) (L 24422989 16246155302932 24422989 24422989) (L 33481405113 32791128112 33481405113 33481405113)) (N (L 10069198377856014 14044585826368 10069198377856014 10069198377856014) (L 7473132551373956 8951421621282856 7473132551373956 7473132551373956) (L 61196997 31197024304 61196997 61196997) (L 198921 12942094393386 198921 198921))) (N (N (L 9703941 216393 9703941 9703941) (L 12667110115464 7190826466705432 12667110115464 12667110115464) (L 63282889 8458293873776704 63282889 63282889) (L 34020383461 6485212726839304 34020383461 34020383461)) (N (L 7118946179815563 203659 7118946179815563 7118946179815563) (L 49640101 14044563013660 49640101 49640101) (L 23374409 15343538936844 23374409 23374409) (L 16807945813 8387368662370318 16807945813 16807945813)) (N (L 6565395 13770111881256 6565395 6565395) (L 97855 7261196016713758 97855 97855) (L 48671 28371402820 48671 48671) (L 66451179 49889342 66451179 66451179)) (N (L 59064985 15420057501768 59064985 59064985) (L 11547632701049924 66148476 11547632701049924 11547632701049924) (L 61197991 14526164535352 61197991 61197991) (L 202005 13494536666160 202005 202005))) (N (N (L 51718789 214357 51718789 51718789) (L 31859235493 8951007156935704 31859235493 31859235493) (L 43603 8458294947518536 43603 43603) (L 122479 24731742216 122479 122479)) (N (L 20725263 219517 20725263 20725263) (L 94777 16520084232220 94777 94777) (L 65385161 14519711049742 65385161 65385161) (L 65399525 26345506836 65399525 65399525)) (N (L 9857679021583380 52512328 9857679021583380 9857679021583380) (L 11263474171670576 8953894180286494 11263474171670576 11263474171670576) (L 54887 14526159292452 54887 54887) (L 34023009005 11704335356964 34023009005 34023009005)) (N (L 20079518696452 17484863044704 20079518696452 20079518696452) (L 20223499 28504533056 20223499 20223499) (L 32407670473 16246166313022 32407670473 32407670473) (L 217375 25549634616 217375 217375))) (N (N (L 70153 220075 70153 70153) (L 29130289 14039999593500 29130289 29130289) (L 8600134121530564 8882984538136672 8600134121530564 8600134121530564) (L 34288819919 42014732 34288819919 34288819919)) (N (L 82573 16518886776856 82573 82573) (L 17068248617112 17074673999900 17068248617112 17068248617112) (L 128733 16385203297294 128733 128733) (L 65400551 12941583743014 65400551 65400551)) (N (L 41760395 62971971 41760395 41760395) (L 102083 7472303592996904 102083 102083) (L 120483 15971282112550 120483 120483) (L 17557085609182 31181557796 17557085609182 17557085609182)) (N (L 30913938566 17337741752344 30913938566 30913938566) (L 5984586549879670796 32265789516 5984586549879670796 5984586549879670796) (L 8741766846058664 60925544 8741766846058664 8741766846058664) (L 201009 31736256616 201009 201009)))) (N (N (N (L 99973 215361 99973 99973) (L 14105727497 17065555587096 14105727497 14105727497) (L 11759152057322510 33885845616 11759152057322510 11759152057322510) (L 15195231821 11291504691208 15195231821 15195231821)) (N (L 27022144137 205711 27022144137 27022144137) (L 21043474088978 33331146780 21043474088978 21043474088978) (L 126681 14524541333512 126681 126681) (L 63299309 42015758 63299309 63299309)) (N (L 9712814068605956 11566791020574 9712814068605956 9712814068605956) (L 42445339164 25811255326 42445339164 42445339164) (L 24418845 55388180 24418845 24418845) (L 8777846451450040 12943999662136 8777846451450040 8777846451450040)) (N (L 7821947101064334 14594341644352 7821947101064334 7821947101064334) (L 20746823 8952246255009832 20746823 20746823) (L 62245541 108080 62245541 62245541) (L 208137 25277528106 208137 208137))) (N (N (L 18094597 211277 18094597 18094597) (L 15967659051144 8457463871340568 15967659051144 15967659051144) (L 123599 7895481355115584 123599 123599) (L 34020383405 8596275067897864 34020383405 34020383405)) (N (L 18427027659274 214393 18427027659274 18427027659274) (L 64320165 16518473613340 64320165 64320165) (L 31769177 15346760174604 31769177 31769177) (L 16807938645 31981100046 16807938645 16807938645)) (N (L 8138247 16515265781800 8138247 8138247) (L 33324575 8950045889560606 33324575 33324575) (L 114335 32002359406 114335 114335) (L 130811 16386415975528 130811 130811)) (N (L 18979 14595960645708 18979 18979) (L 11547632701048840 14595954616396 11547632701048840 11547632701048840) (L 8671741968485542 16795920558136 8671741968485542 8671741968485542) (L 213273 51415088 213273 213273))) (N (N (L 3936775 210263 3936775 3936775) (L 16241060825228 8741137873420312 16241060825228 16241060825228) (L 124627 7895895551027278 124627 124627) (L 33350255 31174217736 33350255 33350255)) (N (L 41754247 213375 41754247 41754247) (L 16255308313 15420836846620 16255308313 16255308313) (L 47691 14522126978062 47691 47691) (L 66448085 11429486808100 66448085 66448085)) (N (L 24872563337 53577292 24872563337 24872563337) (L 21998972465200 26887622696 21998972465200 21998972465200) (L 6381115388755739682 16383598451748 6381115388755739682 6381115388755739682) (L 17419646130364 16377276031012 17419646130364 17419646130364)) (N (L 44386949 10878086297624 44386949 44386949) (L 53843595 33873262656 53843595 53843595) (L 31333388969 55409726 31333388969 31333388969) (L 199973 8598068753628220 199973 199973))) (N (N (L 9291426234108932 204131 9291426234108932 9291426234108932) (L 16537103 16513910193180 16537103 16537103) (L 8600133718083732 8883536441438320 8600133718083732 8600133718083732) (L 17487022118118 22316862476 17487022118118 17487022118118)) (N (L 13380115 22566162460 13380115 13380115) (L 49637035 17488066179100 49637035 49637035) (L 108235 28361959444 108235 108235) (L 127609 43597862 127609 127609)) (N (L 8194897429 65073219 8194897429 8194897429) (L 11427678725 8950047231737896 11427678725 11427678725) (L 28627557 16795915839526 28627557 28627557) (L 8989227831901374 12666678566950 8989227831901374 8989227831901374)) (N (L 5513169417 6766277536267288 5513169417 5513169417) (L 31863445189 28508203086 31863445189 31863445189) (L 29153899 16799286225004 29153899 29153899) (L 197939 32811575406 197939 197939)))) (N (N (N (L 99975 222127 99975 99975) (L 31317118629 27688737816 31317118629 31317118629) (L 62758543 34157427836 62758543 62758543) (L 12815647716463716 12665894236168 12815647716463716 12815647716463716)) (N (L 11278859 216433 11278859 11278859) (L 49640115 54041628 49640115 49640115) (L 108183 15972884860936 108183 108183) (L 32303731 6626363338413070 32303731 32303731)) (N (L 28628560531 51199006 28628560531 28628560531) (L 66421437 28495620126 66421437 66421437) (L 66437853 29975199786 66437853 66437853) (L 33356411 13081975487548 33356411 33356411)) (N (L 7824008685366414 16518897262656 7824008685366414 7824008685366414) (L 52792967 50419776 52792967 52792967) (L 118375 14525357653042 118375 118375) (L 204045 46687280 204045 204045))) (N (N (L 37032581 210255 37032581 37032581) (L 61692587 7895063669542936 61692587 61692587) (L 63292109 7895893671979072 63292109 63292109) (L 31869737645 8174200038640648 31869737645 31869737645)) (N (L 45423237 221561 45423237 45423237) (L 64322197 14183076237340 64322197 64322197) (L 31765017 14525079255052 31765017 31765017) (L 34022484723 13490531108884 34022484723 34022484723)) (N (L 41758355 88131 41758355 41758355) (L 66944671 8739764289181726 66944671 66944671) (L 47270116444 108192 47270116444 47270116444) (L 16809519725 61948012 16809519725 16809519725)) (N (L 84643 14596220692558 84643 84643) (L 52791945 16521173721172 52791945 52791945) (L 16270021193 14526165583932 16270021193 16270021193) (L 211229 61921328 211229 211229))) (N (N (L 37556871 212315 37556871 37556871) (L 12867111 8882974874460184 12867111 12867111) (L 6128983214411523140 8881882610581582 6128983214411523140 6128983214411523140) (L 29152847 5850382732893196 29152847 29152847)) (N (L 37558921 221567 37558921 37558921) (L 50688665 15421642156060 50688665 50688665) (L 42523 14523737596942 42523 42523) (L 31780467 15964972306468 31780467 31780467)) (N (L 7612489329617032 55617603 7612489329617032 7612489329617032) (L 25953925304 30108860456 25953925304 25953925304) (L 117443 58542116 117443 117443) (L 17418838718652 6697697108586532 17418838718652 17418838718652)) (N (L 8033879178167428 13214557419544 8033879178167428 8033879178167428) (L 14649955909 28506630216 14649955909 14649955909) (L 33481411241 16247778498628 33481411241 33481411241) (L 208165 31724722236 208165 208165))) (N (N (L 40178311 201065 40178311 40178311) (L 29117967 44060700 29117967 29117967) (L 42567 15343537888264 42567 42567) (L 17486886587598 36724748 17486886587598 17486886587598)) (N (L 40708755 99868 40708755 40708755) (L 47011483 7470652983365662 47011483 47011483) (L 104091 28358762516 104091 104091) (L 13237654830239800 23932724272 13237654830239800 13237654830239800)) (N (L 9998687764228108 66123843 9998687764228108 9998687764228108) (L 5840189336398889988 8950596987555880 5840189336398889988 5840189336398889988) (L 30726757 55399466 30726757 30726757) (L 203659 16789862899750 203659 203659)) (N (L 14105727527 8736602387921944 14105727527 14105727527) (L 62241485 33876932686 62241485 62241485) (L 6525512327493358634 62498414 6525512327493358634 6525512327493358634) (lf 208179))))) (N (N (N (N (L 5639 199997 5639 5639) (L 6587435529 7470652178059288 6587435529 6587435529) (L 106063 33878505556 106063 106063) (L 65920747 6905775927597064 65920747 65920747)) (N (L 40178309 210283 40178309 40178309) (L 29647401 16515252375580 29647401 29647401) (L 60999 15346490689544 60999 60999) (L 15195230769 31980575756 15195230769 15195230769)) (N (L 3898878483 28496930844 3898878483 3898878483) (L 17205419922586 45169694 17205419922586 17205419922586) (L 25475661 14525349788692 25475661 25475661) (L 33485083321 31180509232 33485083321 33485083321)) (N (L 10069194215795726 66684542 10069194215795726 10069194215795726) (L 30791801541 8458840408369192 30791801541 30791801541) (L 26511909 29979867184 26511909 26511909) (L 209815 25276479526 209815 209815))) (N (N (L 6836920372497540 209221 6836920372497540 6836920372497540) (L 31321313957 33862776856 31321313957 31321313957) (L 63282893 7262025213843520 63282893 63282893) (L 34019333837 42012680 34019333837 34019333837)) (N (L 44899979 205173 44899979 44899979) (L 47008405 66123804 47008405 47008405) (L 8670640303869078 16795907975176 8670640303869078 8670640303869078) (L 125557 37249038 125557 125557)) (N (L 55913093 44060707 55913093 55913093) (L 66421437 34132786206 66421437 66421437) (L 49759 28369305660 49759 49759) (L 13308367978947690 16792827258940 13308367978947690 13308367978947690)) (N (L 59064991 17480969944128 59064991 59064991) (L 9816541705 58808416 9816541705 9816541705) (L 62771943 55403570 62771943 62771943) (L 214291 13081949796400 214291 214291))) (N (N (L 43326085 221519 43326085 43326085) (L 31855040165 8458288505067544 31855040165 31855040165) (L 123593 8881880731533376 123593 123593) (L 8882986311850156 35676168 8882986311850156 8882986311850156)) (N (L 10611334667 212349 10611334667 10611334667) (L 16792295131284 14183613110300 16792295131284 16792295131284) (L 59093705 16385202773004 59093705 59093705) (L 34022484693 6697969839011860 34022484693 34022484693)) (N (L 7656974857 50415168 7656974857 7656974857) (L 8740696625 8742238190362654 8740696625 8740696625) (L 52837 14524548673572 52837 52837) (L 13378667733366844 6485353923890212 13378667733366844 13378667733366844)) (N (L 20071465632772 17483252431956 20071465632772 20071465632772) (L 8177644761352328 26893914176 8177644761352328 8177644761352328) (L 6489131342348980264 55408700 6489131342348980264 6489131342348980264) (L 210207 31185227826 210207 210207))) (N (N (L 43855495 215393 43855495 43855495) (L 12865039 41434140 12865039 12865039) (L 29181184661 8882982927523924 29181184661 29181184661) (L 34288819947 11428944694284 34288819947 34288819947)) (N (L 82575 13426107645976 82575 82575) (L 25952604825 16522768597020 25952604825 25952604825) (L 114397 15349981936654 114397 114397) (L 13167629952672870 22322110502 13167629952672870 13167629952672870)) (N (L 7616019 58820192 7616019 7616019) (L 35395 7050091124785192 35395 35395) (L 118435 14525086070822 118435 118435) (L 13449173914926142 8176265381054500 13449173914926142 13449173914926142)) (N (L 30914203298 15413589063704 30914203298 30914203298) (L 11687544079550476 34143796296 11687544079550476 11687544079550476) (L 8742248285587656 16248993536104 8742248285587656 8742248285587656) (L 204075 8390124689217604 204075 204075)))) (N (N (N (L 69253 209815 69253 69253) (L 14103628297 14041898588184 14103628297 14103628297) (L 11759152057324614 33881651296 11759152057324614 11759152057324614) (L 8812479994762410 8383657005292552 8812479994762410 8812479994762410)) (N (L 44380809 204141 44380809 44380809) (L 91699 27425544220 91699 91699) (L 111315 28355616776 111315 111315) (L 25303962931248 21512085518 25303962931248 25303962931248)) (N (L 11416121877 33874049052 11416121877 11416121877) (L 16794286621 16515801341982 16794286621 16794286621) (L 32815701 16247765915668 32815701 32815701) (L 17144231350488 81968 17144231350488 17144231350488)) (N (L 5155429569463331854 14044996081728 5155429569463331854 5155429569463331854) (L 8036082504795268 8459665042096168 8036082504795268 8036082504795268) (L 61196965 31730751536 61196965 61196965) (L 200969 16790399770666 200969 200969))) (N (N (L 18092549 218441 18092549 18092549) (L 15967659052196 7261195211407384 15967659052196 15967659052196) (L 106185 8880506341988416 106185 106185) (L 32408718029 6907425195051016 32408718029 32408718029)) (N (L 72205 205175 72205 72205) (L 49640085 14182002491420 49640085 49640085) (L 31765077 14519710525452 31765077 31765077) (L 16808995429 26343933966 16808995429 16808995429)) (N (L 8139287 14591120418856 8139287 8139287) (L 17071647 7472302250819614 17071647 17071647) (L 115423 31197053032 115423 115423) (L 129787 16793901000772 129787 129787)) (N (L 30249665177 16519569137736 30249665177 30249665177) (L 11546531175368712 66672766 11546531175368712 11546531175368712) (L 62770855 15971286831160 62770855 62770855) (L 205077 15968447265840 205077 205077))) (N (N (L 51726981 217429 51726981 51726981) (L 31855037069 7895888303269912 31855037069 31855037069) (L 42515 7895894745720904 42515 42515) (L 17075330667 25268615176 17075330667 17075330667)) (N (L 9505144613639174 221565 9505144613639174 9505144613639174) (L 8739115545 17344721098780 8739115545 8739115545) (L 56988313 29972569102 56988313 56988313) (L 65399509 8600949602963476 65399509 65399509)) (N (L 9857679021583368 52528712 9857679021583368 9857679021583368) (L 21998972991544 45174824 21998972991544 21998972991544) (L 58983 15971281588260 58983 58983) (L 34021432029 12666410131492 34021432029 34021432029)) (N (L 45437605 17349571573872 45437605 45437605) (L 5948486421909898250 30115151936 5948486421909898250 5948486421909898250) (L 32407670441 16383605267518 32407670441 32407670441) (L 218399 31186800696 218399 218399))) (N (N (L 5509485063 221537 5509485063 5509485063) (L 29123087 14177439071260 29123087 29123087) (L 7755433910044820 8883534293954656 7755433910044820 7755433910044820) (L 34288293583 5851894561392652 34288293583 34288293583)) (N (L 82569 17339225536536 82569 82569) (L 50166451 17349552955420 50166451 50166451) (L 113307 16795909548046 113307 113307) (L 66973427 15965240741926 66973427 66973427)) (N (L 81563 63014512 81563 81563) (L 104131 7894516061208616 104131 104131) (L 124611 15972892725286 124611 124611) (L 17557085600958 31718430756 17557085600958 17557085600958)) (N (L 86569 17475181230104 86569 86569) (L 11688645605230604 33339535436 11688645605230604 11688645605230604) (L 8742248285573288 60931688 8742248285573288 8742248285573288) (L 203057 32004693096 203057 203057)))) (N (N (N (L 71303 217409 71303 71303) (L 14107824649 25809682456 14107824649 14107824649) (L 6020685853350202382 34154282096 6020685853350202382 6020685853350202382) (L 16806894181 11428943645704 16806894181 16806894181)) (N (L 7048439726935172 211313 7048439726935172 7048439726935172) (L 21043474088978 50364444 21043474088978 21043474088978) (L 111255 14525078206472 111255 111255) (L 63299305 8385169639098382 63299305 63299305)) (N (L 9716662359303172 41436702 9716662359303172 9716662359303172) (L 21732014455324 26885001246 21732014455324 21732014455324) (L 32815645 58533908 32815645 32815645) (L 17144228196536 13081438616632 17144228196536 17144228196536)) (N (L 7824008820896918 14594751899712 7824008820896918 7824008820896918) (L 27041351 8742239532539944 27041351 27041351) (L 64342725 114224 64342725 64342725) (L 198925 31183130666 198925 198925))) (N (N (L 9710085 212301 9710085 9710085) (L 87595 8738938850148376 87595 87595) (L 59087561 8458431312731200 59087561 59087561) (L 32408705709 22047377416 32408705709 32408705709)) (N (L 9434638161548292 215971 9434638161548292 9434638161548292) (L 64320149 17068231524380 64320149 64320149) (L 25473561 28356665356 25473561 25473561) (L 13097123769017444 11291507836948 13097123769017444 13097123769017444)) (N (L 40185491 16518890971176 40185491 40185491) (L 50691743 7895064474849310 50691743 50691743) (L 115297 32804520052 115297 115297) (L 128755 16798732839016 128755 128755)) (N (L 20003 15420594372684 20003 20003) (L 31325523653 15420588343372 31325523653 31325523653) (L 119401 55406648 119401 119401) (L 214297 16386402865200 214297 214297))) (N (N (L 10228231 214359 10228231 10228231) (L 16243074880652 8881875362824216 16243074880652 16243074880652) (L 108179 8458845508642894 108179 108179) (L 29679183 31979527176 29679183 29679183)) (N (L 54337159 215423 54337159 54337159) (L 21456599675432 16520352668700 21456599675432 21456599675432) (L 63069 15346760698894 63069 63069) (L 64342741 22053675044 64342741 64342741)) (N (L 6484940155332744 54101582 6484940155332744 6484940155332744) (L 25954187937 27424495656 25954187937 25954187937) (L 118501 16385209064484 118501 118501) (L 17419646122172 16789594464292 17419646122172 17419646122172)) (N (L 60117669 11565283686424 60117669 60117669) (L 61710027 34141699136 61710027 61710027) (L 33483510501 58555454 33483510501 33483510501) (L 202021 25550683196 202021 202021))) (N (N (L 9293627404848132 207203 9293627404848132 9293627404848132) (L 29120015 17063668104220 29120015 29120015) (L 45639 14518635730952 45639 45639) (L 16524813913294 13487825772556 16524813913294 16524813913294)) (N (L 13383187 17948 13383187 13383187) (L 50161323 17488603052060 50161323 50161323) (L 128723 29972572180 128723 128723) (L 16271600185 22858981418 16271600185 16271600185)) (N (L 8194897421 65111672 8194897421 8194897421) (L 13578312261 7191378370007080 13578312261 13578312261) (L 30724709 55397414 30724709 30724709) (L 197891 12941557522470 197891 197891)) (N (L 14103629349 7047752515075096 14103629349 14103629349) (L 58038981 30118821966 58038981 58038981) (L 28628555 61974124 28628555 28628555) (lf 202035)))) (N (N (N (L 75403 198981 75403 75403) (L 24874667657 28494047256 24874667657 24874667657) (L 32132404879 7191381591232576 32132404879 32132404879) (L 12814822679300172 12940772145160 12814822679300172 12814822679300172)) (N (L 19667467 218023 19667467 19667467) (L 48588453 55617564 48588453 48588453) (L 114327 16246152157192 114327 114327) (L 30729779 12663457341454 30729779 30729779)) (N (L 55913107 13770109259806 55913107 55913107) (L 96941 30106239006 96941 96941) (L 58043085 58540080 58043085 58043085) (L 32831091 13494292351036 32831091 32831091)) (N (L 42286745 17068242825280 42286745 42286745) (L 54365831 52516936 54365831 54365831) (L 29151847 14526162962482 29151847 29151847) (L 206093 12943973445680 206093 206093))) (N (N (L 39129733 213327 39129733 39129733) (L 61691531 8458013627158552 61691531 61691531) (L 115405 8458843629594688 115405 115405) (L 34019318445 22315813896 34019318445 34019318445)) (N (L 53828237 199555 53828237 53828237) (L 64309909 14595394670620 64309909 64309909) (L 59093717 14526153000972 59093717 59093717) (L 65399539 15964432289812 65399539 65399539)) (N (L 41758343 100012 41758343 41758343) (L 34141732510 7895889108576286 34141732510 34141732510) (L 47270116440 114336 47270116440 47270116440) (L 16809519677 62472302 16809519677 16809519677)) (N (L 85667 15421668114516 85667 85667) (L 31329718981 17070929539156 31329718981 31329718981) (L 16270021161 15971287879740 16270021161 16270021161) (L 212253 16799526607920 212253 212253))) (N (N (L 39654023 218459 39654023 39654023) (L 16540203 8953343619162136 16540203 16540203) (L 6128138514200037396 8952251355283534 6128138514200037396 6128138514200037396) (L 17074802255 9776968768524 17074802255 17074802255)) (N (L 42278541 39863832 42278541 42278541) (L 65372857 16521157978140 65372857 65372857) (L 63051 15348371317774 63051 63051) (L 33354359 16377289169956 33354359 33354359)) (N (L 7612490269928584 55674452 7612490269928584 7612490269928584) (L 13288409755808 32256352296 13288409755808 13288409755808) (L 117411 15347303863334 117411 117411) (L 130687 8175440747327524 130687 130687)) (N (L 85543 13764315330584 85543 85543) (L 10354461197 30117249096 10354461197 10354461197) (L 31332864681 16383606840388 31332864681 31332864681) (L 197927 31993158716 197927 197927))) (N (N (L 44372615 202089 44372615 44372615) (L 29130255 13766462820380 29130255 29130255) (L 61011 14519709476872 61011 61011) (L 123505 25269663756 123505 123505)) (N (L 47000211 26222821404 47000211 47000211) (L 65889963 7892865451577374 65889963 65889963) (L 128667 29969375252 128667 128667) (L 13237654830231608 24738033712 13237654830231608 13237654830231608)) (N (L 9998691925767188 66160252 9998691925767188 9998691925767188) (L 5840189336935760900 7473128226723880 5840189336935760900 5840189336935760900) (L 28625477 58545194 28625477 28625477) (L 204035 43540518 204035 204035)) (N (L 7661178377 8877339877325848 7661178377 7661178377) (L 62233229 34145369166 62233229 62233229) (L 62773995 62504558 62773995 62773995) (lf 198969))))) (N (N (N (N (L 9735 203069 9735 9735) (L 14105727525 7892864646271000 14105727525 14105727525) (L 14918915655 34146942036 14918915655 14918915655) (L 62772939 18826139656 62772939 62772939)) (N (L 44372613 199021 44372613 44372613) (L 29655601 17065010286620 29655601 29655601) (L 36375 14522125405192 36375 36375) (L 25303962933352 10189554067470 25303962933352 25303962933352)) (N (L 11415071251 28505319452 11415071251 11415071251) (L 17205148865690 13217266434078 17205148865690 17205148865690) (L 32817757 14526155098132 32817757 32817757) (L 33484559033 31717382192 33484559033 33484559033)) (N (L 10069198377858070 13769707917376 10069198377858070 10069198377858070) (L 28642216581 8740315387177000 28642216581 28642216581) (L 62247653 29980392496 62247653 62247653) (L 220075 8601364335746086 220075 220075))) (N (N (L 68101 213321 68101 68101) (L 31317117577 34131213336 31317117577 31317117577) (L 106189 7473131447949376 106189 106189) (L 34019333805 5851894024521736 34019333805 34019333805)) (N (L 53288587 207221 53288587 53288587) (L 64317093 66649116 64317093 64317093) (L 111193 55382024 111193 111193) (L 16808995443 25270188046 16808995443 16808995443)) (N (L 14588969297028 44074536 14588969297028 14588969297028) (L 34007775917 7050089782607902 34007775917 34007775917) (L 48719 29979918396 48719 48719) (L 66976507 49365052 66976507 66976507)) (N (L 30249665183 14045667956808 30249665183 30249665183) (L 14112034313 63002736 14112034313 14112034313) (L 64869095 14525090789432 64869095 64869095) (L 198933 16380497262640 198933 198933))) (N (N (L 51714693 211285 51714693 51714693) (L 31859235499 8458425944022040 31859235499 31859235499) (L 123617 8953348987871296 123617 123617) (L 8882779749193900 6697693350490120 8882779749193900 8882779749193900)) (N (L 8134151 213919 8134151 8134151) (L 16792832002196 14595931543580 16792832002196 16792832002196) (L 65389273 16795909023756 65389273 65389273) (L 66450165 25271760916 66450165 66450165)) (N (L 9855475836790792 50366016 9855475836790792 9855475836790792) (L 8740172337 8882975679766558 8740172337 8740172337) (L 54885 14525085546532 54885 54885) (L 13378667731269692 8174203796737060 13378667731269692 13378667731269692)) (N (L 20079519484450 16522790363232 20079519484450 20079519484450) (L 104011 27430787136 104011 104011) (L 6489412817325690920 58554428 6489412817325690920 6489412817325690920) (L 213279 6697974670850104 213279 213279))) (N (N (L 52252295 217441 52252295 52252295) (L 29123111 13215362726940 29123111 29123111) (L 29718055573 8953351672225876 29718055573 29718055573) (L 32409245391 21511561228 32409245391 32409245391)) (N (L 42277513 13770107686936 42277513 42277513) (L 33470902937 17347405463580 33470902937 33470902937) (L 113363 14526153525262 113363 113363) (L 65400563 12254388970534 65400563 65400563)) (N (L 7616011 62971939 7616011 7616011) (L 38467 7190828614189096 38467 38467) (L 124651 14525354507302 124651 124651) (L 13449173378055230 8387371615160356 13449173378055230 13449173378055230)) (N (L 15828072088710 16513104885784 15828072088710 15828072088710) (L 11688643591178252 28507678796 11688643591178252 11688643591178252) (L 8742248285587624 16386429344872 8742248285587624 8742248285587624) (L 210223 31726819396 210223 210223)))) (N (N (N (L 71301 211265 71301 71301) (L 7663276553 14591654406168 7663276553 7663276553) (L 11758050531118094 34150087776 11758050531118094 11758050531118094) (L 121453 19094576136 121453 121453)) (N (L 52769417 207213 52769417 52769417) (L 41084011538 28499290140 41084011538 41084011538) (L 114393 29966229512 114393 114393) (L 25303962406960 12940773718030 25303962406960 25303962406960)) (N (L 11415071237 34134096924 11415071237 11415071237) (L 42429610524 17065557159966 42429610524 42429610524) (L 24422941 16383594257428 24422941 24422941) (L 17144231350456 12943194355762 17144231350456 17144231350456)) (N (L 25677872791 14182024780864 25677872791 25677872791) (L 8036632260609156 8741140020903976 8036632260609156 8036632260609156) (L 64346853 32002333744 64346853 64346853) (L 201993 44589098 201993 201993))) (N (N (L 5511685 221513 5511685 5511685) (L 15965644998792 7472301445513240 15965644998792 15965644998792) (L 63292111 8950875086690368 63292111 63292111) (L 32408717997 8174062599686152 32408717997 32408717997)) (N (L 18420581274628 211321 18420581274628 18420581274628) (L 64322233 14594320924700 64322233 64322233) (L 23374361 29972568076 23374361 23374361) (L 16808995413 8389842563551246 16808995413 16808995413)) (N (L 6565383 15415754145832 6565383 6565383) (L 33325631 7894514719031326 33325631 33325631) (L 114383 31730778220 114383 114383) (L 66975475 51462212 66975475 66975475)) (N (L 59081377 17344202864712 59081377 59081377) (L 5912387942937561096 16519563108424 5912387942937561096 5912387942937561096) (L 64868007 16246164740152 64868007 64868007) (L 206101 49839152 206101 206101))) (N (N (L 6907426824589445 218453 6907426824589445 6907426824589445) (L 12942525941900 8740313239693336 12942525941900 12942525941900) (L 109267 8881057708419148 109267 109267) (L 29679207 25537051656 29679207 29679207)) (N (L 41754251 210303 41754251 41754251) (L 16257413673 17482160576540 16257413673 16257413673) (L 65385113 14521858541582 65385113 65385113) (L 34021427925 31177363476 34021427925 34021427925)) (N (L 9857679021582344 53516323 9857679021582344 9857679021582344) (L 21998972991536 17065559781416 21998972991536 21998972991536) (L 58987 15972892200996 58987 58987) (L 34021431997 13078728564772 34021431997 34021431997)) (N (L 23264053893 17487010528368 23264053893 23264053893) (L 54368971 32262643776 54368971 54368971) (L 33481412297 16385215880254 33481412297 33481412297) (L 220447 31723673656 220447 220447))) (N (N (L 9808646661 197987 9808646661 9808646661) (L 11292175 14589757504540 11292175 11292175) (L 8600134121530516 8953903038656608 8600134121530516 8600134121530516) (L 34288291535 6907425731921932 34288291535 34288291535)) (N (L 21512132744 17343520503832 21512132744 21512132744) (L 50166443 17486992433180 50166443 50166443) (L 128735 55385102 128735 128735) (L 66973415 16240118650918 66973415 66973415)) (N (L 79507 65073187 79507 79507) (L 100933 8457466018824232 100933 100933) (L 8530729332999330 16246160021542 8530729332999330 8530729332999330) (L 17557083503806 31986867236 17557083503806 17557083503806)) (N (L 6587436581 11840996260888 6587436581 6587436581) (L 53843653 33876408396 53843653 53843653) (L 8742248285049000 16386966215788 8742248285049000 8742248285049000) (L 204081 32810002536 204081 204081)))) (N (N (N (L 75399 219457 75399 75399) (L 24874667685 26883428376 24874667685 24874667685) (L 62758603 33887942776 62758603 62758603) (L 15195228749 11703821554696 15195228749 15195228749)) (N (L 71179 213361 71179 71179) (L 91795 52465692 91795 91795) (L 108231 14526151952392 108231 108231) (L 63298281 22048950286 63298281 63298281)) (N (L 9716662896174084 42810398 9716662896174084 9716662896174084) (L 99005 27421874206 99005 99005) (L 59095765 29973626916 59095765 59095765) (L 17143959761080 15967656661048 17143959761080 17143959761080)) (N (L 7824008820896910 15419385626688 7824008820896910 7824008820896910) (L 20745735 8882977021943848 20745735 20745735) (L 64342693 14524552343602 64342693 64342693) (L 199949 8601364872617002 199949 199949))) (N (N (L 18098693 215373 18098693 18098693) (L 20492642436106 8950045084254232 20492642436106 20492642436106) (L 63281865 8880643780942912 63281865 63281865) (L 34019330765 11425699351560 34019330765 34019330765)) (N (L 18427027659268 217465 18427027659268 18427027659268) (L 49629845 17480549957660 49629845 49629845) (L 31765065 29967278092 31765065 31765065) (L 13096848487663700 11428946791444 13096848487663700 13096848487663700)) (N (L 41759383 17339889255976 41759383 41759383) (L 66945727 8880226900676638 66945727 66945727) (L 24202299619416 32807665780 24202299619416 24202299619416) (L 128747 60899432 128747 128747)) (N (L 22051 17344739735628 22051 22051) (L 56988357 17069855797324 56988357 56988357) (L 16267923017 58552376 16267923017 16267923017) (L 217369 16798721298480 217369 217369))) (N (N (L 6036999 221527 6036999 6036999) (L 8316454338906252 8952244107526168 8316454338906252 8316454338906252) (L 109141 8881057976854606 109141 109141) (L 17074804303 32784836616 17074804303 17074804303)) (N (L 54345359 217471 54345359 54345359) (L 21456597831704 17344989535260 21456597831704 21456597831704) (L 47643 15347297571854 47643 47643) (L 8883537143515348 12941315307556 8883537143515348 8883537143515348)) (N (L 7610840062175368 55617571 7610840062175368 7610840062175368) (L 25954185889 27692932136 25954185889 25954185889) (L 120549 16795915315236 120549 120549) (L 17419644025020 43016228 17419644025020 17419644025020)) (N (L 45435525 23125309464 45435525 45435525) (L 8247326714725514 27432884296 8247326714725514 8247326714725514) (L 32407669449 15971289976900 32407669449 32407669449) (L 204069 26355992636 204069 204069))) (N (N (L 9293627408781830 209251 9293627408781830 9293627408781830) (L 16535055 17338547059740 16535055 16535055) (L 61017 15343269451784 61017 61017) (L 17487022118094 15961736372236 17487022118094 17487022118094)) (N (L 4938833749578622995 83484 4938833749578622995 4938833749578622995) (L 50157211 22590017566 50157211 50157211) (L 108187 14521860114452 108187 108187) (L 16271069753 15965777612842 16271069753 16271069753)) (N (L 8194894349 66123811 8194894349 8194894349) (L 11428727301 7261747114709032 11428727301 11428727301) (L 27576901 58543142 27576901 27576901) (L 199555 15965226033190 199555 199555)) (N (L 7663276583 7892177451498520 7663276583 7663276583) (L 62233285 32266313806 62233285 62233285) (L 28628523 61980268 28628523 28628523) (lf 205107)))) (N (N (N (L 99979 202053 99979 99979) (L 31321313959 30104666136 31321313959 31321313959) (L 8389164117101710 7261750335934528 8389164117101710 8389164117101710) (L 12815647313021004 15964429144072 12815647313021004 12815647313021004)) (N (L 7085579 219505 7085579 7085579) (L 48588437 58769436 48588437 48588437) (L 126663 16247762769928 126663 126663) (L 31254067 12938336296974 31254067 31254067)) (N (L 40184453 14044987168798 40184453 40184453) (L 129725 32253730846 129725 129725) (L 66435797 29977296946 66435797 66435797) (L 32831083 15968193531964 32831083 32831083)) (N (L 25946308249 17343120734272 25946308249 25946308249) (L 60657287 53565516 60657287 60657287) (L 27577895 15971285258290 27577895 27577895) (L 208141 13081412923440 208141 208141))) (N (N (L 43324037 215375 43324037 43324037) (L 16103487915146 8880226095370264 16103487915146 16103487915146) (L 123597 8881056097806400 123597 123597) (L 8882986311862476 12662652035080 8882986311862476 8882986311862476)) (N (L 14041895736452 200059 14041895736452 14041895736452) (L 12944004434068 15420031537180 12944004434068 12944004434068) (L 56994505 15971275296780 56994505 56994505) (L 34021435093 16789066016788 34021435093 34021435093)) (N (L 10878118077574 30115977312 10878118077574 10878118077574) (L 98881 8458839066191902 98881 98881) (L 59095713 14522132745252 59095713 59095713) (L 16807942717 64045172 16807942717 16807942717)) (N (L 87715 16521179750484 87715 87715) (L 31325522569 17483246402644 31325522569 31325522569) (L 15194165801 16246165788732 15194165801 15194165801) (L 215325 62446640 215325 215325))) (N (N (L 43848327 207763 43848327 43848327) (L 12867087 8883524630278168 12867087 12867087) (L 6128983214411523092 8459670947676244 6128983214411523092 6128983214411523092) (L 33349223 8383657542163468 33349223 33349223)) (N (L 73357 42807320 73357 73357) (L 48583321 17070915889180 48583321 48583321) (L 38427 14524542906382 38427 38427) (L 31780455 16789606033444 31780455 31780455)) (N (L 7612490269927560 58769443 7612490269927560 7612490269927560) (L 25953925280 33330098216 25953925280 25953925280) (L 120551 29974093862 120551 120551) (L 17077956207 24739082276 17077956207 17077956207)) (N (L 10351220159693830 14039194286104 10351220159693830 10351220159693830) (L 14649955853 32264740936 14649955853 14649955853) (L 33483510473 16795923703876 33483510473 33483510473) (L 202023 32798468156 202023 202023))) (N (N (L 52761223 204137 52761223 52761223) (L 10633247847371814 14041341775900 10633247847371814 10633247847371814) (L 42519 28361953288 42519 42519) (L 15195757161 25538100236 15195757161 15195757161)) (N (L 47001235 26894700572 47001235 47001235) (L 13081980261530 8455815409192990 13081980261530 13081980261530) (L 8811378329097370 14523739169812 8811378329097370 8811378329097370) (L 6777679273082794040 25274906672 6777679273082794040 6777679273082794040)) (N (L 9998691925767180 66649123 9998691925767180 9998691925767180) (L 28642218693 8458290652551208 28642218693 28642218693) (L 28625445 28366627888 28625445 28625445) (L 205711 6627328632320038 205711 205711)) (N (L 14107824679 8947708622027800 14107824679 14107824679) (L 31867640517 30120394836 31867640517 31867640517) (L 65919723 64071284 65919723 65919723) (lf 201017))))))
set_option maxRecDepth 524288 in
private def branch1part0 : Prog := (q (q (q (q (packedGroup 6 0x357a1a58b5ce4e3b662d33698a3e3aa62cf08682958b2c64a16d86c58b1c9662848a718b0cec687a8a718afca6619d9fed8aec24623762b725ba2b32dd8e018abca52199a1c929bc96229b627718da2758aac90e0a462a7299866a7fb62a328f88dd8a7ca12874622b407902e46890d63e290d288a830d8a6c6622948ca6143869e40791a23e2919e0c389123b36117227a1158a5e1d209690da0c38f9f40d8f9d8a4c9fa3aa628f284896a87482968a2d0ca8a1d16a3da62833758dce2b7619b468a199859e1660c3627f18f8ea989eca3689dce5a3aa6273407902e46890d63e290d20c389ae29c615f857919d89bcd6a4039147455914588eca52284a23989aca6219c832a27e8ed9883e20e3e2626720d8ce9898ce623978add87dc8a63978d453d7c89e3d74f9b3e6a1f61a75f4f13a9f4d897ca6239986763b9625b2278a3a23748d722788dd1bfc6fe2356257283a25329290c229d624f78a868e780624b05681dd891c50e1a9624322788d588fd0d6434611f2908bfa348a11d88ec96a87f8a713d9cf7a3d9614f0b1825a853830d88de0020a5623309e8736252622f28d8ea985fcbaa85f60eb2d28b0e83a622b23c8a712e3d0f62e3622735e8d962b7622314386a1887c21a861c896861621b1869e4d885ccca3348add884c99e0ac620b294a209883d1a2430619b294a199882ca7243091a2866cf8a467a199871ca528716207435909e22f619f28aa19d0b5c2d60678325869c95e225a1a5880dcde87fc69a87ed0d287dd0d640b61f3081857d87bc9962ef8e2987ad0c2879d1a246761e3396a1df2908c623ab61db186a155875d0c2737619f198a19d874c96a29c61cf3b1919e468901e1a661cb3298ec9871ca0e855a1aa46288ee46390c629c618b296a189870c50e1a761bf463918986ed0c673761b71d9904f424918e413509745a909586cca1e86bc89625488be80b9cdd86aca5238da1563b1918a46391a5869c8be0a5a1a3424918e3d9619f2948e36855918a4638f8e469a19b0c389123b161973998dd2864ca6219b8ed9863d0924638f8d862c98e85c618722f909645a8f7e0be61832d28ed5805e016462617f3748a622e48ade3988cca3b5617b3528e8985dd0d63e64f7b4638f7985cca362a1616f2518e2185ad0d24359171859c69a858cf8a857d1a2407615b2988dd23b6615738d8e89854c50e786614f0be8f8a4688f75852c26e7fb6147374a143366a13f2608e210e4c0720e4613b28e86fe236613716889760a661330518c912d8cb622d7894984bcc123394e2f0de8b6238b612b3f98fa1849cb0e2f361232c48bcd847cb0e32151234488fa5838cb5683860cf3a78b1e3234fab8338fa9820cb5a304a0820f550134499011846cb4a339611728b88dd844c9962f18e25843c14a11f610b1b287c21be504742f904582eccfe82e61071cd8049840c6ca22c86f583fc3662c1838d83ec13205760f722c822983cccfa31f60ef33e8bcd83acd222f44e2f03383d1387ce1e2498e2d43ed15643e60e70b882de01260e303183d53cbd1823cb4eeb3ba8015837c0c611f8abe0f560db0b78605835c36a14860d32c98c81833d15640348033418b851c8c6d22008721832c6ca2c088b21be60c73d591563cc60c325f88dd1ffc7fe1f989fd82fcf4e3f9d17a3f94f730a68f133c48f71453cd7208b8f0645360bb2f98b3a82dcc363adcaa6443917a4374ea73a989d63ad60b31b4872182bc0ce25260ab2d28bd1829cb4a2f3514b4108eef4499149149c1e634e837240e8eee3f98525828c0c60f3609f3cb91234608fd53c2cf0a4484fbb45e8fb93efd10e30e4ef73bd8fbd43bcaa63c290ed826cc7e825cbfe30089fd824c01a00783ce2af847d823cc0611f4fef079851d3bfcefe3fb608b1b4809a2cc8719821c6d20268b321c74f5f26088e13c1cf063d74fc345e8fc1820c02a11f607f4478f3b42f8f3981ecf3240fd15640f60770dd809a2cc83b581cd11681bd1563ea606b2bf806a0e54c93304847d322cc8a2ab8c91819d1a23e2606316785a2500605f16994295a7d69e2df9761816d72e5ca8d5e5c2605705489fd814cd422c48dad813cb5a2fe8cf5812cdba38090571a8916645a90252f7d13a4154bdb2f78aaa2f65c5f0fd83de7175e83296898e2a1477b0da83660db9e811dac77a1da8949811cc1233a6043183a03f39b8e6a2b75fff7ff833680ec2d60124c0b3038c0a27f603726682b580cc99a0ae602f431a02b4639091809c2d6055602328788ba807c2f6425916a3df601b3dea01746390c5421c7921f24f0f3c39085804c5be803c2460ad490724489063b1600b3998edd801ce5a3ac4cf371b9c7e0ff9c8133bccf22af8ced800cf8a4688f61180cec60afcf9a43591b10aac2be24a82a917fc60227e85fd7ffc2760b483357fecb122f25ff73128c6e2b75ff33138c722b75fef0b683297fac5be0ad5cdf29289522818a71716c3660e45c0b71680620159c09716dcde0149c59) (packedGroup 6 0x434cdd21718e2238a8d7a85f504f41387553daca4a87490d243290d645a91723daa3c58a7ca4a8a74dff8be8dfd8fbc19e06980498c5c97628aa3158f1c97616980e22e0a3c58fac26e8af4a732928a718f9c66618063e31759e318f7ca56096830d508d42208697758f6cc9634663d72de8f898f4c2060ac469785786958f3cb823804e57407869d394ce563948add414d16a41463cb8a2828d8f0cc568f0503725c82993e1d0363e163c78e982998f0cc422b763bf09b833a04782ad8eece02457919f4688a524678ec58dfca5a85c620b16786993fad1563fa61cb85a8e01852ca52872576388288f223b86015d7cd8e1718e1d509c9868df48bb22588b90f4c3d228d829e8ef969a5cda14a8ee83d228da3c2509898a2f6975e5d897862dfa3c55d7e3be0f48a365cda14a8f09426262975d509ca5a5a68a8607688862f6975e50997625e180e22df9c815d7cbda5a6a3ba847975e2e0a3c71759f418f0c5065a663bf22383d18eec59e1669425858ca568584f8b29586a24079026468916a3e291660c3a3a72448e018aecf7a408614b0f489922968a368e9611f2de9f71800cb7a2e0975d586c7261d85133459916a44c43d30f497491ccc98285243d31cc961a0f4895225a941e28f829d0f4c3d25cd87328ae82c6586969a3638e5a5d6a15a195a11e2658a565ce9416038859a096a0020a6611f3968dd22988ed6386863e0a7a11e3a962bb198a38a50547331cc9749861ca1e861473358687322548d8e267a2ba5d1473358683d25cd87325a663b73638e218ecc6e27d547332678d8e396863e171a2ba5d187325d69f033748e211ccca12295927249e9f025d38a72432916a41490d2435913e43091a24678f8a14482c6198830e0c4825224389120608ece3258ca25d08a5e1cc893e20f89d23ac8c1e3478b7e21697391ccd27249e9f025d38e262da8a5e3478c1e3ac89ce290894a5cf87325cea38f1b88755586d61a5d24f0300590be3c0561b58697518e2ca120b1a297295a2958dfcda68ae4c930df8c91881cb0e2b7561f0968295237c89e28f88dd586c3d25cd969a584c59e196a38d583c2060be53df225820622f43d30f48a360a793dd45bce02328a38a45b53df0f4a37e5878a368ea93de25d960e5a6859e396888e5868b7a18f8eaa3528da6381961245c8896287821a881509f435909d8ebcbda79b63ab29689928e9c3562a1637f28d829e8df507746890758dfd7365a6a37e16797518e8c65e5d6637f5a697368c285d68df639f2948dba8e7608f0dfa08d89fca360a7ce5a363a27d0a3c29e23c828d8c2ca3629683428c2639f3298d1a3b3a1e644a43d318f83d18e6c9c226a82f98e5c2968a19025852c89e85246ff22786fd84ec89e84e639343690321a9638f141a3718e2cd1a44dd13a44d616f24aa16d8e1ca423188ea18e0cdd62e48e19830c94a3868bbe1d043d30f4a0c25826373292a371830d73639686760b68606182a0c2396a15a5d460c38308e5a19da15a175969a167a37f1419f45830c38229882da19d826e0cd814a11f8c128025f3f2278a3e369a0c10f4d75a0f497367cf96098ddd0d2435902e8a8636b795868679362a3141865e1a85f033a99f02388614b362a2a17cfe36a5d28a665a697527cf859a85294157cfd69a7cf8a525058506197a3757cfd69a141865e1719f3d8dae36a5d262cf257a2cd8dac2da5a6a36a165859a5d4927249e94162679eb58aec89e28fa2b97adc26e299833a0c982ba0ac819e7ad637787ea29d8daca121958a525a685061a8902e43590d229d4cf37bb842a33c5f033158c428a05eb708ca2f53f4d0363f443d30f49759585c5061a943d35a697368dd83d21978a52585a2c643490d640b9c8f167a3690f4ce5a0b686060e0865e5a68dba2948de68de85d65d2859e259a2c643490d640b91721a88e0210983f61039c8e7c09eb602f83d201f8aaa0ed637b299a14b0cea1498ddc656294969a16785061a8902e43590d28b197498dce1fa8b1636f167901e8dac5061a863672908eb18d8c46a1836003800830d8d7c21a0be635b096a357196a167295a1658d4c89e8ae634f36e8e36197a1cd8cacdfa462e32a462634b86f9021180ca52180634725d8a2a225821a35788be8d0e2fa37e61cf294a1cd8cfcd4a3aa6317225821a8c5633b092823a01263372dd87618ccca3e3ac632f08f80498b0ca4a2838e368b0509328690918cad18e458509338d8dba225895a35790918c9ca1e086825a8694603180830d8c8c9860ac62d7298a2d58c7c9d627686058c6c8968c5cd5e22f61630c3a1621a86313296a3098c3cb7630c9e618c2c9922a16307857869d8c0c65a1a662ff047a031424c8be424909e46390d645891a64658df23b08cfe3a062fb80a91618bdc10a03d804986acdba86a62f322586e222d62ef4588df98bae1e645750a746890a624562e73768dde2b762e3401862587ee1fa1a848df26188dd40cd03640c62df46b908344e90818b6c21a)) (q (packedGroup 6 0x96ecbb62b765b726785d20ad64831c9a48196ccb3282c605315fa05216465af25182b996ad08243365a709b82b9968c90e207659f0e98049966c6563258ee5965cbfa321608325ea081964cf7a0bd658f28c9e81962cda61bf65872d28ce986dc6e2285a1b622e65838d088bd95fc08e1c6657b206a2de3b06577251832995ccbc21708e1d95bd0521d662ab1d9876222ca2a995ac7d226e8e81959c9f220165632f18bb61c6655f3968ea1956ce3694dcdba94d655719da54d954cd9a1708e21953ce663b6654b3b68ed61958c960c58822951d0823e5654339689fd4f7cd4a4f7653f38d8ec194ec91237e65373288ec194cca263de906a0bd87cb26f87c994bc81a94ac9ba3b065272708ec5948cbe62b98b8a30ea51f42f90f5946ce36945cdba3b0651317e89fd943cac236b650b0528c91941c8b237c650336e8ec5302ccc63b3483b302883a1eb64ff1f08d1593ec6e293164f736ea2c193cc72620764ef2e190aa43d64eb0208715939cb1e32064e31e889fd937c14205f64db85d8315807ca2a086a01e8c564d70f5845d934c6668e264cf09682c60c264cb0b68335931ca06357a02f737a02e22d64c32848a720b1a4bf430a0660c261db28ea1d992ec6e222e87c692dd07242664b322ea02a92bd0c629c504f28586e241388b992accaa929c81a3438f0f3c3913d928c276012649f36ea49b38d8ec5925c2da0c964938e68e89923c9962f1a2c78b18789922d1923a264870358291920ccaa20962ef2578d5e28688be869a02a244a2ed448dc5a448851591fc792207647b2bc9c5991dca06357a47329ca02e22f646f09d820191acb5a0f564673028ce9918cda6890645f239a08a164645b3938edd915cf0242b645384a8529913e3de912e17646ca4473298ecd245cdea24564432c5871990fccfe20663a78a190ba25da3a68b3643b25d821a8c5a1a20a4517b070810e45e642b90a8df190dcc3234364272dd8765908d0ba908a4261b78d4a23964333ba8f4d90be16a29e642b2428755909cb76381642341490ba2dd87562428e01907ce4e3b563f31e488198b1c93e389628f41d881988cc982387a2422358bb688c627389088d6092871988cc0961c6622b3298ec1887e0de05861db260820686bcd9a235619f04c8eea3fe47e31f889fd853cca2206611f2c58711842c3aa0e9a0b142dd0b62a960df3bc8f31824cfb23ce816d820ca2e2a1606b8a2a29d817ca3a260a05d01ec07a02088d9030c0c2252605f366a2411c2c70a890602332a8d15804c206238506730c87c620690764195fff261a3f1434c99e4345c5f292a28d468ca4a89c518f295a14d460ca1e887517f292a22945eca667ff516b225a021459c512847515b281a1ad455c61a86743932c28391454ca2a876513b292a2c5449ca6688c51130dfa0dd442cafa84251070dfa08143ac59e81750e70fc9c5d3fbc3723fb50e30dfa091437c36681a50d7261a0110c4ca560c44a7b2928a79148c372148452b0dc8529147c372147446f0db846d1bcc6ca1bc46f71b286f51bec6ca1be438f0d9838d0e5c3660e5481f293881d22fc89622f48b722588b529dca4a29d4ec72948ec50c6ca560c6430b29583090c5ca560c54ecb2948ec93b0ca523b04ed32948ed120aca4e20a48272938825206ca4e206482329388210e2c3660e249c743589c5416d0d64164ef34558ef13d5d1563d54f1f4558f1d400d1564004e4b4608e4942ad18242a500b46090093d4d1823d44fa74608fa542fd182444507344e90713d1d16a3d141ef45a81ed42ed16a4594f4b4638f493bed18e3be506b46390692fdd1a22fd506346890613f3d1a23f3501b4069105412d01a4124f2342f8f2142dd12642d4f5b4498f5942cd17a42c479b45e87993bad17a3ba4f4345e8f41392d17e3924dcb4548dc942dd15a3724bf74428bf52a9d0e62a950b34378aa542bd0ea2a950ab4388aa5271d0ba271506342c89c53d2d0b6271491742b89153d1d0aa245479b418879907bcf4a07b4efb3d181ed005cefa0054ef33bc8015906cb3e0efc36a0ef4a6f2928a6d0c3ca560c3641725a8a711bfc97e28e86fd3b3ca523b36183298a1818efc99a8ef6173298a171832c06e83260e30dea0e1843c37e84360a30dea0a184cc37e84c64132d6a045802ca6280247131b487111c7c6d21c74d472298d45080c8aa08043b70dd83b50f5c37a0f54a872968a850f3c37a0f343cb0de83c90f1c37a0f148e722788e5236c89e23648e322788e11ebc6da1eb47171b487151c6c6d21c647431b5874111fc37e11f483f297883d3b9ca623b94ed72988ed53b7ca623b7433329983310c9ca660c95fef2999fed0caca660ca432f299832d3b6ca623b64ee32988ee1903ce4e85661f7376a1f5902c26a0ab64072658bbe3894e5f3988e5e334a17e8898e1d0cdca660cd64033dc90d98ffcbbe38663fb8ba8df9860cdde86063f7310a2e58fcc2b20ae82368bd42d729982d58bec8b26c861d32c68bd1) (packedGroup 6 0x23a890e29ca20e0c367c7328a7c23b088ee2428a7296a88199f0d1ae46c908288f881a23a8a718acc98604282420ab60d72ed8e257cdcd3a8355eb30208b161df871979ccc062c9848a3214dff79c9e123429e6505fc486022817d0b8ce4e18d82e23ab8ea61ad85428c742e337f82e228f867e7aca6520b8a7fa9f08a3628086368b58db29038c661ad859616ca7de4b25eb318d86bd37fc63616d86b50b8ce4e18d8eaa0b8a7fa9f08dfe4b642e39fea7c22b486363938c66a0082e137fc636903a7fa9f0a2d63938eaa37f8dde3b78cfa9f9a7da9f192ea1ad8cfa2b48db216585421af8cea0d7885a4b2a2b27ac9f8a7cd840e495678f259a78e29e680744d90cda00c5421ad678f9e390cd9ffc7462f267fb0df86360e085fd9fccb222ca8ea59fad5822de94f971bd50a2dd94f9714dc5210383f61099c4d714dc5210683ea71b67c318da7f28b58dda377a7fa3688ea67fca7e9714e7c271467fb18d8e4e8b4600370f9dda0f99db55a7d69a800969e5e167f722c970d9fcc6368b58e4e3b7a2e62fe8c129de8ead9fbc01a00b824d9fac67e1af86b616da65137fc51a18d8e4e37fa7e38c78ead37fce4e3b78bfa18d851a37f82e19f5cb260ed4dff18da2d63778dda36c8e4e903a7e23ab8eaa31e8c663528da69f6a7d60df9ff21ad859616d92524b692ba4ba92a64718b7a2858dfe08691f59f9c5661ad67e318d851a8c767df49492da97692e99f6c5b21ad67d7146863617f67d3284a5d99f3cb767ec67cb0d6a37d9f1e6ae2f367c31009e85976c9662dea1cb8728a710c0cb5a97642f30bc89ae0c067bf3aea6f651167bb2598a719edca3e3158d9e3a867b320889a629c67af19c82759eaca0a29c67a70de837611767a3024809a236679f2b18ad233a679b2ab8ce99e5c3d63778b5a3b967930d1a2a590bc1d673d62b3259a42e8ac678f44d8d150b8c5fe18182e211f678b2838a719e1c3820df85fd964e5923e3678325d82959dfc9ba206677b27589da18267772d883d584ec97e84e63ef30087ad80ec08602388d909dc2768fb833309d83320cb827a80e677304380fa0126193399a1919dbcb8a4068fb59dac3469d5676719a82da18167630b6832d9d7c92a25087899d6c25a9b2675719a86bd32bce4632b8ec109dc2d209d832991cca0691c675399286f191bc2d291b674f0969c5d9d2c59671767472908c7a3ab67432e280ea3c891019cfc792208673b3198ead92ecca23b364a309ea4a1853c7921c9a14d90fc79290fa4b995dcdba55358b332a98b189ae5762a1892624aa2699cdc5960a5657727689d619ca57619c8ed99cccc963b56343357a34137fc95a37f88bd9cbc2c68f7672b36ea3459c9c6e279763438d088b59a6c1969a6831992dca161b8a4b59c8e06e3cc671f36e98359c6cc6612c639f2dda39d9c2c9669c2671731984a188dc25a88da3dd9c4c9aa29c670f3b3a1eb87a8a719c2c95a25d94992d4cb522d389499c1ca0622f58c3254895e2559475527d49e25a98c19abcb129ab462b0e38faa18a66d39b48a719c0c6e222e63fb38da3fa3b166ff36e980d9bee61637e66f736e944d9bccdba60766ef007847d9bac25a590608f124a08d2eec1462ee66e711d8add43bd0ee3ed66e31d49e5d806ca1244ea01a980665399497458fdceda3b78dda8fda2169b7cda23a966535cd835e99466db1928ea59b5e2868b366d346790c186ecf7a86e66cf19a86b59b2c21a71766c796a8825994d5165cda65250566a33578df9994d74a9a8a651397cdd23b68e5e3b8617f85f8e1d9b0cb560f566bf36ea6bb199a44d9adc14a012511305291119accd8e38766af2c38ea59a8dcde4318f7a287821a096a38a717a60219585969a866ab308a455834cc0683466a719997619a8c6161ad669f03885a99a6e546209669714c8add9a4c6da27f668f18b86b59a2c1960c2668788f9cdd9a0cbb6387667f251833599ecb4a2c48add99dcc16054847d99ccdba37e4bbb2ab847d2e9cba62ee8add99bcb1e99acbfa2b7666742b90461bc66633998605997c5a62de8e0588ace3688a665b30c9519995c40a7d166530d19609993c396992d04a3ed66477d988b276166433378cda2b7663f2c8871998bced63b68c96195a62e209663b2dd896e36e8a521e48726328881a41f908298391ae26c8ec198dc2c60c347431d0894992dc8b692d87d994bd07e46aa52d983d0ba4148f4638087620948596983663316f82b998bd08a3e7831198acf4646a66279688309988e0660c4661f2ca8711986e01a29c661745ca61388f8a71983c0d60ae64933dea1be924660b26e87d1981d0ba414a429980c2c60be65ff040827296d63f7315a3f597ec79241865f73738d4597cc92625182ad97bc9460ac65eb2ca871d979c7268fc65e32678bc21748e2992cca0625486e292c65df06a8049976c0c60f565d79598eb1974cd4a3188a429574fbf42c8fbd973cbea41865cb8838a71971c11a0aa65c3393a5bf3748ed5))) (q (q (packedGroup 6 0x6e7c40e5a65b6f0189a39694c67e6f99a516c7e12a7165a536ea867e6945263498925e8bd5b172c6844e01f83b5110c4426665b0f6ea9b2a1a29b6d6bccfb23c880e56a7c0ea69bcf223ec5a5b2af8c8568fc8b25705a2f155855a14d855e68b99ea68f9a6e01899a32c199a164dc1e634ea451642d90a64d840a6a7590b103990968cc3da68b83de1039a326669a596bbc79238da7c56a1c06204c9a3b66b8395647da86647841a6c5598b6629b8d0a9da7a6ad82a6102995166ccd3a0798529003c63a00359a334e81e606ce4520e5400f00399b214e8a6229981b227889de1815607152860d06cd60619e400f6ca800e06c99a26bb83de68e5aef0039b2a6bb99a30f683ca0f18b5602f99a26a7990b1099909668c3da103840a6685adb84a83956b4cb5a0f25abf14e86056aec5323515aab2d583c96a0c0c60f1591364483de0fc9909644d9121029a81699cbe630e5a532999a5219786665895a532988a665928a5e298865a065987168ae12a3fb5a1b02f83cd675c0be0f159b300383da6ca9b6e10784220fb99526f6999a6bb59a365480be0f38b566f6599b02f97032d583cd06cd702128a852a1381b15c0ca5e298a86281381b306c97026a0840e6b657030fd83de6a741b36a19b160fa9abd003c1b2686867e2978a62666800e4048fde5c09b29003c1b219f861e06c99a219f800e152857a7008622668863a27889de39f99b26fb400f00382ee68a59b3122860d668da1a06c867e0038a5e29899a266c99d65c0c51633e8cee6fe8a5e298970168eda821339aa9675cfda81ba83e0729a2d66cc1ca68e59a318e800e056849e68681b219f8a5e29899a266c9bfa33ba84e33ea856a0f8fa63f585166ca59b366884da6ca59a319f99a266ca83e3e98fd62978a621458cfa33b99d65c0ccaa5c05a1b06c863a003815a0e684b216c849e6869a666789a521369bf9694c1326ada83e3ec8f223ce80622978a5a6ae846664780a603a81621d187b26945abb0769a39699e83a052a8721155a5334b889168dc0a603959bb5b1866657b599b18e9b8d651c5ba8ed56071ab9a7957ce06ea0f52531d1889106cd5f266e925218e800e056849e17a81b25819ba957cd5f206cd9ba494863a003815a2978a6612c849e65199ca6ae9a1a00d803e06c85ea68d594768e85ea694994613184d26999a320c099996aecc060e08a5a29999ca0d8811a11584662c38b569a55a376519a35686e862a138459651d9461359a19651d9466c35a376759b9e1349b1d672ca5a29985be0d855f357c925218e800e056849d57cca6657c8a625b9866666e99ca17a9a51672d25218e800e05684b229696da29796d229896e629995f21998cc6672a71a31a96e25b38e3628387929f08ec9672ca5e5b48a625b98cc629995f20658cee07299d566ec63a66a5703329970166be722057598b6db868e6ca525318e89e22778a62299925214e9955494c63a27889de4949be61825253662839a0eb837618e847266a854a14b85ea66b99ba494804966eca5a24e8a66247836203d82b566bda4e68e868669459ab27889de2988a6665559930d89a79662c39a5a8596738d9761655c67a181594713684ce672a83a6b4591702f8b5a0f3590334e8521003c63a6caa866003a85e015838a3e88fba66499022978a626458c12a138cf62cd9aee64fc0aa0ef56072988a66197865a5815917a199bf9640c4a21278a5e299990205081b203181ba68c84b668d400fa199b2a6648a5e299800e128849e640814206d81b264580c612d9911640ca5e2989902813993e66b84b666a593f12f9ab9640daf212f99d5003e8666ca800e124998a63b8a5e2988a6681399661329956052a86d003e8666caa85e66484b264f8fa23ee8fe600381d265158f72988a6619f8679003c146a13800e64484ca63d81ba640400f3048a5e2988cf62cda84ea1c9aee13284c667285ea66e83be003851da1cca5e299a86f02d81b1a19db2aa1ba86564fc3660e4838a0e3a0fe01a8af22bf993da1bc4da06f99e19dbcaf23418b3a9db838da1acd062ce8b8964fd93e6f268676ca999212784ce1369966a0e99556f9ca6229986796edc0be0125a1b13c9abea0e84fa66c593f64f9a1a6f99bb6234a80da18ca5e2988d2233b685f6649ab5a16ccfaa054c533148adda13ca5e298a84da15da821329a85a13cc12a1368532978a623048b4a33d68430b18a120bd599366481d6a10684f2d68cf56aec4ca6ae684b39f9511a10c39a657848668d9a3a1309a66a109a39a11ccfa33b684312f84b66669a322d6a0a1a0fc0620e2683b2978a66a0dc14a03181b1a0cc99e38a682f0159c5981ccafea0aa07230e62672fe8b5a349a265a0ac0627166827822871a0208465a08ca8a2a58c39412d04a3c9681f3318ec9a06c94691a8ed5a05cbfa31f68132608a3e362a241a03c77e2c580821c762c7265a2c592dc95692d680b2c38b1e3866803258a7899fec96229e60bb2b9a0b99f9c0c69e567df) (packedGroup 6 0x37b875590ac8b6426a02a2f7916290a69a32de8df5415d05637e6057399a0561828c1730587ada67d0ba94e699b1b78755a65cc963b8611725ea115841c90a8fc46d71b5a1051f5ce8226e87d59c0c74e3d1656b41aa1be95a504f2858b769c0904e80a890a458a2b5a64c66630b698f3cb8f1991dc65a14386a28589022270a475a62cd4a91469872c38bc9a60c662607697f14397815c6c5061439719a5ec88a5ee69773578e89a5ccdde3b9696f199a49d30be0668798c2da5acb763466967393a739a58c196a2a431b065831a951a8a9a57d082426513337d913234369172aaa915a56cac62b68de290269572ad8ac62f260e3115a0e2119620f2b186d62b486da8836583256a581a54c5b21b1694f8798ecd73cc7761dc9cf196cc09a96c694b1c5871282280822c58465a51cd263b569439fc8711a4fc7822f6693b081a9370e68591a4cc3c60f280ca2d849a71dd807a1c647db0dd837e12747cf1f389a61f668cf11984562d59ff92a1c66ea338a85a4bd43a16996b1a4ac39a12c64431dca441a49c95a8c6692317a849d300cb223008c7d1bdc0722c286f64118fb2716691f127a91b3018c7da45cabe31f691339f9fd5a43c49a3226907116a8ca11968f7a41a8f5a42de7a7868d0679b69072ac8ace31f67c31e4a549977c792331a7c23b341a3068a5dda30cdba199a8c1a40c47218268ff16586b5a3ec18207768f72c78dada3cce4e3ab68ef19ba0091edc7b6469a49da3acc462b768e73529be5a38c66e1ae68df16c86b1a36c66e1ad68d736e9829a34d2d24b68049a33c92695347b786fa02a288895a35788b61ed920d80bc6e280b60572988e668158609917e45e23547b71ed8e81917c97e91768cb02f83d5a31c37615f68c36628ec5a2fca0a905628b587a28a90568bb3528eb1983cb7698368b732aa8aa3c38d1567ac50e36e8ca619799e9a2accaa9cf634b8d2869d9cccdb29cc604b198a8aa23ca049a2ce54620768af0818d4a16468a3819a1e6a28660b26aa609a2acdba19886a2858901e270919da29cc323a168a31988c2f94089c28f74c2730b8c2642a689f819a1e60c489c2940689b25d85a238068972e68bb289867eb36e97a997bdb1a6f18d066f7640b1b588a22525c6f9fa8b8271b610b05c8176012423726182369025cf38428465730c52e080426b73c88b2730420309a82017e9c92697b5fa309c80d1762dd8a7e888b27e9520f2258a163d2520b482920e012628f47d91ee0124aa73288aa634688ea8a3912945be73e3c38d192a9cdba45b40f3091a88903bc52a3bf8aa5000c0ee00080f137dcdf623b8e05a24cdbaa23cca23b3a2de9cf688b16fa5c5a21d22e48d804941bc79230c8b7641b660730c8b761e48726929506f25b8a2235786e2981906e1f16883285a7019dbc40e9db64fb258a4f9997c97699761b7255a1b5413c9564135b0f16c9b0d980c6469f6549f9c2949d931c9529316553260a551226ca1298041ef22681ed3bec89a3be479b1b38799455c2c64556723298a721a1fc64a9a548d32ca88d1a06c0caa06417f051817d0e4c98e7c043670d98391442c066442509329490910cfc26e0cf5a2f25e9a2d9f2c9929f2626b0d3a269a1ece5aa1dc63e8b4687314ca1f58b6ca2a8b6686f38d86625d868673e68311a17ca6e4339136347433f0cfa2a5a15cdde376a2628858edd20ec726206414f27f814e20e50671e48a224194d43164857e3508dada14c2da2998e5a29089fda13c33a09b82ba0b5a2f59f5c79293c672322886d62678dd2252624f89386821a19df99a5cd8e3a965bb0468bd191de1be3a0645325e8a2e890643f19186c5883cce620f612b06080d6077608f27e8ead6caccaa331939d439dc526ca90e67a3840a71d604f244830d700c64e1b145ef17b89fd6fbce5a3ab5be731986523a95b2b7149c827a883e67bb5b0f0e684656c2cd8e26785c67c05afb4dc93621b893896adc5a29e05a7b18e9a530e68581693e81631f8bfe3b55a331c98a2625c86e208688ba413908e41da43d68bca2e23648d3234871d460cba296e4e9325791813a1ce8626a8e9167ec99285c59e3259a475659c2c6659599329da20e0c44c0b3e791b6302598b26a89c28a5596f6aa89e11c8c08e2c88721277c00e5cd82a70a989de66259530e0837e183591f051a08d642cd462b742a70a9990a1779a7a6ca9afa06e84be678590b2779b0d2eecc1a2b749df19f8a5a27785be2999991277d96e6ca89de0a99ab610299520739a31278d90a64749df0a9800e27889de155808a14e83b62ee860d67ac6a28578ecd672d1a21a8596f0039699657c08a9f559132ab83b563dcb1a02283b50a9c2a619f9be66c342a769499e263d9bee19f800e2968a660d885be6ca82a65a658f763d9a2e65758f76fb98f600389e2277860a181a83a14f99126579a4e6fe99e9644c53e19f800e07099ca644996e6c299fa6fec2ee545591364496996fbd8f627889de6afc5566af5bdb34e8529)) (q (packedGroup 6 0x807d552042a9265184e07259a78a432905242e9552042942a26180f209196a2222978a2e08e063808d4a242a99a23856e71c9819691d555304297a655482c6096a01e04296e65e564ab41da961807e01e90ea31605680d6423a066a3e83095b9e0825b955535b9887a04296e6956956622188625558c32554a4aa556655b22396e75b9810a5e656e704297a69e8a9955b4c9669e290c287996de5b9a55a21696d1a75c66661169cf0429429a70c1969cf699f8499e6da65c10a54a6927042952a50aa7a3259a78a430a0660b1825a8e2830a1349e199e0cde62f69e6e2dd8b825b76297283a2958a2ca0e8a266a302d8049931c95a9a8642319e9e018aec69e8ae82fd8f4c25a5125cc39c4a501147c67e0c1851d0b7c2de7305cd31368ecd45dc63a5a6410b734810a45d8596167a9ce5b089925d5a3570e6811a0aea07f119845609ca6c1045c11608f82a945ddcd245d82c6042a07e19686a2407a0660c4819621897f5831dde61329d2581fc10a223850e609514342c9141734dcd280ec10a6065cd3734810a45d82c644e90c2819865a0c38312094a03a165859e5b081965fd80f2a22a2fe60282065f1a4b221397dd80ed17644e90c281982c61968312042a372065850e644d7f62199825051c08a0518486644847d734c10a45d9b1f087944945dc10a5524f67094a9e1147c6626b6420b08aa0c6058410b3d9820a0429b1e0b1861a147820609197fe2568d5e861451f3d9820a042851e165859e0aa811a5ad451f0428f666c7861a0b19cd25ff895a357a03a37e851e45d603b244a355734c10a0828f666c7861a0b1a03a73480f25ad603b352865a792e99e1a65cd308289860428f666c7861a0b1a25a734865a141a8660659e4321997e96c7cf66042953d3d9c20a259a78a4369032431a1be3de90c28198a0e6c782c6186a01a0bf82060178f667909e4a357a4c63a28e8638f8afa1f0865a0c4869e04c850e058a07e30e5e4ba22a9c5790c596261865a8f44f676c7861a3d95b1f259a78a431a02a2839b1e0818246a4995396c7de421679b1d790c9669e290da40c865a1a885066c7e88a53d59cb2dba4553d9c9669e290da147d0328c0420b042820a0b1861a147a9d650f451f0828a2a18682c6259a78a80690c643682063de90320bf815a0879896165a062505863a0e69dfe127857e1a285ea78d421f196a389082c10a54f93b208289669e290c2819825a196831606582172199535083cd86351420b6728de619f810a0828d5e79f8216168a2ee78c821e08385d615085660f69e22770838a3e88fe6147420b0828216550953a25d825a1688a3a54fa78a432a2869e0820684ea42254b42174ec820b1869e4e18e94161869e4e19f8de6168897678c8f66175855e14d8556085820a0f69e7e7889dc21478d5a6c75e3b2bc8395672c10a73495424ec85a2096897619699ca54f5cd31869e4e18e8c8a79d906e5cf5adb19e9e555bfd5ba1449501042c88e80ea9fe9e8810a54c9542357a42a221952d042e03aa7fa03a9e882c622381095a7c63a5d6506f30c974d042cde622b8d5e18696fe256a1860818212088969e0aa88ae2218862a22810a074871641b56ffa3d8c8a18e9e4941bd6fe18e906d5bfcde62f69e4278f9cd278e87c25bf506f5ce974e5cf906e5d0569f16f88863798bda6b69e4a79a863a5a75adb379a8f615085661579e1e76b9e421478afe6b667a3820a7a254e695f16f9e319e8c88e820861a0b19802218948e5f94a9314a8a920e553ab4eb839a4ea603b21ea03991dccaaa8160bf36ca99580ee0be54c888ea70a0be820954230c825a1688a2254e8d5e91d47071b8a95e979407b1c1807a80ea7a20276a2f1419509a70d3b282fc2c6186a9d682f94313e6cf9a0c360bf223aa2e30ca0be168a082186943a3578e86465909ea7086e2a8cc88650b6a2f82faa0f168944182fe0be186a35b0b1a35982fc61a7939e3214d855a15785567889d8279f9dc20798d5e353806a08aa0be14a548f1968196143a86551ed48e51e87921c98196a2c83113d9d61e3d9aa0da8ac9661988dba096a8a2662aa27430aa121806a23259a789a83c2c6186aa0da87c206a86ca1aa495897186a3015bfea1a6258b825bf6a1b2de8b765ba6a17168a235870d17e87063d30b1861a0c382fa094a3d1672c50e672656f95b90c9a84c9ae29c6a0f28a82f9a82ca0e9bec9669be6623988901da81cd1a3c38825a80c65a143a161a7fca328c4653b23ca539a67e99e85969fb168961d92ac7921c98b7692a67d7065a7d5a7dc65a0c469f32888e8ea7bc9ba1f169eb7869c4a1029dc1a67d02623ca99da79c2c6a78c65a0c369df14486a5a76c50681269d7168a359a74cc3257269cf1689449a72c59e97669c716796b12a9c7921448aa5a57e95ea70642b28586e22dda429a70c95a28588b5a6fe05627f69bb243830da6dc59e5ad69b32c8871190ac96e90a69af1d780d60aa69ab3688d822b769a725b8a161b888b6) (packedGroup 6 0x8b8547340491193eacaa6000874603c8e723939e32786957aa1e863ea509e4e7978faa79b875251c4fab0f684521129c4a770805a2c29c5a3ea862551cdc4a10e81c68314aa72a9947200096ee2dd96b95bbc0021d18de68eb8aa72a9888e51c96b52a9d6ee0b194722a9800203c913a43090c6432a06680a90525bc8e5a509863e196a9c6877830e5aa890ea6956f351c8aa600080f2396874678c942618f957a5aca9429c996a95bbd47253d56eb1c9a7fa560d0c241da3f151cd5820b1859e0008b8225b9471560c0021d18de65608bda2e09e6d560d582000888e1678b825baa9da57456eb196859e2e0896e1418f8aa6b86a1584e61240b558736e958638089aa985558736ea3b9560c0f20008b821d18de63939e6e18fa1829ab8bd551cc65a1418f8946dc5a2096896e2958dbaa288662180915e3d8a3de26c8e0284da7023e44aa78188de68f8400303c9472000899267e888e22188622a9811a56082c616f82ba09497ca36e86620c38f9e46d8ece5ef8ca25ec558351c800203c8862221888e67e887a561958255c95763d98196a244aa700080f251c8862221888e67e887a2a982c65ba859e21e99fa22388862188aa60b196ea221888e67e96115bad6f65bb96ea5bc8dba1988ca23b391ae46c908285da9ba8fc56135f2a04a5ef4aa756194fa5609c6e55c95761678aa50b7c2320b7400300094725849892266974a730c5be8d55893624800258482c6a6d888a196971a85898125ad88f28f55893000953d402c63e16fa9253d9c66255342432599891000d472584800244e90c281990c63de82c60478242081a842056865aa3e8311090c2c62668f660ab400351c961203ca9e600085968bf953a0949cde430865a8198316065885a54d400318f811e0a08e722229cc270d9e2609083da0008f1a4028625730c88a16f824319682421a8902e88fa9cd090c506143950901ec99a0908079584d6125ee560f58388d5624d01e40b97af879a23e730561351c97ae046952e58496a55ebd4725eb952e44e90c287997ca36e86623b3a89e060913a4318f7a62485960aaa9ff081a923892a841624c4da8dc57af51c80f2a79896618f97ae624820654b8a1244ea01a43190da3dea02a40ca8425ed973a05688be352a9fe16f839a69ea92289369ff5ef96a61679475624c2aa165952e44e90da40c94765ef57af18f8966396a1de624a94243190da7978f7a40ca9fe081952ea1097ae5ce87c23199e75a7fdc4aa2282aa97c85963b68ed61959ad21a89de60fc96a5a79d47250980f1624dcde6248a71a78d0223dea399a73dcde54e604b1448b7a81269af40b89ae98458932829891788c65a7955a2ba018d1951cd472221942e03c85a251c8de618f8e5a28d8886820887a78c8eaa175a94215a854215983da7979d827889dc201b8b0a68a9c59a67cda6845658b85c89268b56223352a11551ce22250f80f288885a225d825a51c888a196a58a143a1620b1953d962d5ca0b1a236081821a7cf98bd888e2229629471a66c65a6b66997819a89e0c482c64f6658b03ca58a430a06619693b20b18312065885a50d69278939e25a2fc6821a29dfd962c96644e9cde29c93c62828da61bf93bd8e1cb7a1448d1978de24e78d622351c80f2168825a222a386905a8be44e9cde26baa02888638716890da40c94768ccc65a8e29541888d59696295b9626e7f282c557f369a33155ee386157a1dd51dc65a8885473a49947255e947655f85a20b1821a196a23555ed42e73790ca8a1825a168a2ce54b547303c9472a1e989951cce0651c821e55e6927259897651d655b096a9e5381e87a03cc10a5e9810a381887a03c97998c6ccee79e601f03582060aa40f3381a01e95680f22568a1a0429cde431a02a8c68206a228872a49655b21f8e05807ce0621ea01d91dc63a5cd56db1658e0103cc10a91d97960428e0621e96da5e28a3a26180f209188d623686de5e68d4a25b810a9e290ca9568b825a8655b41490ba25b8df637c8596242a9ad5b6c24684e4c6b31a84b1554c6660c44e07042978e381810a5b695523578886956a42a5e7655b0429789554d55204297955b6c88e38156cb1c98759554e082381c10a5e6810a5e38e065548de604296ca79fa8f679d8c325e756cb0428d5e5e55553381810a5e3888a2598a0e5e58d5e80b9789518ced6a1ca215381e55a3798e06554810a5b2946261480f230c96da79d8b7aa45a99d5b2d552381810a5b2859650a80f209182aa047a9279e097895b4cb222c7a2415b2c9669e290ca42ea996381a55a28a810a78ca01e16fa9269faa2b697696d25b26927042978e5a88c322dea5da79d9e6e36c8b0e693655b381810a5e74e07554810a2958e06165979a259a78a95690ca9fa9a7250a898609182b222282525e28f461c9a7a32199791956e99638185960b1810a259a78a430a06641da47626182460ac9fa622282525e2830e1958ee23258cd65e3a5e65e46477554a9cd381c10a3819799)))) (q (q (q (packedGroup 6 0x9ec40f395b8a6d000c0f25148766000984a3e79ad9612c87e1d958472dda85d60eca12986a841514d45221c8765045c5be0454e07061a4551d9c91600080f2295983a381988e25b8766614984e26499fa223889661798562188dba6128726328a60e94b47672458766264988e03c99fa218800269c98465ea5a731d98002223979d623c0021d988865e2584798e9791610ccc6979583b29a87655ecca0a97756db92a90c1522e1f6885546732fa4553d9c92696b4767000979a5228a12519896e29c90ca41490ba1d1891603c942600097965e3a4b21b88206a2296a22e087663d980d624296da0aa546700094665e6546f2da8d0d519d48a284896629c90c241d8002514978e222979e216a9625e45453000978945ace4e87748bf08688bd3d4c15a0bc491700080f22458f523e7d73626ccc7a05e8652a4a491700080f245a8a3622388862459456519945226c946e3e788625164f9f36e896e2dd87921c98ca2853a4a695e907e3078e3242e973637c8642a2e49b328d8886514888e5198b76393a172820892651788623b5a42a5168c9635287921c98ea2307a4a5245d16a223948a0b1800224589b2617a6be61549b3000948a45a888e22189163e7983a25d825a29597b26108dba26c88625e458436209a3221898715ecc97661e97b2623583b0b198466108dba611a9d69134f9f45a897a03c8a362218da6914a55e2c8a271245c97609680f2221888e0b180022958e4e85ca58a8209a7224986562188ed68f78c963e38f923e58f9e80aa2864209cd260e984e6128a1e086a2ce1c9891622f5cd325d9cd29799862086a881734d842a58983d45ac00245a942961dc652a4d57b328986e208688baa64908d45ac976096948a0b180025ec8e06734985261d821a1b8a88245a908e428815a8198f120c2a12a0a45cd300089760b1825a8a790c2819830a06090ca8a190c63de9f3e734a48571bce4e9ed94855ecd7b2522800271b979a096948a0b180028a790c2431a0663de830a060978a0489f3fa489cd3086979571bc0025e680025e282c6096a29e430a0660c290c63de80f20488182a7f9f3d6b6c7469e057b30008f5155ec7ba4834f5337985d63d49e3126ce14e32887921c9907e95e89b23d1549b23588e625fa089522c00254a5487a158ed951ee96261853af36ca5993e2cb2282c4f675e2a38e5e54f5343a96a12a9ddc20f79de526de1cea788699000c306a66a1520008aa616f89b61858a8b4029e3126dc00203c99fa2a9a88a081811a2a2a01a60485be4eb9e4d000cf52000865a0c189b61a3a42126dcf8a2a28f6600089b60b1a2993e2cf5200085a251349b7168888e510400303c8f663d48a8a0b1800225b865a26d8b763e249b7196888e51082c625b89b688d8206086a99e6334f673d480f20c18f6616585a2513866218f867a78d4f673d48a8a000865a3d9943e9bd913a8dc90c2879a996734944d3d9e38a26d981d3d4c0021d180f23798e4e3d98cfa2dd8f5228d9e6e3eae182a619ffa3a84f530008f662dd8a8a0b18aa60f6896e3ea85a246d91ba4708a1244e90c243190ca8198f7a42e9052196a7de0c383121d887562448266098805a37c80e63c58f1a3ba8f5204ca0f6a104fab0008f662dd8a8a0b1896e1968f8b1438f893d9cf66223aa0e03c80021d1896e2a28f66218a58a195a0822238a6a0b18faa88d821a6004fab51e94893d9cf6660491b603c8e4e2a280021968fa946dc5a250f4fab25b874678c957aa1e863ea509e5e3ea94861b894993eac2c688d821a5ff4f672a28f6608794413d9ca8a03c9e1a3d985a240286525054f6744e90c281990da40c90ca42e82c63d9a38a0c39416a39a5393d9c6868c04a8b03c80022a28faa3d9954246d97b221e8992218954e54ca63a54d57b33d9953d46dd9fa54f4f673ea8aa600080f20c191b616597b271b8f666b65c6f25b8a7a433913643690322dda5c60818e4e196850e1a78d1e1858c1e509953a92c915a54c8d4a8d957b32a2954146dcaa6a578fa9234c09623449b7096896e2958dba198a8a246d915e3d889b627097b2380589340ba23e9fe54a316893b1522d4a221e94895ebd17e1a74fab03c8a8a0008faa168a1524f34fab3ea863e1d1953e820887aa509e5e54e86e254c4fab4ec896e096865a46894765504a8b223953e2a98a8a03c8faa5098002165a5c6081953a92c915a97495314ebce4e15b8466115a81a0ae892634a8ed53eac0f22a285a23ea500b786868e7934fab786868e79386524eb4a8b2a2888e54f4a8b03c8faa2a980020c18a8a40256f745797ae45c500b19e90092a2ce5a04682821d19c4a1968a8a2da875221f9e5e9fea08a436845e40ca81a1a68616a50a7f28ac87192a2de320f69e6e112843e7709de601580aa0398f163c68fba3e99c5a2a2993d3eac88e000896e2958faa5bd95d2a6093ca9bc825aa2891b64578f6226d89c2a2697b384da5021d3a6295bdcfaa553aa2a4ec56f3430a7f95bbcfe6) (packedGroup 6 0xab4815a5f5816297588723cc98265ef9002678a69dab4c6e25ef885a9666acf0d1866a8a986b2094a749a3fc2c68f7961e195a8fd975ca4231ea5d5ab2e8429e4e79258f6ac720d8ceda06caeea066ac30b68e6619d8609757dd5e75587527065fd372a9fda1d49fd1aafcdba3b35c0b0169c09a5cc3ca6b4a971aaecb0e31f61ab2868d5e86a62af199a2ae0afa63580cc5be049a031aadc49e5cd63cb8f28a71aaccd4a89e584341d984187fe1fe8a76aaf081a11589ec63e89e6aab0e0837e1846aa709b832568ecafe68e57733298cc65dc6aa319882c638d861a873a167244a1652d4cb4e2d4876a1c789822f66913a449fdd993c07299386f10b8c66e0b869036c3845a02fa7959b7c04a839a901315cc569b76a9f0cea3e9aa6ca4231ea55d97dcade2f3a03e35e853297d682b2bfa829841d076879a105aa5cc325dd6a9325aa2c1aa3c4720126a8b199a4f5aa1c66630b6a83290829d9a6c7269a6614b38da149a9fc6769036a7b319a695a9dcdbaa156247436903289164f7259a4f5a9cd6121a751431978d6f38d8a0e25aaa3a29ca2c243090c63718dc2879a1be3b28e8e3a28cb22bd914235b6a6f196aa65a9ac90a20a6a670b1861a3e6604b167a049a98c3428fa6a5f9388adda96c50e8e744a712a856e1296a5716899e9a94cdd29556a4f374a84da92c5c68846a47a3190c1a90ce36895a527879a149468d01e468917e87988ee9496a3f329a615394ceaa3878e222d38e51a8ecdba168a1cda8dca36319a8bf39686423ab4e57198a6163955feb24d891a7fa40f3258872603c66673658b0e3875e371b2a665789de36893a8be78941b32a38a9e06c514b2d5a0a12eec8a222989e627a8bb93fac7721c44fc722ca1024528d6d2a4cfc681b8fea2a46a2b2fb846da89ce2e0f380ca2525d1774584da13d9dc9745dd1a1339d15a84c48a6c55d6b7319d7275a83de75b5cc7a849dae0bb9cc5a84ea120bb9cce0f79cc9a84ddfe0f79dd5765cd02699406b01a80727656a0f079822969bc05a69b80e9463c6624636a072c58bd595ec6720b8614f30c850ea2d47d307182d20c942eb30c879228a8ca238d8a521c9a14e95e907a23e906a86f8f4a1f482ea3a363130d6a311a2cc19619683129f7a8b1a7fc2720ce81a60c949a726982a9089c1e608969e70f9840a7be69db72687527eb69d7990a84e24fa2e6a73c7aa20f69c73418d0a7f869bfa45a125563ca062828a1256364bf0b1a4be29d5a6f69b8365628ca2628a98a1872c96687269bb284a8423de90c629d596f65ba931a6bc5b60d4a43da68c96693059930b199919cdc34619aa2a61ac82529cd4a9b3ee8fe664f8a9a14a616b2598b7629ba16a37c699b37b9bfda65c0a6a57c05203a694f19d82daa4dce66298a9bd99fc14e99f69279e5a7e609e83350a1c97224382861d86353261a351a48c35a994447b11e8adda3ec2ee08b519f38d86620b1861a3e6869e244919da39c96629e68c741da1e620968bb286861a9c168a325d85a237e6223081a221a27e1e641d8cc6841e1063b0689300a83cda20c99e388686f01782ee0575ebb103a8297a6c1320585dbf7a69eba0fd9e8976cc2ee5464b6376f9d6a22c9db11d0cb621d0622f393a22d9a5c6529a565fb2938a0a97e685f28f8e4e3a86857197a4458b7c34209ba49523dc67e000480f23d880e3d248272098822242a5293b4c3160c4890e24489be270882a8b78ed1a13ce663b5681b1d486f19fcc42e0f167b728f8d8a89d67b31719eb77ad82d2a1365e3374a5e19e0cc068436727086a2359c4ca1229c6707086918d989c662879a06698967030c5831223caa111d9cf961d9908223a8825364ca0e29d470b36489821c266f718da1e1734c9529c14c032549cd11f9c7e63006383255a881830e38283062ab25ca2a99afca0ea1b526304692619a4c666329a61998ecb5a84b662b198980d866c66286666270c4831627089053e7c1963e7519f467901d986d0c2985e0668798eca3b389c281351a3198901e40b91a2879a23e9c48905984c596389660f2dfa85d977cb9e38a65d339a8e6e460a03e3758e2596bc6da1b4880596ace363a364db199a4d9966c1965fb656f4508d6994be7c650d64db38da81e92a91b223ca23e9e264aba0791b2065a4d9929ce363b2648796a881d662c666329998a3b291b2913e23e85da41626ba3dd909c98289663e325aa2898eec666a0763af09683158d9c96a9e2629b16e86b55bdc9665bd4c2f662825a2598dba30baa256b6c5be6b64baf2eba2998d5c6e290963031969c8d8b8c122119629b2e58add87dc25aa8061df168aa0185cc8a29a46153167a9a184de94e430612b2dd8d0d83dca0e85560c70e0a8c5805cc7a3ac5ffb0e6a8ce1645f3f8058e8d734ca0622d5adb049a03569cc84a5f9588f41da06627089ba989470f1c388d9615c666911584b169a5d9514cd5e37c4f9f3b58eda32586561d9831226b89be29ca5aa20847673e5a06642090c2)) (q (packedGroup 6 0x8f196ba36197d6431a1be41a8f7aabd8d4a231aafa185863a41b8e85abecd4a60497be60880ae5109542609896a9e290ca42eaafa5e7861a1689e4e37d81daa766afb02b9442604982625aa78a432a28660890ba5efa3c65ae85b21b181daa336af723986de5f595421f28616186a45e16c979d1f2ca2aa7c8c1e41b863a12c815a1f282fd9d2c98202b94425509812609896a9d2963e8e28d9a23582068a285967c0866660a674b02b9442550981260988ae4b492da0b6aada2608d9a2358206abb819e0cd82529d2a16dab6c0ae51095424b592ce19a86765e7982aa75c61a45068ff02b94428a79541361cd8660480ae5109542609896a9e290c241d879e5fb87a627d878e4b492daa3f963eab6aaf65e7a9d660885a287f8656abba13a5efa4f2060833624a870e9286aef092a33a92881a60cd69d72608d9a1f7a241a3fc0ae510954225a879e096a59a9304d8702b9442604896a55098269e290c2432a06642ea2863618616186aada5e7963e8e2a8fe21c865608197be9f6a1125aea3c66084d8702b9442550981225aa78a4318f7aabbaafa58f889a9308206844982236188d624980ae51095428e2865625aa78a430a1e6953a96e60a4d8706080ae510896a9e290c686f92d24b68d4a3618daa83d982aa75a599abec0ae5109812abd979e299889e22b92d64b382da27f8e664509829abdc34618b9e4dabbeaee6046af316e9f01abbc89e094891202b9442096963e29980ae510896a0b689fe399982a8b08656abac32aab8c1ca9326adb5508616186a76a5e7651317da511ab5ccc660a690328788bda20c616927a6bf19586b1922c5a294e9ab58cbd096270a48986bc98e02b94425508206086980228ba1ad866c61a1a96113366a425789ca1e08682f5519cdd28444ffb550861aa1e9825381ca3e27f4c030b1a6bd2dcccee5fb88273319e791f4dff29a540af80687d258f80ae604867e3fe835623d9822171974e18e867a78947d31f480ae604899280692d24b685065ae85be7ad47d30b780ae60489924b492da0d5882658f826e8b782d61f481a68cb82ad209c3568068ffa60a954246788f6ab5982502be01a3fe982a5508a1229d90c241da1e602b8182989963e06081ae5fb8cc620940af550a01a3fe982a9ec963e19882c602ba6be60940af50998022548ffa60aa01a5508a1229d90ca42e90c680a906a430a0664b592ce0b78e5a18fa7b258f82c69f7a626866830e98580ae26e8e46390825224482622dc81da5198206088a1b2608a88237c8c022ce8aee381688335288b23aa8ea62908c1e1f197d586cc99e17182b5519c952284a1b260e88ba01981322c094652dccffa60a95420b1a01a2848a76430a19a3908e4625490ca41492d24b592da4b388f6608899e17182ba8bfa212035811a8bd97be08196ba04b875a1d8a1b22c086e62dca4559ecc26e0cea4959a7cdb2a2065d72908c7aa2f6433975974d8f3cc963b26393267a7b1895c2c6198861a0bf8f76819a1e698d8912926601b5d3a9ae5e7600f199a6357fed13a167a3913feea9e3fe47d309b833a0b587d28bd4ffb399954258f9ffa5e78ffa60482c60d599fa0429822374888621897be5fba59a1c9a62d7fecffa6049fa70d685b6625c62ea384ffb625a1923fe5adb0e6a9013fed63e5e78ffa081954228482c61969ada609861a0be8f763dea066431a69e98d5adb0819b0a196954228482c6608896644ea01a430917e60e86168199c8e056974e0c496ba0e6a59a16f811a115846612c885a2d5a9853fed79e550963e28482c64b592ce3fe98261969b0a608913a430917e8199c8e509a6365ae980209485be6b6811a5ef9fa61859ffa5d35fa70b1913a430a0660c4818698d8266098890e4329052431a02a3de8a1245fa01a1a682fe088a9a68875c6714196b93fed79e58f9fa6196979e550861a73790c281990da40c8a120b190c63de82fe0be821208882824b592ce880869e98d8312165825209981323ba8fa23c58ffa14196ba16b80e65d3a83e0469ada0e68de6357a8ce7195fa75e7963e1969fa6819a2557e9d5421868a120b182824b592ce98d831223c8262099a78a4318f7a0be82fe017813290c8229625d63eab6980209189262518db23749822625979e0d485b67e95897259954244e90ca43690ba40ca3ce8038dfa35282462358a3e6259825803c5968036adb37498222598db22518926ab69826357aa2291c90ca08190ba93185967e982b60d4a3ce5e76adb58faada37498222598dda3778db225189265508a120b183525e7913a43290ba8f3aae20ad859616f8e025ae8b825ef885a21c97ee5f5aae71e4a8b1ab8d82218f89664b492da081a472352974e7fc8ea58f3c11e04697be5ae859e8f36adf04682b5ab6cdd260882e20006ad78629821ab4c65e5ec4c0f30387adab3e48e5ae669f23ca78992bcb163865003281896a92b88b23de8616352aace58fa842096806619f896a1b7a712717a4c243281328a18292) (packedGroup 6 0x3c58cae42c46e7165876a4b492da265a2c63888b9e37387d25d3413f1bb982a07b97be5508a1202b944225a909622e86de7348d4a04fa2ce0a49ab6165859a035aace608413f02b9442550a29e4318f7a430a1e6284896a42588ba04f805a019a3ca78982f22708682241413f02b94424259cd25508a1225a88ba5ef8cb62c0813e1b946ef07b97be4259cd2352954228480ae510896a22ea8fe4318f7a43090761da8e4e32d880a2c0889633097d61bb813e9b285961f288169cf8dca5e785a2166982251996b9372c76a95ea539205c0ae5109542284876a3258816970a4be608963e6ada57a5e747cb292a3f29cc8f4504fd0c63de90c241d80ae51095422438256097a3f2207813e1f24cc31da8e4e55092d24b68a423a88eaa31b8c4a185a2e6226a55658f4cb71e486e721c97d507bd54228480ae510896a42588ba1b79cd2352876a8e097d68a790c63de81ee26f82fa0bd8616056a43107bc0ae51095428a790c63de90c241d8726284896a42588ba1b99cd22c08896292876a39c883a93c90a204f87ca0b2825607b90629b28f4634e8ebe2fc8dea2d08e4a372413f04c813e78947cb325876a4b592ce3308cb69158d52608a5c2ab5476b02b944255092d64b3982628a876a600821a25787ca6048f123598d56400979e186a78a43090c643290763dea02a86fa2868e682fa0bc88ba3a389be0b282ce01987c25f5884e21c97ee5ef883a93c8be64288cc291550a3029825e0a45003609876a600954202b9442086895e1f298129e290c64328f7a8a1862e400889a9cd963d400d54202b94421da9802086982628a895e1f298129e290c680a88ba3c490025d34f131da980255080ae510821a25787ca91c98111f2d54202b94421da980208698261f29822357a316428a02a3c49162922979e0d787ca6089cc6609876a600954202b9442357a26a58fa3261659895731d8261da980255080ae510a3164259192423a1e63578a2a60aa8d6454a346855979e165a8811f2c7ca28c97d6275954202b94421da98020869cc660a88865ef88628e097ee610908d731d54202b9442086a5be2218c965ef88628e097ee423907697947cb1da980260980ae51095421f29822719979e8a2834a58f9cc6a2e982a8d6c6568cccdd2953628b1f29e826085c670d79e811f2d54202b94421da9802086982628a8d5e8c5908e428a02a425a1e63c49162464a2ee92285965e7835e2a1982aa20a1551dac76a60987ca719835e0d2979e58f9cc660aa1af374888621e8a2e25e8d9a914a4ae89c5cc7550861a28a80ae510a1ae4635c671da8a2e7a087c9361c25a0b1866218047cb1da982655087ca186979e231c35e82047cb1da982282080ae51095420d7834a5e7963e168a3591dac8ae60998121da8a3a5f58d861f2982a5d3954202b94426099812608896a9e290ca8a190ba2759c6658f825a8e2a4c223186565e786469dea59a11d885a5efa3c65ae85b26b686c6aae81d6a4a5c6719d954202b9442609981225aa78a432a28627689d64b492da18ea9261819c66165853a8a2834616ca7369eb96ba05d9cc58a2c0ae5109542604982625aa78a43690325e7861a87f86a61319f09719d54202b9442609982218ea6ce5e7861a1689f9141bc3461ac4d8702b9442550896a9e290da40c8a3a5f588ae2608d9a1f2982aabc979e18688c658f8d8616585c271986a5361c982366974e3748e2619d89d64b492da3b98b4aa1c89da18ea77a11d84722b7aaee2c588e1231c0ae8cc94411f2c0ae510954225aa78a43089da2748e361f2979e231a4d258f48c78798346a2797ee06b83260cb8942195a3ce20f47cb02b944255092d64b3a9d51dacd865f580ae510981225a9542609a78a43190ca3de906a86f90ba8a1a74a608876a081906e8a2a24224a897e5efa3c65ae974e18e839a1f2861a5e785b2231aaca2aa815a12ca986a4147cb28a82f28e687ca1f08e8d8a2d82608180ae510896a9e290ca8a190ba3528daa15da48a5e7974e231d54202b9442609896a9e290ca8a1a73658fa28aa6e815a231506f609954202b9442092820625aa78a43197d61b7a5325d3815a18e906e822a82798f84b141bd54202b944260997d625aa78a43186de5d3863a081a53205690ca8a188ae4b492da1c088c6717961e094963e0b6aada0cd819eabb48c702b944216996ba0e6a91e12c476b9d28d8622788c623588da36a86de352954202b94426099812608896a9e290ca8a190ba431a1be41a8f7a43090765f58a2a5d3800e41b863aabd96ba1f2861a5e785b290f857e0d1852ea098b6a7ac8df2a33845636c876a032827da09c466048a825abdd7d602b94428f185a65efa6fa242a8d621697eea538792207a53b966963d41bc00e35280ae510896a159839a5ae85a637da53a0a68426100a9327b948c702b944260998129d2982225aa78a432a28642e897e5efa3c65ae88c60e6974d231c0ae5109812609896a9e290ca8a1a74a60890ba25f97be))) (q (packedGroup 3 0x55082c602b944204f98121da872e60a88865ef897288daa16165982236383911cbd54202b944204f98121cb963e09682c6198830e3e3a02a221887a5ef97d6289a3824638ffa600472f3ae813e60488620d28b711cac6628e2413f1da813e1bbe87a60046e71319efd04fc0ae510954281a80ae510954204f90ca8a7413f425813e5fb885a5efa38221397d507be1368a7413f02b944204f979e07b8252096a79107bc6ee60a81ee5ef9096734954228480ae510896a22e8b021b78d4a2258a4a4b592ce8b38292035805a1b998223548dea9ee85a63d190c21ca872e87980ea) (packedGroup 2 0xaf02b9442550813e1da821a1bb413f1da954204f98121cb979e0d788868dfa08221e97be253980221897d628797ee8e086e21e48726423909a41d8bde41c881e5b2908606080d6892472f1da813e604872e60a87ca58f88170d287d319da5891f2c65a))))
set_option maxRecDepth 524288 in
private def branch1tab0 : List (Nat × Nat) := [(0,25811808799),(3,114349),(5,7172055114212445188),(26,26345490949),(30,15146926027397),(43,122992),(48,4439367835568378503),(59,1053377534130222023698),(60,3419216906848264),(66,17338814726687),(69,22724817541),(81,22995356301),(83,2310156276534588028047),(95,27425327757),(104,7296518382493316),(108,7359838823428),(123,2291987938788522521),(128,12252776573075),(130,776133191252980274180),(131,17212950555314),(133,63216668),(135,6674521537049),(137,9714395154229764),(141,14658763564680),(144,22076029452862),(154,4400730155536113676),(157,6838846671109764),(161,11547630683566615),(163,19248976242696),(167,66450140),(169,114241),(170,12665898739848),(175,196383),(181,21516594315),(183,78483),(184,66976449),(186,2292234433139610141),(188,19524392069132),(192,62738063),(194,19657937923086),(195,19662099985430),(196,19662099985422),(197,19662099983374),(198,2038411896695829526),(201,11016497343630),(202,13078217176214),(203,13078217176206),(204,3501489495608204420),(205,13078081645710),(207,50675353),(217,39209685029),(226,39202081284),(227,39217811493),(228,17556950860472),(229,39217809924),(237,15691170269828),(239,20217226874374),(241,44125830),(242,60379303),(243,30914203270),(244,17411842592797),(245,60378758),(272,61165193),(283,40024692234),(286,4367592538998916235),(287,31452124810),(297,16241060817548),(327,17476255253023),(328,80274483),(329,43651458581),(330,41100535314),(379,4511425704497872555),(383,25550742698),(384,2292129221326943254),(394,2237308258628946460),(421,13480089613266992),(437,7085755747341444),(441,3393192260151570481),(444,11406618723912196),(445,5782117830693),(446,11406619798702596),(447,32805067465),(449,2183831177381321289),(450,17141943347917),(451,7755433908709509),(452,15696548434117),(453,14595962014340),(454,15695473642116),(455,15696547383940),(456,31865277069),(458,4475089776818713),(460,34022468244),(464,1163753641891093769170054),(473,19737279241742),(478,22860613667),(486,13694015496033802),(491,16108059989642),(493,600895666849450028203034),(499,22829382010892),(500,17557482717343),(501,1797563678895335886063628),(502,25278367372),(504,4511953608862440090),(505,17349582624453),(511,4511953607518947994),(512,3322579573783420494376),(515,3848347807923899764250),(517,34291958431),(518,22967089927238),(520,22967089927182),(521,31985827407),(522,11759150042745870),(526,22967089927241),(527,16383071587470),(550,9999035523676692),(557,11970670340647492),(558,11969020535539732),(559,6128983214411495961),(561,59091649),(564,32935873173),(565,16797136956052),(566,15147331848340),(567,17418832654996),(568,16796599290004),(569,16797136160916),(573,21506589215),(581,13215654277663),(617,552311090463120243145388692),(620,34010913449),(621,1173496238957536492052),(625,7732475925962986522),(631,114368),(632,15972892217385),(667,47270115401),(668,47270115416),(669,92324444),(670,92324440),(673,17553723327136),(674,25281249345),(676,20553978356740),(678,13690230814811145),(681,11429486813737),(724,581386839519579392987704452),(728,4402420664750877220),(739,7065873569629114408),(745,4367733621030212258),(747,4367979984651125922),(750,4295746193206367394),(758,17074703667368),(765,7444246651476939818),(768,4477018226048541),(770,19739566448190),(771,16451657373322),(773,14183645927050),(777,3626842835252187268130),(779,4476743347355161),(788,2236333553466789681826),(789,34020379324),(794,8493546444507276),(802,17349582624940),(804,32123213450),(827,34154340046),(828,2143142811835331269158),(848,2328765360748401608852),(849,17212950832818),(859,307658350175098209397916697),(865,2292129221729597977),(868,92338785),(893,25854794059832),(895,8390129534165614),(897,4566454200288515226),(903,33484296376),(907,52252839),(916,612894588597052188140859554),(917,4475983137628191),(919,4602449116050059426),(929,26130208839740),(932,4087236378506265),(937,34021169340),(941,6579273772360041506),(944,26267917806702),(945,26267917806654),(946,26267917802558),(947,26267916753982),(948,5156593958729039374),(949,34291182830),(950,34291182782),(951,34291178686),(952,34290130110),(953,17557085609150),(954,7009925527627107332),(955,204661),(956,7154040715702963204),(957,203559),(958,14675322630318099),(959,204595),(960,7298155903778819076),(961,207637),(962,208749),(963,189263),(967,203529),(968,207625),(971,201485),(974,207629),(976,199439),(978,7516303143849202714),(980,19535271836180),(981,203541),(982,204565),(983,17143954770068),(985,16998448837256),(986,4263987179180569),(988,15240887951174664),(990,213789),(993,221981),(994,16315023723140),(998,1173121463805031446),(999,4602484630973619743),(1001,201509),(1002,2356526325388592658632),(1006,199463),(1007,539384764021271092560930),(1008,199467),(1009,1108916346948230064644),(1011,211759),(1012,221999),(1017,199475),(1018,16042295400645),(1019,80242197),(1026,25274909241),(1028,204605),(1030,208745),(1036,222017),(1037,9856648229432328),(1039,203589),(1041,207685),(1042,166665),(1043,1118066745567252606996),(1044,215881),(1045,1118157802926763438128),(1046,219977),(1048,7444245549811274778),(1049,2255783217497148484),(1050,213837),(1051,13288409755807),(1053,211791),(1056,217935),(1057,11687544348772364),(1060,4477021459884564),(1061,215893),(1063,219989),(1064,9857674859519495),(1065,7444104811786046486),(1066,7083676930625537058),(1067,7281835314229838882),(1068,7011619336587609122),(1069,596127129217736897496098),(1070,215929),(1071,201581),(1076,8989158429770905),(1077,14659971525768),(1079,39220169237),(1080,11842745355909),(1081,15965241806889),(1082,13214572376617),(1083,5282237079677338658),(1086,203625),(1089,32123213479),(1090,22279762250253),(1092,23130361487),(1096,2021135474904549892),(1097,8670227179323015),(1100,2183831386902810680),(1101,217969),(1102,47276409373),(1104,600895215185738689692697),(1105,203637),(1106,31316856463),(1107,586654635569791504753668),(1108,13378805574959645),(1109,4477020776185373),(1110,15594727956),(1113,15959188603433),(1114,17557486934716),(1115,2039504469950226446),(1117,49631272),(1118,917894588508015175471750),(1119,11300861594058266),(1120,4494115958587740834),(1122,195449),(1127,4477013926624797),(1128,5787097014953344031),(1133,7891760973906489),(1154,3824198903642761244),(1155,7516303142908367898),(1172,16522793293897),(1176,4040618526655168552),(1258,11359125256216),(1259,17557052251711),(1271,11979542804607061),(1288,4330926569338976789),(1289,66431641),(1300,6777820216998015061),(1304,2356472141180830844066),(1307,25320069848172),(1308,187197),(1309,22005416226847),(1310,1579229477879543703568415),(1313,4602484304986602658),(1314,2356363878522562372770),(1315,3981271624597018),(1318,8600133716494996),(1319,8741145934869076),(1320,10461617877532),(1364,19670824137742),(1374,3848347209169083053069),(1375,17419644021436),(1376,24272759986758),(1377,2292093079594761272),(1379,28507685469),(1404,53294942733),(1409,8809035144180885),(1411,1343406554694117875530266),(1412,43109365848),(1413,21998972465193),(1414,11547632702624264),(1415,9857679023157780),(1447,66681470),(1458,11546531981461512),(1460,16317309628629),(1462,24273162639903),(1465,3982991493980191),(1466,7572182309449),(1467,41237379612),(1468,108053065),(1469,25924320150078),(1471,4330926285321953820),(1472,31316856454),(1478,8459665037886001),(1495,34022477977),(1496,2292127782252592666),(1500,16520368422511),(1515,896326703490644590106),(1516,4476537193404990),(1550,3418935574931468),(1552,28398210292297),(1553,2183725488440119856),(1554,2183901753897931289),(1557,26267916755487),(1565,8918438432297620),(1571,28397673397774),(1572,84197961),(1574,8916242099697796),(1576,8881882334804509),(1580,4583130481444576852),(1584,15420046226005),(1597,16034767653517),(1600,80276019),(1602,1182864974000693092902050),(1604,33855430734),(1605,32122162825),(1607,62215821),(1613,39356491285),(1615,20217226874377),(1617,17419512426689),(1620,33603798682),(1621,4584466533849840794),(1623,16309645560461),(1625,2292233335368859165),(1627,3898510363516276777),(1634,8742565592601),(1636,3419214614116878),(1638,31316856457),(1640,8047033592324),(1642,29980981426),(1643,20138568193028),(1644,41101321749),(1646,17477337120296),(1650,76834243267332305723870937615364),(1653,44125833),(1656,8606200408596),(1658,8743643546168),(1662,17557482717337),(1670,30914203273),(1674,24273170780208),(1675,30254925972),(1676,2038623142391593497),(1677,9291426235683332),(1678,3837642939831300),(1679,4547096048208984085),(1683,4602555018950068428),(1684,8597930794113705),(1686,8460566881474732),(1689,12814822948522060),(1691,2538021812703750),(1692,16589901834318),(1694,16792295135913),(1696,44125839),(1697,6876921077261),(1703,10313974195424260),(1706,61165735),(1710,33619044595),(1711,17205419133594),(1716,62738599),(1718,2356471645088071637673),(1723,2292234435559464525),(1724,10311773024685060),(1726,4583130353959238725),(1730,34291970713),(1731,15968868061832),(1733,31317904009),(1735,4544984983198252573),(1738,17487010520655),(1755,6876921076234),(1767,11842326127141),(1773,3500680253165605508),(1782,41101321746),(1785,34021171885),(1787,34019063996),(1790,23101450765),(1792,17411979958944),(1794,6907425749733893),(1812,11429480550953),(1814,20079519484420),(1815,3416736282192916),(1817,33479309505),(1819,4602589856089603234),(1827,22006489971753),(1840,14866671026329),(1847,92324437),(1852,7473132685586601),(1861,22322158703),(1879,2199348791139014054414),(1882,1736990114333311652381),(1890,2254040297070268808252),(1893,12814753958238257),(1900,7189441872669197),(1903,4185825808123712036),(1928,25543344671),(1929,9998206727893516),(1933,539329297475363698656260),(1934,39219120644),(1936,32405241934),(1938,1118119977939388874266),(1948,16524537583269),(1952,33479309472),(1958,18427024251396),(1964,31326309001),(1965,7613180688285337),(1966,10281065629633037),(1984,17556950855864),(1997,41101321767),(1999,12428689684871228),(2003,8386807884437007),(2024,6977933679333511),(2025,34284602009),(2036,8389849818127433),(2042,14522532571272),(2043,25543392918),(2044,4566173758381447842),(2045,4566173758384342178),(2046,2183159578571592221),(2047,1968079522239441349770),(2048,4185192351471292457),(2049,17418838718652),(2050,66968766),(2051,19670824139286),(2052,16796599289877),(2053,4566455713055209645),(2054,32252420160),(2055,12665898674697),(2056,25303962394160),(2057,7118946850904203),(2058,213845),(2059,2093089445217868361),(2060,13835339641494),(2061,7084723748284552),(2062,4547520735119180319),(2063,17279518606498),(2064,2125489690048142591130),(2065,16524812852395),(2066,4476745495630367),(2067,19669758524954),(2068,2328765536670262053012),(2069,1206236385265581291042970),(2070,2328765782958164729896),(2071,33476156100),(2072,11565304939065),(2073,211743),(2075,203557),(2076,2021455024095250957),(2077,26486067365),(2078,166669),(2079,6485560107806344),(2080,59091616),(2081,28506688165),(2082,27432946341),(2083,17417760766107),(2084,20145014577668),(2085,8354875116201114),(2086,1192254240421764630419610),(2087,156429),(2088,30914203279),(2089,8742249091680424),(2090,8460704588861608),(2091,4439367835572841607),(2092,15696548432516),(2093,586626929743065051595810),(2094,2237804076113101858),(2095,34275389039),(2096,308843015769571377831536569478),(2097,25281250964),(2098,22280833894933),(2099,8636489138272940),(2100,8882986295580325),(2101,4494257382739767465),(2102,17205419926675),(2103,4848197706489269252),(2104,12667109580424),(2105,13353362459780),(2106,16455825723560),(2107,8741766846042225),(2108,8882779749193841),(2109,13378805574976060),(2110,18420581800452),(2111,39222267941),(2112,5840788570236004868),(2113,14539889449672269),(2114,6837678436326022),(2115,31452124815),(2116,33476156052),(2117,32808217236),(2118,17487022118121),(2119,16040145817797),(2120,8742592823282856),(2121,8742248823245992),(2122,12956179180869705),(2123,17487022116011),(2124,32123213453),(2126,28642218644),(2127,17144231340728),(2128,33484810936),(2129,34290903736),(2130,26267918590526),(2131,4405822435394062),(2132,13237654560997929),(2134,34291184318),(2135,196417),(2136,1173121188927124502),(2137,2146004675489447450),(2138,2183901962205182025),(2139,33484271767),(2140,17209723291290),(2141,219935),(2142,13386914474801212),(2143,2356454056276129312930),(2144,34291176167),(2145,2092772301059929108),(2146,34022474400),(2147,174879),(2148,66972865),(2149,66974401),(2150,11267597741875229),(2151,2888105595344788917252),(2152,174873),(2153,2092913038010362900),(2154,4477021452532796),(2155,34290909909),(2156,17131724417160),(2157,3665026206672904),(2158,74760789),(2159,213885),(2160,1043991678257344822810),(2161,4477020784589884),(2162,4265431905122360),(2163,2292129221737740344),(2164,8460291861991589),(2165,108053077),(2166,33476155925),(2167,2183722524626924054),(2168,34020367036),(2169,211839),(2170,51430864984),(2171,17144230548152),(2172,12944004433941),(2173,3980308336358425),(2174,24266715721776),(2175,1749687908280842777),(2176,3418733988575288),(2177,4367839247170372770),(2178,11267322865547305),(2179,17487013709454),(2180,8773574548860052),(2181,4602202831495201954),(2182,12940769264157),(2183,702166422609937828868),(2184,30254885397),(2185,8777776389260450),(2186,26267918593137),(2187,17557487731388),(2188,2301022905639693807785),(2189,1587452352362197524),(2190,1173117936588837370393),(2191,220001),(2192,16797136956100),(2193,24273158961208),(2195,13081438618173),(2196,108053084),(2197,2292232988139469324),(2198,16796599294612),(2199,34290130079),(2200,8989294401258658),(2201,32140250767),(2202,34284602015),(2203,11161983304131684),(2204,4403550420481710280),(2205,34021161153),(2206,66447585),(2207,66450145),(2208,8777913827689634),(2209,215833),(2211,10051600844828),(2212,17418834507931),(2213,4404720629986329),(2214,33470905532),(2215,47270083097),(2216,22007295275049),(2217,25946046102),(2218,3030314183400809050632),(2219,4476814206188054),(2220,14658763566213),(2221,13237654829437496),(2222,849723348854443881484),(2223,34267545238),(2224,4477021053038654),(2226,34007761049),(2227,9857472864203286),(2228,34022730428),(2229,34291969214),(2230,2256062971387326998),(2231,30240748174),(2232,15969944687268),(2233,8989020060222626),(2234,196473),(2235,4406372990988820),(2236,6128983214411520585),(2237,6836921314120841),(2238,8599498025885717),(2239,13837352907414),(2240,22006489960991),(2241,26328300025904),(2242,34016149145),(2243,2180900779257665722953),(2244,30256759449),(2245,11971292707437081),(2246,17487013429358),(2247,29712021682),(2248,7506937153662100),(2249,4087235842161177),(2250,13413576690675768),(2251,12006476410288155),(2252,66974398),(2253,5912987797264043016),(2254,7507624615810182),(2255,17419639814261),(2256,1155105404916426115128),(2257,2256065243029453337),(2258,26190861072432),(2259,4477021447288888),(2260,32806906521),(2261,3027449752200802505224),(2262,66974271),(2263,5119331988141257753),(2264,17205148857387),(2265,47277457945),(2266,13081975489073),(2267,28328681831465),(2268,2183159578842128413),(2269,24275038007337),(2270,49888921),(2271,34016178336),(2272,23376050819604),(2273,12956179180847657),(2274,6674118883865),(2275,5912387944550011462),(2276,17137230495385),(2277,11300238277225492),(2278,19532855917076),(2279,4476745497738288),(2280,34136425023),(2281,7588326239763446297),(2282,59095193),(2283,19662099984910),(2284,3537512990064802864),(2285,17419512426680),(2286,26267917786655),(2287,27019522708),(2288,4566174034208326818),(2289,13248581618389529),(2290,1750639672488634376),(2292,17337741753879),(2293,293094488589164962338061850),(2294,25320875151408),(2295,19662099985433),(2296,4404719824679444),(2297,4476814877275158),(2298,34267545241),(2299,16314218419850),(2300,22967089928774),(2301,2356526324901371017378),(2302,1173624313927755136056),(2303,8777846453809353),(2304,12426138184068104),(2305,8777846453801656),(2306,16934844335766),(2307,34291970750),(2308,16524806543015),(2309,47270115353),(2310,20217629527558),(2311,34291969262),(2312,8950046166383664),(2313,17143954774676),(2314,4265295670975049),(2315,42229772),(2317,12956454058774605),(2318,2256062967762398216),(2319,25952344736),(2320,31326308996),(2321,26267916755518),(2322,19739566465598),(2323,29493690908185),(2324,32808217284),(2325,276136600307031751799606276),(2326,34291965118),(2327,4403268462851485844),(2328,17415612246724),(2329,2217922837779799710874),(2330,62738054),(2331,23932512403),(2332,7984501533204),(2333,50428480),(2334,20080190573060),(2335,22962928651278),(2336,22967492579854),(2337,24268597922830),(2338,6783273794393092628),(2339,4494184054620508808),(2340,7516410208788167188),(2341,21516594318),(2342,26267918593086),(2343,26267918594622),(2344,6836922120737924),(2345,26267918588990),(2346,4476809650912790),(2347,8777846450663621),(2348,6677217972756),(2349,4088820294521356),(2350,13449173378833982),(2352,3418935574932494),(2353,13237930111314488),(2354,25543126158),(2355,19657938711054),(2356,8740400806425),(2357,8178602530115718),(2358,8744176229919),(2359,14041896262276),(2360,4511883240118262426),(2361,8883330312688812),(2362,14595962014345),(2363,290681581417453893118873634),(2365,8744182530622),(2366,4406374609230409),(2367,6633282055030726669),(2368,26267917808190),(2369,3470171786991608564245),(2370,32123213455),(2371,8883537140631764),(2372,7826077127370411),(2373,26267917808238),(2374,26267918594670),(2375,187241),(2376,1035021108688100298792),(2377,28398221582910),(2378,26267916753995),(2379,974211740149631283139608),(2381,13449173917819471),(2383,26267918593134),(2384,8916931445363866),(2385,171807),(2386,2356472129819651091470),(2387,66972862),(2388,33484810921),(2389,66972831),(2390,19662502640153),(2391,34021169372),(2392,8776947720344196),(2393,8847524772546700),(2394,7516410210944064012),(2395,586682360223200588104738),(2396,33484300969),(2397,34123083292),(2399,15695473642125),(2400,2183901959383445524),(2401,16524813914830),(2403,33479301792),(2404,10104240880494604),(2405,8460705125734572),(2407,3500750830217794694),(2408,22962927840782),(2409,7612490271502984),(2410,13378805572876348),(2411,16247378249356),(2412,28507736741),(2413,8772542816397448),(2414,4331669437106172553),(2415,34291184366),(2416,34291970798),(2417,12667108536980),(2418,38545963096),(2419,3811454250301361529882),(2420,1187615010387600431207074),(2421,66427565),(2422,2183901753897938985),(2423,8777844702417592),(2424,17556950045337),(2425,22967089928777),(2426,16864778488452),(2427,8390129547534956),(2428,16995225774216),(2429,2217832871891193909410),(2430,7444245754626742810),(2431,17133872687239),(2432,25953917609),(2433,2256064902793566793),(2434,22831403407884),(2435,2039433621913493545),(2436,8777846451449913),(2437,28398218411039),(2438,24275049806879),(2439,16864779538629),(2440,22067281671182),(2441,28398206598670),(2442,8951410330992159),(2443,2356472129819114222606),(2444,7611459477777544),(2445,19662099986966),(2446,17487022085799),(2447,16313948932740),(2448,4602202692574348450),(2449,13488912378416),(2450,166693),(2451,6882167130661),(2452,14591656800320),(2453,12651910679049),(2454,7189448463014428),(2455,13237654560985625),(2456,17549017310362),(2457,33482459832),(2458,4367909821669803170),(2459,4422058708693517474),(2460,13238067549745208),(2461,53303467),(2462,4422058708291650722),(2463,605631542721451687497252506),(2464,17143958958249),(2465,112509525),(2466,19664381686806),(2467,50691256),(2468,47412208159),(2469,34022480045),(2470,1984368426289476630),(2471,17143947145847),(2472,3500503231390880388),(2473,4476812074696218),(2474,79369561411658638195984836332548),(2475,34018282172),(2476,34022478008),(2477,3500820990655270020),(2478,4476539328279577),(2479,13288140259391),(2480,61165190),(2481,24272759983118),(2482,3418732771947030),(2483,25953398943),(2484,2292129226040586302),(2485,14818469328728598),(2486,34021169345),(2487,1182384384254850135297156),(2488,13490519839241),(2489,4367592538999445154),(2490,17063668101655),(2491,31452124805),(2492,17484843642464),(2493,34020367041),(2494,4265433515735096),(2495,17483233029716),(2496,12404565781003790),(2497,1660319603168655897),(2498,15421656855129),(2499,2291987938796417086),(2500,47270113309),(2501,8918232810738852),(2502,8918232810735756),(2503,17488602526327),(2504,17556937978518),(2505,813190148400054809625),(2506,2292234983695202841),(2507,19662099986969),(2510,8918858411899053),(2511,22967089928718),(2512,529875341137308364835844),(2513,17419635882157),(2515,3416736551678484),(2516,10315903189158404),(2517,25953386655),(2518,3418732772473369),(2519,15969947823752),(2520,25543392910),(2521,17205822579871),(2522,50690207),(2523,7641973678629),(2524,6837403558417545),(2525,7825802240273542),(2526,29712021674),(2527,22968842886726),(2528,31854777999),(2529,49903779),(2530,47277458008),(2531,4265089115931184),(2533,17557070892678),(2534,16524812864206),(2535,32275012803),(2536,32396844096),(2537,31182898824),(2538,47270113357),(2540,41759374),(2541,34022468289),(2542,47276409436),(2543,17062864678424),(2544,2356472129820053744654),(2545,2292128882443198026),(2546,34016166553),(2547,8175709856240188),(2548,2183901753888494109),(2549,22962928652831),(2550,25953925289),(2551,3419215830203930),(2552,8918857732946098),(2553,17557070892687),(2554,17480548675136),(2555,28494080647),(2556,24874142342),(2557,2291221236860564295701),(2558,92324425),(2559,8742248285587529),(2560,47277457993),(2561,189281),(2562,17144229513944),(2563,31328406153),(2564,34022468292),(2565,8882986581084364),(2566,11406962320478724),(2567,26267917786686),(2568,25028950543948),(2569,1885177719484096518276),(2570,20080727443981),(2571,20079519484425),(2572,17144228180121),(2573,14179207298191),(2574,29975465615),(2575,39202081293),(2576,9999031630833676),(2577,34154060913),(2578,4545547453724905500),(2579,66972910),(2580,17414267180191),(2581,26267916755521),(2582,8882917590800497),(2583,17557487737045),(2584,32140284639),(2585,1173121463805031438),(2586,6489096157701104168),(2587,18425012558346),(2588,66971891),(2589,66450645),(2590,129749),(2591,34022480065),(2593,5569182390880286),(2594,22724817556),(2595,2291988142534982670),(2596,30914203275),(2597,4602519490029769378),(2598,13237654827074073),(2599,28398221565517),(2600,13237654830219801),(2601,13378666927266364),(2602,22967492581902),(2603,12944000739861),(2604,1750639056439754266),(2605,3983266372935694),(2606,2254794960408427033),(2607,34019063981),(2608,13449173777268249),(2609,28398218419726),(2610,60378761),(2612,8454300902164592),(2614,34276210872),(2615,13288409748128),(2616,17549419966624),(2617,92336737),(2618,2236405857491958192802),(2619,66968769),(2620,17557485631676),(2621,4548371017213782220),(2622,4974933670583867908),(2624,11970669802961433),(2625,15973837001380),(2626,32004718705),(2627,8882986303965837),(2628,8601235757518909),(2629,17349582638796),(2630,8882986310277291),(2632,7931078198248000),(2633,8989220297064090),(2634,16243074880140),(2635,7470652187781177),(2636,15284770001063),(2637,2355930439971835050138),(2638,8597930792800789),(2639,17074703650953),(2640,8916242100488892),(2641,17557085610733),(2642,7473132551368873),(2643,4601426640569989279),(2644,25953391264),(2645,17074703667395),(2646,8953902793852566),(2647,9293627405898246),(2648,22967492581919),(2649,8989433314506925),(2650,12956179180851760),(2651,26267918594591),(2652,17557070893223),(2653,6849877880154925628),(2654,32405241928),(2655,8459665574756913),(2656,8952236575325727),(2658,30254925941),(2659,137993),(2660,28398221278745),(2661,9293627406424585),(2662,16795904037433),(2663,34016176788),(2664,4263978980355086),(2665,3141859478402266074169),(2666,8918513877615778),(2667,50682521),(2668,16315023724741),(2669,7892860485534265),(2671,4548370673212692648),(2672,22967089928735),(2673,16386940523057),(2674,2183901753897943593),(2675,16386830994574),(2676,4331345546213104156),(2677,600895215185738682874393),(2678,6909074472211004),(2679,11266773109207081),(2680,22075476556308),(2681,22290909705),(2682,22053720105),(2683,11689678548802116),(2684,6857161249586972732),(2685,19662502638606),(2686,5048294947723948564),(2687,21381067399),(2688,3980308336358422),(2689,8741766838717096),(2690,4406377435939384),(2691,9716665983969796),(2692,16317833628297),(2693,1117615574777223197204),(2694,23381431069204),(2695,23384653361749),(2696,47277470305),(2697,4439649723683000487),(2698,40025478666),(2699,8455809222861340),(2700,30238871576),(2701,34020377261),(2702,2292129427896170521),(2703,28398219197471),(2704,8744180433470),(2705,24275049815566),(2706,17132664728724),(2707,66974446),(2708,66974367),(2709,8743643546137),(2710,4476745497739838),(2711,310071218169265385156247110810),(2712,34284584601),(2713,2254091064929171990),(2714,11759772680098830),(2715,4402519727684118),(2716,1750639673706313776),(2717,26267917541953),(2718,34022482605),(2719,34291970719),(2720,66450125),(2721,8743639334425),(2722,8744182530591),(2723,3500891980023008388),(2724,4477021053025305),(2725,4330926565714339917),(2726,34021153453),(2727,66928281),(2728,4477013928721949),(2729,11016497345166),(2730,33604322970),(2731,32808217109),(2732,66437749),(2733,6768341562759232),(2734,8882986311865036),(2735,26267917540414),(2736,34274890911),(2737,34154339983),(2740,4476537193404993),(2743,7612491477888148),(2744,25543655062),(2745,1750639056842407450),(2746,25543128214)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem branch1check0 : fits4 (runProg 6 (evenMask 217) (s34443,get4 s34443 0) branch1part0).1 branch1tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def branch1after0 : Store4 := carry4 6 s34443 branch1tab0
set_option maxRecDepth 524288 in
private def branch1part1 : Prog := (q (q (q (q (packedGroup 6 0xd2a18a22388864b692fa47d82ea4a651873e792ea4aa923e491958258fa18a22392da4be91f6288861a461563f3e792c9560cf9e0d292c9491d2ca21e92a548fcf9e4ba923e49193964d393714d8e6d6409534f28c834a7a0523f48f9247a9492e948fc7b23e792ea4aa8ad22b18ab64e5888e0d2939e338a18a4e88c7e32a963d3e7d2ea3e7923ea94930948fe7363e792a64aa8a0a33191feab497b2195923e060a8c6894523f9d883464a451ff28288ee242958229c4f9f9cd92a63e791fe02b523b047a03547fd2aa282a8865b68a753e7e7364ba92aa47f8f9e48eaa4e331924548ed2aa4baa73647faa4e222923e258923a9ea90c241da7d548ee9de4dc4f9f48e934e25896eaa778f9d4d3c88aa93923fa77936148ec88a48e51ff22292aa32591fe48ed23e5ba923947fc88a47f934e25892aa2b48ac63e78eba33d4f9f4dc8dd23998f9d47fd2aa2b48ac647fa19633d51ff32596ea282879222291fea2c931147fd6ea47f629b18ba299a91caee93b6a17a949349a77c19633186661d98ed1a2cc2c6a2c5aef2829aed9cde7364ba4ffb1b48a3a8908ffa85c4e7b39ea399a6ec65698d55530659551a3fe68a478561b2df96199cde736aa092f99cde736a3f92aa93693099cde736a21c026011803e00da885a61d0c63dea985817c6d281769879b286828d768ff2b18ad2399a5be21f8ce99cdd2aa2b48ac69cdaa5233d88264c268eb18ba8dd9cdcad22b1887e9cd8dd233aa25d9cdc87e0d192aa2b48ac633892921b688a2a1492fa009804600f80368a3930a38d833a29aa73629d861a431a1be3a38c1e471930a1b688a2a14a8ea056a8fda3ac33a009804696b8a3a09392ba02b821aa3a691f186a5a9a3fe29e4318f7aa3f8206086a1124ae68ff0bc861a4be668b09682c69a2635f284a35d94ec5a694e68eb3289da10d6cd5e0d69e7d918c1967595d7728f86d2918535b0869d75495d2562dd8b8249a52574d68b7a49568d74e28d5e4e868cf4df8d5e4e6535f357935da2dcd5e7f968830cea85f09ba2fd462d18a931681b2df87559f8c6d2369a4516bec34a21ea0826be67cb0869d9d9ebca6a0d8602f254a02d9e4cac600d83d5972e5ca98d67379cd921228a8a1e4e46737283a7359dfc35e4c649c723f89c52f7c33a2f767372848a069cd672309ba7219d2c026011803e00da28d9b8e6e279b673b1b4938aa0493a14e4c6d24e4a8124de67371b48026011803e00d920aa0492199cccd4a16583919c9c59aa7766c31b4a6c19c1ce5a85c66c3366a4519a9c3620426687366a1b585cca660b6a171992c646a4a61b7261a1b598bc2c69a959671999965988de1a0fd9de5823c9da82365e7396a7e1966ccaa61c658b317a8e995ecaea1d4944195bc98e38650671c986e2419653b284a5da2449c5d94cc1c21b1652b274883d514c9562dd94518c8c2468c865179e288ee92664f33289e798fec11a8f3c4569b084652f7c26e2f762ef18da76932dcca232d5cd3143a0695dce68646c574f46b908297946ef39686ed588d4665d596225cd834a862975284d8746223974e2dda3fa8759759588d4660c1a26a588975a89a888e2188cee5dc9e79519e3ce0d794668f3835650554675d5960a90c973628d95160f4a4be5d4888621e88625ce973e5d0897268c9746a048d8a1cc9cd20818096165946698fa85e8bb64bf168a1f590cc88e02b56235d5a7ca588640b18fa1e18f3d7568f396098fee18a28d8faa79b63cf8f3a18a5d463cf223a136000a7ca218a08221e80ae50597425d1973e68c95158c4e1e6a1562ef19897598b1c5a26ad4fab3938fa987dc2c687d628b1c98ca29dfa515892cd4a307a0050f8c3e27d06237a40872e88ccb0295b61d7197aa5986dc246238617b3d1a1d53c3c7261438caaa5a8f0e8fc6157091a111841c61a5d5518730c8e3696a8ca2841918584dc8865ce6103060a8b581ae3063b25fe31689001424c21a424563f30c9fe1588c34e58f9621734cd8aa048e1e1dca231731c67e9945c57196a8b96adc65a5e7589728ca311624c5a25e7474382b874160ac2c63a45827845a4522c58096910877221d8bd1608dc7e71c83de71558130d486c5600c31a243a62d5fbc05aa0657d73328c195efc036011827e90257af7c1840e7b9503703890355e7c2c6257a7255aec0e2086a1b558fc67ea1ea6511a4e6221a45543287a705519c2c688d544301ba1012a6c1e62a652d722c852644252d3020a63d4b3c8b201b914f0798d3a4534bdf0468bdd463c15a12c509b0d5800141cc65aa855003086a2ed3fece3285e4f530b1861a28497ad3d1c6629854f1399283650f9ddca76a83e670c4ebf0818f51392c64e9ce4dcb92889492f7c99e2f74cc304681dd32dea467374caf26eaa692f7c5d20ae4b7362486a1245c95a241cd5e36ea3f9207cd023429bcd1f2db0639f9b211daca6e33190c241da1e694a88391cbc21a22e46ef28f889e1cc8d8aa048ea202587fe98f413f0d88915) (packedGroup 6 0xd68ab62b1934247785a22b49ab64e14ad347789761b49a2e08190712b1c0264a488269d2835a2b1921a47190024ae4ac720986da9d2861a28a8706009835a2ad82c61b49a2e914820635282fa3df90ba8a1a48a4714ab70c1a6a64cb435b4b288261b6909a009c0264b287064be835a4c286da93692a90d6c66e0d686c30d485b61b04a83199a4a90d6d2aa20986da9d280264718a824b240271c188263798ada2ad80262318dad011ce36096a2ad009c8861b4a4524ae87064be88261b687069d2835a1b4a45200980460938ac6473918a4d4821a0d79d7d2b1c6d29148ac62b48ce221d8ff9338c026011824e379a8cea558b76338887a4d94ce335791de086835e75e4ad300986d29148046093867e3798ce23928876a558ad2477939a0868b767664e4b00986d2914804609391d2086a77e75f4ad300986d291480460938de6a558ad2475825a086a43a76487527664ce31b4a452379936621d937ea558ad32dd9fdd2b1c6d29148ac64ae86d21b8835e7964ac7009804609386d22b18d5e1b891de0d793592b1c7b23798ad22ad93860d7888e31fa8cea55a30d1c1c6da4aa8ce2495870647e92120b8a9de48847074958ce22b18e5a1b688264aa887e4a686360b892da4da939649f8c663928ea628f8d4a4de8cc622287064d552db4aa88261b68ac633892564a68a1225982e221f82c629c90c2065a9dea68988e4dc88fe97e529b21f932e4c689661e4a7aa4309076065a5a2a6852572b18e721b683064954ce32b18e721b683063389257a8d946546ac2c6ab94f9f55482be4d74ce34b286da46a92a92b1cac60b886da3e780022094ac73e78ad22b18ce24b692aa93c930947dc9269074f9f1b688263e792564b291f64b68de60098046221909aa55929a9f891c60938b769f292b9495cf9e1b692aa4a491ab24191f53e7c6da4aa8f9ea7788261b68f9e25982e24aa92229c490c28198352a3f4f9f2b48ac60b88ce246a8f9e0d7939546ac35e4e34f9f4aa8ca21b681ca9184a830968196a684907284819619699911b6c6da2238f9e4aa8826a2191aa2418a8225182da4e7887a221a79e8979b2a49593424c693369819311495c66a379a95618ba8de4959e653e7c826a2191aa4ca82da4e78f9d4d2da2e15aa4514cae88624192a7251a5552a0c9460b6939e0c78a829538f9f47192fa4c285a225d86d2009804600f80368a39fe23e7a98a4ae4907a2189060d2a2bd486c5a24714907a2189062a0a2a64a44a830d39291241c826379a886299a95a2a08826379a886299a95a25e894e0b6939e46a9fee19592fa4ae91c64c285a224151aba218a662098de609b91aa1b68992a5646db1b692c946aea9ea21507f41f91aa8a246dba2191ca1b6520f890857a23651e3331a8c5472c62e9da4ffb4d98d5e4db4a03086a4711b6c6daa214257095a4551b6c8262998de64aa8a021b68ffa4d292a6472924647ea29e430a1e6331920d3feca0220986da49182da4aa921a4e89222186913a43690324ca91e2168869a1958ffa24aaae93fed22244e92464e8861a47885a2431a1be2838ffa4dc87924d8532b2098a6637992a709b8986a56521b1b6924620992aa4a990c2a88913a48652a787991524be524728fa705482c65e93d46db280882637992aa0098ad22b6804600f8ac62ad80361b68dae491932a4e2921a4a992094e2cdba44e90c2879935f331865e3b3532b4aa882628086da4918ada3798ab636b8ad22b1932a4d092a73578cf63319fe51b6d2921b688a2a148a024c292a62098dbaab492a9491cada3798ab636ba8d6491833a79f52474d2938a4e892227f891e1483cdba9468ece1979341462d35e4d44a0347d920e4918e6685c8a02209896629c918a4aa92ba28e92924a985a21e492fa4d8d0da40c90c241d861a87fa19a13584d22085247399a17228088262598a72431a02a462920e8c592f9483ea9e4714e871868d5e3a1518b399a17228086760b6882625992aa9558ede2518c960cd818229c90c241da73e1b688a2a1492a5454ccc6946507b1d4a3c93e7cdba8ca9151293c65e86a4a333578dba4629151209cf9ea21963e4d8882628c934a223924528cc8264baa1964c2482758f8a323ae92aa2b48ac60d7888e338882528cd36258f958228b932a47e82c64aa8a4e28d934238d8a324c6879248391a641e96da22393355b6cca28fc890a94f5583560936258f92aa5b6932a8ea888e221887a472933647e931268c93195b6d2ea9b0963d560d2ea719963d22fc95e2878f8e3e4a02a8a188be9cca2cd4e7ca5a1b688a228da5414d8d2ea58f898e3e792aa0098ad2011803e2b18036223a8d2491930a3388662296936247197be0968db292e91b285da63647d5363328835679e52474ba8ad22b18dd233aa84d48fc2c60c451874d8a1993e7cf9e4ba91864b2887a48f9246a85834a8628ab62b4887a2238c7e4aa86d22b1a26a338939e4e888866be8caa30c9fc9491d37289a931948fc87a4aa92a6)) (q (packedGroup 6 0x228a66d11bc43268643cf0fd9a9906cc4960f381b211b990e15584b66b2446f12d9a7d06cc49604d838601881b207986aa68043cf12581360f3846e6809a8a01781e606c446f0f381361aa805e07981b212f999e0c084c26a941b306c8a9211b46ab04d9a0667b855e0189a222c183961aa8fa10f3c4960f39a021559a050f3c49604d846a0db815a01781e63fb8ff23bf8fca130846e2a88f0202883ce0f1842e6d84a8f649855664a43cf0de89ee27988a222a8b5a0c083ce055a59d125c51a04d859612586aa3e88c3e2a3805e0798fee0db8ff23bf8fcaa8a846e2f88aa212d8f020289aea22988a20de8b5a0f38ade0ea858a2c79aa12a3c13612586aa3e88c3e22988a268199ee0dd85722a38efe3f2aa2a11b9a162f884b62c999f22a5cb5a2b74a8f6409a211aacfc23f9846e2a78521125c4c204d9a1e6e081e61259aa630f8fa23f08fe611b8a9e14a449704d88a6228837615c9bf266c8ff63bf901a3f2aa2a11b9a626f78be22a38a9612d84ba2c984962b79ae26e68b561aa9bce5cd842237b850e2e14c3f01884060e2456f6b29ae615c9a7d129c9ee27a8c3e12992d615b96054b5db02227893624682b667d939e22c943941cc15a27386de279880622788b250797660a287c26d7452705689ce1b789e6201889e64e958663e44a730f86de0568b1a279889e273907220198224b5993a1f084a60ed976602488b263e44a764e87c205684aa129854663e852664852d705689ce1b789e62019af62c0889e24d891a65784aa129854619182b64b5841e6649a1622c828a502599301981361f08bee05896ce3cf8f0a1438c394b5db5e68092d66cb595f05689ce1b789e6201889e0ed969a024841e68095866d758236bd8436608990f12d9ac5608daf630f907210d839a608889e24d891a643820622c828a0ad941d643daf610d839a35289ea27384b66b799f215b8eb20509ac9608c4b664353a339f992941cdaf630f83762278936246958241c84360e69822657820622c82b650784b64e8595f10d9af6657856e68784e267c595f6bd84c227b89ea5819a1d608db621389ac541ccc3e6bd83765609072608854a1309a1d608cc3e0dd95826bd9072608991b27b89ea183582315b849668098fa107969941cc89e24d891a08188b20ad9072125941e5a69822107859a63fe65263f50730819072628c2ee51058231309b61510c89e54e507324689360ad889e6d3992a510841e5024c3f1138c3e352893224690715bec4c26bd507334b8e22a4f4c3f5be9af641c98226e28bee1f08b0204d8e7e30f910e613cfc2a8a582327b89ea5819a1541cdbea22c907244256fb1139b161b7815a279889e273856e15184961918806608984e6cb9b4267f9ac26bf87c222c83ee5be584f608815a27386de2798806113984e22c9a0267d9a161f099f20fb96a9613c15a27386de2798806113889e62896fa613852614199f5628c44e22787c26c69b5e6089ade0fb96b1608c44e6664527149a0c95f5d0464479102a088b895efccfaa4357b31eca5b15ebc3ee5a856eb1d1a0855b6c0823e2563f2c38d2e2f455832d29581561c8b21f09765560c8a62288b0e99a54672fe8ce9518c0a603a414339f975501dc07622888aa050a6a1510da060a299294e8d90e0a299f14e7d9f60a299194e6c3b21605397255a2f14e3e1fa364538b18682c6a1953871a8a15e3b2537f374867917bc5f217b537b1b18a8aaad41fb07e824d09ac26a73a537329e8a0e7cf536f0b6a6614dac712987a4ad4d9ca0e259a1ea94651a319891a1240c06268e480f240880d477c05ea3e50032599585286ca1a477407301c90014d8c05268d4a032548a014d6ca2aa4753570c1a7ad4b3cb024b3535339897d5330c352330472f257872d4d0ca0a80b46fb2c286f94cdc48a834532f374a56d4cac0d6702531b257a9014c4cb0251052db10f9aa94aaca12628410b39c81094a6e20e009527f126995d305c152305470b28e8709495c8660095223009a0c1486ce665185213274a05547ec95a8d5504f256904d477c95a8d051d773ca94931ac17a31a46fb01c86f9474cd1aa019cdd473de1a78c83ee779518b284a5c9453ce7e45350732fb813640e8fc211b50032c2a7520d94cf32bf9c590f9c3e64008cf276950030fc83ee608470f28e870d3f1e6467e04cf31019dd1105cb023f143fb0fe841633c84221079c75105c3fa71c9ee61099f050fec3fa10583f20fd9c91105c3fa71f84027d043fb0fb83fe0fe9c810f8c4160f89dbe0fb83fe7a8441740097ae10184167bb50037a29e861089e8d0f8c3de0fa83e10caca6627f89360ca4ffb301a0cd392c37e007803e052833137fcafea0b4ce337f8ce23408d067984ce37838cfe7824adb28499912b4e2be251a25d2b1c65a58d4827197a1491b6c11a96d419304c8192887435b0e685be1154027209a74a4aa86da009835a44e90c281982c64a48ab7065a9f51c1c5beab7435b20986da1c1a74a00982c6) (packedGroup 6 0x4b581426bd8c120df815a22988a206ca0fa3cc8f3681b9012a0f9a7e2d691062b784b22c7861e163868617a9a9106cc616304837e22988a266799a60e28b5a4418fae2b784b24048b1e187858e1a185ea67140b340181b20ef92d602c81426bd815a18e8c120df88a62289b4e6a39aca12c8b5a5608ade1259b7a6408b226e18fb26dd904695e83ca10e992906cc3be4b580b20509af612981b2177853615791066b99ac26689a7d177d1066b144a70ef92d602c81426bd9b6a0df815a279889e27384a60f783f20fd9a8e6a699061579582a039aae6a888065619a95129cefe14d855e132999e66d99da64d83890efc0b20509af6304837e0ef84a614e85661558a9e1779b326e19a066de9aca0fd8efe017837e30483be6de88a222788aa052a50a0eb804a66c80a202d8ff22a390463c8a57a03a96ea6dd45df17789ee27384a6155856614e81426bd837e30483be27a88a62288a963fd9a1268883f630fa50a122839a0ec9a163ac8d0a39f972e88599e61ab83226554ff7155856614e8ff6401c4ca6774ff70df8c120ef89ea273a50a122839a3ac9bfe0bb8fde6cf9b420fda8493f7c2ee22781e666c8ff23f98f0640191de18988b239f9bb23c0e5b221ca0852a5c4a62a781426bd856614e9ae667c9ac20bb8a96942848a6b799b239f96ed2a5c2ee2a54a9f10b9ad12a5c05e6b99ac266999b283e8f3a3fc45df129855614e89ee27a8605129c1426bd80b21299b4e120a50a44199be1329ac5129c0b21299b520509af622786161a185de5cd86b20d4a651177c37e30488a622883b22b78b5a1319ac5129c1426bd837e30480b222988a212983b22b78b5a6b184ca66f81ca69044a71778c120df88a6228a50a66f85ea13285866b18b2e2a543bf22988a22d28b1a2b741b34419ac902cc1b20509af60ef8482179857294291060509af6177862e5cd868a6b399c66829ba26cd836a04c80b20179f360798ff249d8f010efc1b20509af6304837e22988a20ef8b5a2b783aa6b443bf06c81426bd8c120df88a622883be2b783aa0ec8b1a12996990efc1b20509af62d284a60ef9aca67c9ad62a7868e0bb805e40590123ce8fde83e99a6942848a6b78d0a14543bf2d28b3606c81426bd83be9428a9330f9bfa3bf43bf12981426bd837e22888aa122839a0eb847201280a22a494f63fd9a066849a161a38d0a14583be3f64ff70bb81ca6924a9330f8efe2a4900e0efcef60ef4eff13299c130fc4ca66546ab1299aca67c9ad66699ade1a3805e0bb8d0a83ea09e14544a70fb84226b541b316581426bd8c120df815a12986aa16484b206c84962d6845a0f8859615f81426bd85ea3bf8c3e6a399ee0bb94f53bfcfae4048a9e1319b722a49a092a7daca67c8a931a382ee18746ab18e84a5176da161f09a0d129c5960509af6304837e12985e6162910606c859647544a70509af6304837e164910647581b322988a299e4143056889e24d891a11a8a9e3fd85961768efe050849e06c8d2a6e29ab24de9bd61a3a6526e782b6040a46906cca9e1768142056846a12784a61aa9521050ca9e3bf8b5a17684a63fd81b20e0846a05688a6228854e2a485960e08932246814234995824378e266889a1237b9785050c46a05689ea2738eb2050975643796066e28e7e6ff50df246859624c939e38990de5e19b8637b9b794e7c89e24d891a34a9b1654882b650851d711683e25a645db06c85461298ff61658a9e22784be12e8efe2d685da4e79a926719b96101a0a22fba0721ec87c24759b914e7e26617699c5129c1b212984ba1769ba5129c4a668941436889a0627a89ce6858eb212a8141129cff62a784a66ac8c3e3ec8f3a50784b612f939d507c136a1b44a70568ff606c83822a7846a22988a2227854e129839a0ec84aa2fe95822b78b5a50782ee5de9bd26b583ee54088b26eb87ee96c577b246859624c8e26108a99a543541f246859624c8e262279b865079b7a6dd8dee108a7f5129c1b21538ff6165846a227893224690de6e1941e6dd88b21298e266de8dee5de541f227a5b282187ee1dc9b7e3429b79437c9ce16589ea227893224682ee5478eaa6ff8e225d58d5e5494ff706c8ff66da853a6ac4ff706c8a9e04d80623fd984e50790de68085426888b060e58fb23ce982205750df018838204d89ea2739b6a150990e5608eb25d5995e3cca06e43783962c19be1657e86e0588c326df590f0e1846a0569bd66e785b2143aab5640de3a0e58b066f4541f50781b1613c38606c846a056849e507c5366da4ff706c941e12e8ff5507d41e0e18a9e11a815a127960654898232a786ab12d84be4e782ee1aa56073499be9507c06204d8afe0e5984e3e8539f6b283026704ff714d8ff54b5c06201799ed3fdc5da6d44fcb2b98c393f0c0be91a4eff12d9ae906cc1b26d24aa36d988b26d54a9f1309bf5146cb3a1088dee20041b311a89ee27a851a06c86161834a930eca66a12a46ab67c84c212f9a1e0c09995125c8a6))) (q (q (packedGroup 6 0x1769bc66859bde6d09be26d781e62ba851a12590f1176c3aa0509af61208c0615bc63e4cd887e323455f1689415149dbe237b9b5d0e1c89e3c08c1e246843a15c89321558e260509af6179848218583ce02c815a27989ce20185260e187c230f9bba6eb9b3a6ef9b562f98b3a2b9837234e8dee4a0a4ed0e1d69a2468932389838622797665db8aa21579bf26f49bbe3408b3a94887526528432133856d157cdee177452705689ce279880624689323899a121769a226808dee5db443b0f380b20509af605689e624d89ce246843a2cd88062a3848217985721559b160ad8a9a1579a1e63e9a0e1768d022f98b46149455f3ad992e1579b553adc89e1f0976650688b22a8828a6524a9b24689360ad8b362279a1664e9bb26d09be26d7805e22c828aa83940a3d384362a69add30fc7c23409bb92a3db8a30f844e10e8b360f38a8e17682ee6f0889e54086e21e094f92a3c15a273843a2798b3620183ce02c8a8e0bb9a1e6859a0e6798afa3fd80664478f3a05881c204c999530fc15a273843a2798b3620183ce02c84a630f98fa64b993a0bb87c22a34c3f10e8b3630f9bc21f09be930fc15a273843a2798b3620183ce02c8a8e0bb9a1e6858b466838afa3fd4b47014911e3ce84ce05899f204c84362d5a0a26654a8f53f839a54644a76df992a6819b826dd80522be87c23fd9116447903e3c78f3a442816205b800a08680e510ec3ce0509af6240848a10e8b9a5a6443b0509af6a84848a0f384a610e969a1599fea6539b6a689855f0a29415129c1426bd933618f9b8910ec1426bd89022d5aa121228c060f3837e22988a2227969a11291822e99fea821843a67ca10e30f443b22782ee54795264ea8aa20a285a263f43cf02c81426bd892e24c843a40183f20f384a6240848a2d99b1665344a740183de6ac43cf40183f20f783ee02c815a279889e27384a667b83ce6a29aa66419aa2a0388066a58afa1f08ff6445903e8329aae15784b276c9a8d129d0060fb80b212984ce6d844a72a3861640183f60da80b214e85663ad9a126f39b3e6f482ee2d18d3a1294eb705689ce2798b3620189ea1858eb26fa836a41c9a1e68399fe6888b462f986ca2be8ff634e8eb541cc2ee41c84ce6fc50730da8e7e2bd921656687c26ee9b3a2d18d022f98d3a82d4a8f40183f60fc83ee0da80b20509af62a390726819b4e6df9b826de853a1598be62d18b366cc9b866dd8d3a2bd88b21b290ae411910941cc4821559b166d6500710e9ae93fdcd022f987c230e45272be8c390efc37e22988a20ef44973f99bd910ec43a1258b561498a970f699d5149c526103840a64c452764184266a644970f683c910ec49611b8a960509af612589020f68ff610e992a652848281d852664b443b2a58ff60509af6125890210e83da24d891a10784264018482155a0766d982b641c9b55401c05e6df9b866d39b7a14e914a2cd9b326709b760dc81e604c80a61b288b23ba903a4424ff715c856664a841e6d34a970509af6125843a0f680b22a5837ea248ff6650a0a213698f13fdc8a222a807e6ed4f376f18eff39f9bd12a5c9020f6841e1098a960bb805e15385666cb9b5a0dc81e64528b3666f8efe6d54a970bb805e2a59b666f4853a4528b366d199da6ef83720798eff04c80a683e86ca8374a9727389ea1858eb20bb815a279889e2a5914a2cd88063bf9b566d78aa239f87c26274eff0bb889e14e8efe6d09b3a39f9a3d3bfc2ee01783720798efe22c8b024539be93bfdbb26738e7e04c80a683e92168374b3722787728214a972279b5a6f39bc614e8d0239f9b3e4b395da6eb887e96c49030df88a62288c062c98add125c43a0f680b20509af62278b362d5849610784266d69bce14e85661559b3e6f49b7a0dc8d3a0bb84a6122a07654785df22c9bad129db7a6f489ea2738eb26f18d022f98e7e2bd8c364858eb5125cb5610e83da02c81426bd89ea273849665099321088a8e64986160bb853a1599922652837234e84a6122993a3ac8e7e485a0b9129c89e81d951e22c992d125c3da0509af62aa807e0ed88a222a837e02faa8d10ec0b20509af60df88a222a9a1e10e84a62d59a1210998fa01f80be012814a12544a70509af610e80b268783da11b98fa1099a124528497136999510ec3da0df88a6228889e4b599ee103840a68498fa4528b56a03999668381322c283963ec8f3a05885da0efcc0688140b368981426bd80b20efa50a18e9b890efc0b20bb83be0509af60dfa50a056863a12c95820c09aea0f3843a39c8626403a06ea0f9ab10f3c3de0f3443b10e83be4b581426bda50a056863a12c83026ba9ab20f7838a82487b2349a91510ec1426bd837e94283be056863a12c88a6228a58a06cc83681140b30ef80b218582ee40181b20f6843a66799a61028b5a68698f110ec3be4b581426bd815a04ca0fa3cca06e10e84b24419a7e2409add10ec3da0df958210e84962d69a7e1039ad510ed9026b49a7d06cd00618583be) (packedGroup 6 0x453d4e206595a5452cc2e73150af14ba0d911fc2e28bb847e42b414b18d8149437c5ba9ac4c439bb83b511fc47e30b9515052c6be1b18c2e310888a16c814911fc6364378c42222a87a25a8a1229c90c680a90c28bb8c2e45385b2452814b11f991e1ab802a007814a04a81dd453e0661ad865611f85ea9cb801e00e824e1618d4a4c696352e6cb9a2b7514b19f9149437cc2e437904618d867e8e28656452e6521af50df41190de9b650e316c8e0e2f550df43786369da9635437cd4a2804c2f319864e3a9a76aa8d82e2a2f8a3e41c90ae30b8ea635290de60390be59250df3a98d4a9348a0258d50bf096a3264c6859642386b6819a9b930bd0ae55394ca1998c2ea9e954542bd44e4f88866a77943541cd81e50f963a352953e096a00e3e3a02a4c697fd285ca164e5504728f86366fb409fa50809d404c022010824e83150074c6a18e9cb4ffb77c9e1a12f9d253fbde961389e85381c89e3814aa72a99e19239ca3e2394feb2fe8d228464fdf2aaa50d3efc66e1af4bcf865866e2f3a0a63778ee13d3dc260fa9c293cdd1f68df4f03325a78d3adce5a3abca428054e9f57e86665c94e3f28e89828904def86c81ce88448fb2bd8fbd0eac6629268dc237188fa38d8a5228a82c645583aa8958f8e86f8f4a4d68bea2bd87be3ef43ab0b183a936bc50e02b4dab39994850e9c01a16c83a68f34d7744e90ce44d8a121678512a72a3864eba371351c5c2048a48d34fc34a8624c8f38fa5ce3a34c83194a939316e01e47e4c3f39986112d9c69e407902e879a23e9454b476059cde6014b3b07e85812cdd4f616795452a8c81e818859a5114a9b24ca67d2a4c996374a3fd2a3c66a18b86b9286ca2a924490326785c68ed48a719d936d228ccfe69948772be80661bc481f5a8a0625af48072bc841a71648033c7a95d1aac01a82c461f2aa9a59179cd7635145df0df85ea64245db36a88d515cd49e9c2895225794a515bc4c277c455f7d49d4e155c4ca7c2452730c9885146e1ba8d744a71429ef9123cb162c4a241120e34a3a3447b0d89e4d10ecdd226383922c48e290f3e2f60ab43bf0c09f090eac6620e1e04e92641430d5a5c5040cd024d640ef170a0d502cc0b20f380ee4b581020509af60e28fae4048fa23f99b8a68982ee18786866e985ea3fb9b4902cc3ce03b92d604080b20509af60ea838668983be1238c060e28fb2411843a6ff863e3228c821ec8b228329bc110ece9e93943bf1239bf6689838a3ed901a3ec90463e88fe60ef85e66f59b4a2ce81e62bc8802379843a3fe9bda6ff443b229889e1ec8c5a1fb8c6236b9bc28329bfd0efcb9a0ef43870ea80b20f380ee4b581020e28fb63c29bea0e1881e2bf889e6f59bf69db8be63fd874681c9bc21ec87121c5a4ea2aa801a93543ab0f391750e1c89e6fd9bea2bf8d022f98ff630e9bc21ec8b163fa41036ac80ef0ea839a03b838610e83ce02c81426bd847a6e081029e084da670447b0ea839a056843a02c81426bd889e24b893211e89022d9a78210c842e1499fea1a3a652077447b10e80b211e881e97b447b0ea839a03b843a0f380b211e848234c952111ec43a6f543ab03b838610e83ce02c81426bd969a122810211e9a126f182ee20783a911ec0b20f3843a0e180ee0509af65a6848a040847a0ea84830bb9a1e68584822ce8ae63fda51e20044832279a1e6859a0e2cea5b282187b21d1a52111ecd0a97b41032279b7e6e09b7a2078be62ce8ae62e190f642f8ff630e97b26dd40ef040838610e83ce02c81426bd969a12280ee6df9a1697b82ee0eacd3254240ef0509af60f381025a6848a273838610e80b227a889e20783aa165853a1598eb211e84826fc9bd26e19b462ce8ae60bb81e6540950a479951203b8d3ea828a1a54187c221d94fd03bc3722f980ed120cde62278d32816447b6879a1268199fe688837234e8e7e49ba0b90eac3ce040969a0ec81426bd848a379838610e88a622783aa36b847a6849a2237b9a0111ecde622788a636b84820bb95025448d5e3cd977a6d943ab27389ea0e181426bd83ce040969a1228ead040c386146839a0e989ce10e83ce02c81426bd837e27a88a222a8102052911201280b6118853a1598eb25d583aa129847a6859b423f79be1129c89e3c084a511ece7e1339ae50eadb826f78e7e6fc410302c8102149842e0ea9ae213299d10eac4ce13699a5040c3a60ea843a02c81426bd837e22988a222a892e24c8936246859615582b604084320128b6611e45570e1851a0e6815a10e889e157a65207784322a486a9149db6213699bd146c39a0e1843a02c81426bd892e24c893624689022d9843210b82b66da889e1579736125e6521b144836de9b4e37b9b850e1c43a0509af612085721558386125851a3018b2615b451b1499bc5125c386246843a15c89321558e260509af612083ce02c889e24b849681d970e1468b2624083b64388b65146da166f888b26ec44970e1855615c81426bd85e610e80b2)) (q (packedGroup 6 0x2b980a584961a18685a25ba96ee0d29e4e21e863a50856ef603aaa258d56eb168850e866901e819907695696360d2886219da7625f9818221ea8aa5f3561b584861a16897fe891a29d584c0465e556070969587143aa6d417c2c68774f73a58a5469a24c1b3dc905d1eac7aa30640475618045187c35216d861d561e9ae5d14f672f0839aa41461f267a87e65195865d7861e999939e3d955071429f71011c04654e525b39caa3658852178199505011c0462239215011c0469da86325d1404748580460b8835e2188cee79e8a875818cc632998a9011d43a4858a860d7886233b9e7a5818cc649698ae01198a9581d8b26334a87485835e19b8e662a1a192a3b89da3778862811862e18255f70d7a43d56fcdd2a029a4d561c5ba90f54235f38c8aaa59e75485d53a50e94228bb97fe50882e2485552718ca769508d1ca508551b93d84d6946542350e94225ff9217485980d181c9f227d8605508d7fe8a790c2819980a508a8ee335950758da68a5f9542350897fe5f3a29e433913625a963602ba38a096a4c230c94fb13484fa345464b1928a42363a87e31b8e51508c87a508549f0b1a6b9521cb4a38a4cc30608cc1508c7b2507c32a5ff541b13e8d19502c1ae009518f0e6918d4ebc3ae9c653ab2b580494e7c11e96e538336e98490cac32a54e5283347a24a37c464719186b545ac196920432b0ca97ce4a0916a4ac97964db920a97597454dbea9e58d520b603980a48298054aec65e4db52b34ae92b28e496354dbc61a2d9525b329967d45ad2820ca916a5f3517f6038c02602516b45a979645f936e0b1980644e90c28198ab669c517f5e582c6284865a45f980672396b226c974545ad16a6c29796496936d4dee5fe0e6a3f94dbd80a4a9c78e02b525b6c285c6267a5e2a938cd63348cca8cc9f020098656889938249692771418f5145ad16a18f863a4db9756300977d45ad16a4de97464e792764a9878e634539f3638eb545ac5c60b18a12878936e98a917e4e5869e141916a2f0811a119839a5d15397186980945ac30645a97154a9d2a6633537b0b1987a6208666329a616430a71223c88ee912830d4dbd8820cb987d4b3cdae1a752835f392820ca52a70cb98c94a0d2824a992cd4b5cb6a6c352cf60386c319b86c14a9c33e58d92763ae867e9bda01a601a6fe44e90c287998554a0e196603833e58daa8249dca120b186665d88e3660245cf173981149bce369268ec213c84d67be516b57d832e5c4478f196850e3d4432f28499650cad7ce0ca943a0cb97ce602953a8a790da40c90c2819979618692ae4ada55a58d914260386761e380ae143a19a168a332601506f4ac92ba04381da09d478fa949806168a19a14197461e396b1208c4626af845d0cbd43a25a980a9e290ce44d90ca8a190ba430a066283953a18b832e603866e9f6a19660196b2a4ba3c65ed882258d886e02ba5da2de850a26acdb28f6a25d208e68a208432f283953a18b8e3698b963619a832e54e8a0e38da62e58d866a25aa78a432a28642e90c2879862e5ac89aa60185ba41b4c2b30aa6a926ae51a8f18cc65ed882321097e51e7c7f212c478f18e839a31a432f0d1a8dd0cad7ce0ca953a50e8a428a790ca42e863e0cb980e45a80ae0a798065d1aa9a352a65e26c96b10cbc63e39697968a790ca42e8a420cb980636ea33ea28432f18f8d8e3ad97450cac2e249b980e39697ce2908a6a0a785729bd943a0d1866a0b6832e0ca81821e3879e49d95ba56f95a23288822a31908243091ae29c89aa94d5277060a29e430907602b97e6208cca2208526f0b8980e50e953a485e4d258d520f199aa3d47ec9aa58451f74a9a2bd479ce662a651df19ba6012a6c2da29986769558a9a80251773528b6a4cb4e57329850e395514b30585ed438e08a483504725c80e25864f1355397ca5fe97e26039a3202b4c2f264834209b82ad1becf121be4b5f7269ec21069fb1272c1ae9ec49a35638a71239c96a8f245cb396907289d409302483528b245870d485ca971409330b8636024447f6a099d60774093024847e0228c560ed85b207586c5125c0aa2cfa741101c4067b59c6a1099ead024c09211fc47ea1e867e99486c616c969a07dddc279b840e786414b75384be7c884da74d409302490e219f85b23698495024c87e3a98092026888a98f409305285861528092a1e824e07d8743396860d161d0e22228ea60dd847e23985b21b18e1e0d7834626885869e487420f090451d0c14a0f58b5e2198e5a89d89ca27389da1d0860e07f827d161d0e20dd847e118858649586c6070814a14ba77289d89d22768155438cc560ed801a0f1847e31583b6024807e81d867e5a683fa15988e6994a62279b5073276860d411c58614ca3c1104c4067af9eae1079c69101c41272584067224413104a65511fcd2e3a9888a11f86c61598ea61b1a6ae16c90e25a68b562a9447f34b867e411a651052c14a19282e28bb8ea6369888e11f9071052c14aa1e9149) (packedGroup 6 0x48945733998905116c6761168022511445b086845a00888ae15c867e2878e660b6aaaaa49981629c90c243290768a192720a4a6ca03592ea1658aa21188bb236a5273094890e932818206b97f291f887e5f6445b116802249c5283196964149cd446489d8163bb9641240e36a786460b287a2ce868872d116c2da19d8e66240802219fa92611692261828ad22a481c211883fa5af52271758446208460b240860a2aba55606b9217377a045116c6760b68e6619f8022240a92611685d620892162b481c22a4521724086760b68e6619f8022a49845a175882218292168118dde953521706b81da9d8445b0f8845a5af460b19d82da399a9261828bca184853615191d52b0e77211549032b08902008921647681ca2b452174858a932a4a25d485c02224091db2d2a79a829518f9078c4e8b94e63034a1092f2c63aab04b5f74f9f4e7c549032408acf19da009240c9022b0c1ae2abe5562a4c676251a4c9240cb4a2408cea8118e622a48546184c6760b686112a4c0222d2890233a8aae2f28122398a04619d82daa498c3e14d8455240cb4a811aac120eddca782840270c43e782399510aacb5e5a6402300882aa0a7cdd2171a83234aaa4d008c2aa22382aa0f980223638d4a37488aea93a54e3328cd24958656889829e40485968c9883a18691d90a7c63a49c40232a498c237488ae953829ea1c92561958022165979e20e861a8f4918a52a483b880943d008c02285f43e70f982a9162ccd600940230e08022010837609385890f9cdd2955829e0f9857718696450f9cdd2955a54e19583e616585750a7ea4e33580263998dd218f8d8e0a78c562769952486457788096390f9ea4e3358026374867e95583623348cca0f98e1e48ba2250f9cdd287baa4e33580263348cca9558baa2f09ad20f9a22648643e700c80220dd922604a83e50aac83a0aa8901154cac22b3443b307863a46342ab374899e1718e2a10e83920d5a3aa21889d62768ed6860939e0aa8576154a046183520b898a5bd240c0ae20e89022548a1e29c8dd2a138c96433913626785c638a911b2da8df9388cb6a374850e1a786568f68ee1286c9ee0c9490320e899e37485c63888d9638a911a399a1824e7850e374a54e195890228691771869819286c902606869e408899e1718e223528a1a08182b6094aa6658e511b171899e9c890ff4b09eb541ec65a550457715d855a0e44acf2b38ce941bc84250b483ba9488392b6cc1e2da8d11268cb7e346414f291814d20ec9a220e8adaaa0962d2b6e40e1958adaaa0943120ec9a220e906e21e943141bc9a220e93e202b943e1e3944920ed06e20e887a58b483b41b80ae0868a1e58ea29e43090c641d8f7a591962e18682fa26f8872213962a58c8caa20e506f0968eee41b88be956506f71598193bbc25a0b1a38aa61a29d2e2c19660049a32e289a13a8ca369708e4e36383924cb8ea2170a0e937ec50e3464b8b2e2a27e9708c9650f89529c480ae433850e44d94163458c1e9a54b8b90386569708ada89f8c96363863e3a98c1e58ea29e433913602b850e3454adb19f82c6550a3de5e7825a18588be0d89009268c9a22b69646374861a2e293f24fb850e8cca84e1958c961a78c6330c902240aa1be44da8a645d8d112e2c61a287821a8cc8656318a39a02b84831438c321204adb2e2944a0b18a1e1868d720be80ae186865a143869e2b6902135cc65a318cf7a40892cd2e2c9a2956825a2e288be6064b8b8d6a8b9268c7b222b895226890c28198c622e288ae1ec895226890c680a8f7a287931a1cb821a591861a39e82f21f09371318e55a4a994492e2c8ae1ec895226890c686f8f7a4fe93f21868c32a298b8a2b6e1be41a8c322b6a8a52e2ce7a4dc4adb22ca9f11f1d8061f194392a6e2e611d93511f1c7c6011961a58487c6205885e2b1925a1688a9a4e586992a6d21640747c7601943a1f18a5b19d91f69558946ab847c72a688165848a5a205980e39c89761688cfa36e865e2b68a265ff913a87fa3725bd900207b90c2431850637e8aea32c8cbe879906a94089ba3908d723bb911a43f8c362e2a60a1f182ee41e4adb36e97ce0ca8a42318884a95798a6352935e8baa6712a6c8165848a5a48297fd296ca5a2a1c34a47d4a5b496980e602865e38d861aa8e490718fa3f5205c0ae601881601196122418862426936e33b8a861439f7d241d61220597fe44e90da40c90c2879aa766038e6635d96b2aa7963651d8596046850e44e90ce44d90ca42e89661e38906196980a5f98ada46297461948182244839a8f384661ce8b6a3469282325a52926ac1a6034481720580ad211c2da3968a3629686768b58a9a80289323778846919481750e9806584942226a906e205aa56603506f58485a241b49ab02b943a26a980541be1f658d49ab58485a25ffa29e433913650794223968a265ba82da5d1aa56143980e19d8d76a4996b20e6906e1178b6a26aa1c95bac046586c362011800258d5423601943a)))) (q (q (q (packedGroup 6 0x43090c68798f7a80aa1be0bc872e4d687c21b2887e4a7865e8b08eca3718cb223e48bb1868e92352821a22b865e5d281fa5ad850616689b6244918507ec63a2f085c207e468b2879836607944e18689529e2821a4318f7a80aa1be8e682f21cb8e8e1f0887e5f841fb0e69a7a119859204381f909ac26a89f868909ac26a02b44ff1368f450daccae3b2426b13f826a73790ce44d90c2879836a171868a363899e00888ba5d68d8eaa6867e312863e19ea7861799cde43290524318f7a430a0662548a1e592930a5f882c62ada63632097fa24396c6216941e5f24c4b196964922ecca6a158db24468e2513fc36a1a28e5a18f82da65482f79ec940a8e4426b1a2836a00884fe19f867a6078ca6143865e18f85c636388ae0bd8206164974aaa6a5b276282ee58e8f4644a88baa1591b285da00e0948dee09a48bb2678db23898b6a34642f7363974aaa68ca61438a1e5f4963a0b1907a3d18f76423912a0bda4fe22e44ff0da868a396863e0b699524b2a3910dbc5e63638a429578c6e7fd8c4a8a08ba2389436b0da80220db944e13f8ca685e93e113fd43e0dbc68a0da802222b863e3e1865e32993ee0db96ee3bb81ee57b8912166a6c90dbc68a0da80223e1863e3df436b008868a18f961a36388ae0da943e197850e3299cde43090da4339416879903244d96eea1586a25008db21658dfa2da8b7e389899650b436b008868a18f961a39c8a1e086865e1438ca63df9cde07b90c24318dc63708fce879a02a3b2872e39186ca456836a0db84fd3dfcca6143865e1a2895e39c8a1e22b974a4b192be5bb96b61668f7e1a856ef36385c20e698762cea7ee5bac10e8f3561b607944e2879cde431a02a1cb86de43690324309076086850e18f8d8e5d68eb65f8a4b25f28d465b1859a71786a20948656932818206ba8aa5fe4f873e1944d52ac23e52a42bb09c80f60ae45e73968dce14c85e552ac6520eb8591508c652694541f2dfa38d4fbd60a3bb97493e1d81e3bb9649040ce363dd8f8604053df27a89ee8d8539f0e69a7a15fd3de15f4e932878e914dbe8ae8e0531b8a08e253a4ce928cb9319456dcde431a02a254915a88c88b94d4d69e793519b18e960942dcca685e4103879919a0408ec9425c37a0dd845541ec66223c88ee0c382bea154f7f4e1901e4088e46390a1e680aa236371a4452e2c50e1978c76a78869d1a2c68a0088b8a60d8f7e02b850e32983562188f8333b9e113dfcb8a1a2944a02b88625fd887a5f79a3222197c51a2cb8a2d086893a2ce5602b4b431868e3631d80ad1a2c02219f8b420c1867a1a28356788468b00880ae1a2944d2d0cb4221e80ae59297e214388628b78c3284097f92d0c8ae218887a51388863c4468b0b18a5618680222878896086895e60a954209682fa3528d5635993064bf8f763df8f823e1a2864259136466961e0a4872e32385961a2859a03586de5b1a48e5f2874a1d490a63468b4242d4b8b0088b8a186861660d981a2549cde43090c6879a02a3a2907a591a17a4b3cca602b507b0ce85c62a24e8b28780ae4bb92f6512865e329a4463b28dc63708e4688d4b8b2e2907a3a251d7254a17a737aa7243084da989507b19f867a41e86627ea863a4758c025d551d7a5f919e606507b60780ae1e398353a2cb8a28780ae58e964a254936d2f7c65e5924b8b2e2899e2f7826e9ec833a17182de6a0819e06ba85e0ae80268bd9e4e2ae8aca0dd863a2f491d52e2c0ae2e2907a3a28a1e086895e8e692ce73790c2431a1e686f935260d936f143865ea9c53533a38c3220997e14b3d81a5f4981e1978481485c63a5d54b8b2e28a1e3a282fa086907b512944e50f865ea904e8b3dd8f7a87990c6737981a209981d31dcca61979cd12e2c0ae27082da2878b8a2138a1e31d89c226f944e94b943d31dc9c2287895e41eaaea1958e8a5fa8c76607507b094a16e16585c29b2971a5fa981e331865e4e14e8b143aa7131dcca27344b8b3528b8a4658e8a6068a025124b8b88f909e737931a50f4b473b686562e2458b14385065ca445b194a745008c58a008845a0d599f9008c0222d18c57186982d314c9920d59cc12d1d216116858a223835602b850e18e9dfd2a6cc7631449d318696210f9c5ae1948e4e495a9663198c5627483e68858a9aa13458b162861a1859216008907a1168a1e22b98164b892ea2d1964260b895243090c643282c619685ae8198f7a4148ab698d97f2243884e32097da5af885a5f088661b8a81a02b527312c84a205685ea87c82f5320c5be0e6811a0d6a3ce0f09ff212c84a205684760bda9aa32045af360a871162d07a0088a1e22b98162d1964225490c2431865a8198f7aa9ca202141845a0a0802228782c6226a63648f82fe08482224b992de16b8266867457315c858a91652272aa8bb2a415217008975141eea9e116c02251192161168022590865a41ea55aa2e86163e3982e80aa22e3529319485ca86116490795592162b3445b00894461168022) (packedGroup 6 0x162c61a841a29e430a1e61628d9a26088fa9548db231b458b32fa29e43690328a896c1062c2f606281534918151062c2f6366896a2848982062865e88eaa72166850e5b080ae23e9755062e29e4369032430a1e625a82f6062868a493924a450418b3668982170818a1628bc23898db28b086561a6e4ca0729fed162c82602b418b251a551054cd8a06286fe054432300880f20bd8322185861a4e4981a13dcd9a0b6889e2998e5a0548a3ea0487fe80143230bd8d9a0b689822278a664b2865e16297d20548a266068e3612080ae5d2863a23e96b6a4c85067baa06a77f9f4a13d832274f458b4b092ca366898289682062e280ae902858a606870238da1ce1a6891223ba39530bccc647faad10bdcc2e39682da18f99520bd97fe50ea29e43690325d196ee1a296b130bc3064ab92b260297fe4ada9d650e40f303c8c2e368c34a8204cbb22796d28264c2f008aa5260340f303c8022a948c2e39ca73a054980d1ebc26e0ce82d629982da39689caa7f89fe4ea87ad054ce5a0b6863e6548a6628f82da2278e5a27f8732a048096362898218f85e6957823a98fa0965b4a2822b791262e7804a389815214f874130bea520088c2e603898236689b66078c5351398368a790da40c861a5d688fa5b1859a58548fb2f085c223e8e2530bc022a9480f24aa980e26089b630b97e21e8d44e60d80ae8a7861a4318f7a41aa1be1e84c2fa94981d290c4de7c249b709b833a091aa491e8e8a63528c321e88e8d212c61aa2947a71868c324dc87a3a7ca39a1b7a0111c0c59a5ad46ef1c088e109acc3234540f34d380f1062ca660b686ed03cc02209a87b2a94818a855a05e0b68a663668e3e1bf86de6078a124c0884a162944e5f297fa5b180e203c458b3668a3a1c289822278bc2170a5d238989fe1e8a28109ac02209a8a421ec8a66a9f82da396818a2278d8aa0487fe957426ba94975a213826a0b9c61a60d426b33b97fa02b8caa18e9fb9067c17a06787a611ca025062c32a631402316282e6274861a09a818a00889b60c1866230b8cba0d58c5219faa365cc85069084cbb0d589928df8356639886231acca68c64c2f0b989d21868c2ea8d8c6930bc9b630b818a19f94462a89ab530bc9b60b989d20f6839a09a86620c1818a008867e51192e64b780ae19e949e09690061439e9e3718dc28aba0fe2c18e4643b4bf306988b926dc2e6274861a0b9818a26daa3660b49b70b9802209a818a59080ae0d288621438ca63e0458b26d8c2e0b9888e09a86620b1818a2fc858a3e6869e244901e8798c6fa1580ad2fcc2e60d5a88a0818bf130bc9b606296420b782e6062a7b206992e222ec35609b82d6218802622e49b726d888e0b949b709a82e60628c2e52c865e1438862524a7be26d4c2f0868bf32e280ad22ee2f6012823e30b445b276a2910b9c8ba09a9cde430a0662fc861a062865e1168c6e4b992de59082e62ad88665fc4c6f06280ae42d9641116cbf232e8c6e1858da211681fb39682da65489ca00981f9116cda209a8bf222e8cba1978c6e3969cde430a1e6062845a02b97da329a44647f89ca5fc4da32fc88ba32e8c6e3689cde431a02a185818a511821a2808d4a3ad97da8e0888a5f04da309a8bf222e8cba1978c6e3969cde4339136431a02a3de861a0628a1e11692e64b7944602b97da0b99e261cb850e329a4fd32ec18a5d44c6f1868c6b062982d15fc57e1604c3b36893992fcc8ba09a9cde431a02a254818a287865ea9ca202143850616580ae5af975218e839a31a888a5f697c24db934122ec18a605426b062802260c41fb0b7833a0b6826e0b5a9fe84293ae012419311d84a1062c26a223826a07e8c6e22e8dee064861a3a486620b18a1e606a17a73797622fc92ee4bd90c2390887e819a6265f7a636099826206286eb21997f5062dcde431906a2878cba062915a08882ee91586ea42141933a4866233e8a1e06491d62facc6e606419319882c62948a1e2258c024558e36359a2564af92c60ea91a646c8f7a86f8f4a85d82fa96a813a2fa923e08882121ef8c3a064879a4434e9331b85761978c6e59185c658e8952871a2c2352a69d37bc1fa22e826a0088c6e22398365928dee60796c6312927537bc61a6079cde43090c68198f7a22682061b68252312a63532fc59a5b04caf1969275320c63a4e74c6f5d78d8e18f8d2e3a948bb09a888e22e42e773790c28798a1e27082e63b28ec632c8cbe370915926de3064d748fb3758f6522ec1fa22e89ca26d80260ce826e26785c67adaa4a23ea882081a4b24a549b7009899e17192a27ad48fb009899e17190fd22ec87e09a41fb09a888e07e468b166a2a107ec1fa09a836b19f8d8ea9ea5720f442f31978cc60da935d07ec26a008868a22b82f2512943e197861a8718b66352850650081fa50542f328788ae25782f2606865e7378a024368d4a40c88baa9c86a2841859a07e96c122ec5065b081fa5d542f3257821a33e8a1e1868e363a48d5622ea78a)) (q (packedGroup 6 0x914a55e0928532313a63e2e9a2e10dac0f2223836a00c8c5603c88620b1803202b948e5fc436b03c80325a296924a0887a186836a59d43cf092870d0dbc65a0dac50e28a84821a789c24088f7a86f82fa888a8a50c8e54645a42ab0ce826e0b59ffe26182468d4836a150a46d040ccce11d87a903cc32205380f20aa8102509827e00c964260b8cae5af427f091898616f827d0c8c1020c8814e00c8eba0a9836d0eac4be7c9436f26182da09b82de0ce82d6a7fa2b2a5692e2012432300c832260c436b09b833a0b583cd0c8ea9e040414f00c8022601410300c9446053810200880321f18a3e369a55e31982ab00c9751053c14e03c803260b8032008861a60c92e64b79141053c0f200c814e4a082a9053c102495814e03c8a1200880321f18e6619d82daaaa9c6e0c8836a315aa710dac96a51143231418e6619d82daa4980325af9752069c67639982daaaa925618e8bca229847211d852e14ca772069414f040803219580221f192ea4b89c6e60b861a0c8814e5d4432300c865600887c64ba92e271b982e1868e660b6a92614184d213196be5d482da399863a2f288a674c9dd611d853207081a50aac03251180328e29641069eaaa2088bb22e6410302b82aa04081a603c42ab0aa81020c889ca0ce8c690c8c03260c42ab04080f2aa780ae069c02200c88165098c5628481a60b1832909fc7060e6811a81f41a700c9641053c63a7d4410300c944603c81028a790c281980329569641040c02200c8816a1e810203c814e00c94c252f94b214392b9053c0328a790c2879983202b882660b41431949ff255f410339991f69558aae2b38dde06981ae070a046ab08bca184853615184128f3969903cd81600cc032223803203c8d9a845824a9148a2e263a082221887a07581da91090e298f8e1e170855a12c89d20aa40f300ca27e00c80f2008814e58d827e4e5a62a0b1980a02b980e28aaaa246781020be8596144820605096b109fd3968d68dd23998ed6325980a02b850e1a78c6221e97cd053c022053980a02b960650e414f03c802258d403300c836a00c80f2008814e09f83220db83aa1cc820650984fe02b86620b18a125d88e321ca91a21cc824a509898275da81228f8d8e19f83d21948eae55fa63e5b48c4e46f94021799ff28a085122e7a6121a844ff5b1944e166a74d0ead4262f780ae4f895ee8a78512166a1f90dbc3aa196a38a170873209294262609d76a048a3e36391be505a55e0db8c4e5b4a5624c643ab2f7964a1cc85c2a0486de09294262609d7628f8a12363922e4f8836e25aa29e957a56258b90c63078e2641a8db2a7ba6d10c8c14e09f963602ba62a2848a76430a066879a6366038912615427f3748e4e09f8732850855a8b4427f6c2a40e195814e58da38a50e414f05397fe58ea982509832209f943e0b1825a5c6a1610c8d63a0c885c219f94260d8867a89343233a2981d053ce4e5ff87328b4855a851404313fa62500cc14e36680f20c880320108246171a1569a183aa222a08a164919a4858c025a743ab00ca1560ea9639137c5c636684dd0ead2aa33e8beaa6082c6295981e4af92c65f48e360eaa25646991b286fa1764d6a6361ef89c5010c14e03c832200c802201085761e98d9a2608c02314457715d964600c870259293e248c922a35b470300c8bdd010c0f2053832200c963a45d80421c08db2954827d1c0e9820b1a166010427f1c0943d010d81a607943e38d8d8500cd2563748a62260889e366a14638685c62ea921a00c804209f92221e8ccd6a9345e3839804a11c8c3d0cac65a87043230538d9a178832a05380f21ff83221e887a7512872a60d47a3300944e300861a28489828a790c61e88f7a5f8a1da226432359193e202b8a121868d9a260a29e4318f7a0c890da40ca1be41a896a0a987a69c995ee9548dd6373923648b84f658b47ff03c832a05387fe4a99b1d1ffd64636687fe16593e28a790da40c8dae86647ff2608dd238993e202b861a8a790ce44d90da40c8e210cac14e366832a178981a02b960650f45e317184df85b87fd0cac0f258e414f00880f223e82a619f89b6a93925633597fe0ca84de43483624e5814d137c32a284924246a9375053c7b2291aa4e3358dd23998eda69d9e4e45285e277c814e27f9d26303802a91a84de77949b75ff917e58d48fb23e980a18685c626d967e62f98ca1968d722268f5214182065c2937a5dd49b758d97fe1e3980923ed43a602861a02b8ac6143869e407902e819a23e956a29e59e48ef1389e111ffcd9a091a686171a15686c9eb238744f7227870a28e82f780faa5d062cdd68a0a03e93840f300880f20628d3e2238eba0bd80ae299888e2638d3e28b82da4d38cba0d288862188cee366a2721238ce10bdcb42602418b03c80220bd818a05489b613d858b186944913dc4f62608d9a26d865e5128e362d98c7614180ae50088fa50544f726d943d0c8c9da0b0960d062c02203c82f60c8818a185858a49184f5) (packedGroup 6 0x29582c619692be4b1981a28a938aa99a2ba1a7818606388f223f8912098901e40890263dea02a86f90ba0be8c8e01780163ba8f5a40e822a357a9760088df222d8e3a2b999ca1d742d3053809e58e42ab22c881507ee03a58e409f0bf82e6027865e03c8576430a1e693d80f236e935ea1582aa02b81fa272974107ec63e07e42ab27297f5027c2e602782fd045c02606b92564a6409f0b782da09b814e03c833a0b589caa7f8026045a9b6027411716f811a0459096012409f9ec8182053865e03c867e02783d25a682d2841901e882409f27280260b6a9fe0ce826e0b582de197863a0aa82f25098e5a654804a8bd823e8ef809d0bcc61a9ec818203c814e0b4a36e5c842ab18e80f236e86960aa81fa02b42ab03ca7b206089ca009833a053865e0b4901e88282aa5c887fe5c142d341da1e60bca49e27298b50aac98609b82460aba3be8aca3220b5925e49882aa0b4a46e28e8326150853614e81b6a09a1b5162d9e220542e70bfaa9e0b682fe09b867e0b782e6396863e50999520ce89caa7f82d6009804a8bd823e045a3be0f4809f18fa5d684283ae02742e70b9833a4d444f316f987510ec14e60742ff50580f20bf8dba10e84f215da31243044f305382fe10e80f246d99e910ec58a03c82fe15d90c28798dba4d780ae21994350bfc2fe513843a19080f2053867e13c836223d46434f884f303c8032162857643290da43390ba40c91364718642229852e0b68e6619da926ab0847265484f216586e681844f314391c62598642229852e0b68e6619da926ab0847265486a213c839a9dc845e2da8e0282f8d1913cc50e19f85d65009ee62de84f237e46e70e68ac1162c14e50f443b053867e0bf8cfa10e944e18e84160d8a21a4fe42ff0bf843b03c814e19f813f0c1813d0bfc2fe10e93fe0f993f110ec0ae1908e5a0b6995210e944d120c5061ef42ff162944e0bf93f2105caae9558ace2f281ae377847633a42ff4f88e6618e803219f82da19da92606988061759f3a1b99f8d053c0f200c867e053841642687c68b18416053803203c867e0bf909a1f187d222889d212048a328d8e5a19f909a190a5d62288ea9120c7d21058e5627140e70398481271c67e0bf80f21058a3642687d227189d233e803218f89f6221942e3eaa7cd27dc67e03c8416426944d271c0f21f4814e00c867e10582fe42687c6975a27a228cd4a22849b72878a265f348fb167a3d5228c88627d441722180f21f48416228865e143a39e58a48bb14c9421228c2fe8c280f21f4aa56228aa311f4c7d202b48a31f480f287580ad211cb7622847d349682fd105c2fe28da3aa22384160bf803205388164f8aab221244170d282fe1f482fe2188886053888e03c887a5f88f12211841652048832ce9875212ca1e26d80f1211d3f221194b910ec67615c436b39c96210bfc2fe0da866207880f2053803219f909a1f1843a512436b220884a0bf80f20daa3aa22188ba59ba1d65a348bb276a9fe0b792f222e4883212836a23e82fd0dac84a0bf80f236e886221f97f65f7836a22097c523ec0f202baa56512484b03c82fe0538032186888e2938815120c95a2dda506120443b62480f10bfc0f20bf843a21242ff21282c60bf88fa196a3d20c38f928a1944a03c895a086a9f9212c2fe60d8a8659142ff27182fe03c843b19f90990bfc9c623e861a03c895a0b18d5e8618212088872e28791c246e865a10e8d7202b82fe561850e099869ea199022061a1be3bc884a3cc816110ec0320b180f2357861a1969e4a201872e287885e50d8ab63e38f7a86f82fe008843a50549f750ba42a50c49c727188fa1cb89f6a98887a0d5888e03c8d5e58b80ae2129196464909e42eaa1a8548206a2295ed27dca864f849c723e872e513964a4c0a7b20b78bf126dc21a168a1a6244a58123ec14e00c888e2054697143a8561978695228cca2346912a41da1e68a2414fa1e814d105cf0e525406f01b8415156c9f615640ef36580ed226c65230e48772b988a1201c67e2a847ff28c80f11efdffa03c47ab8dc80f1184ce6618447a701588051d7c7c221d473339a9ab91cbdfe203c472b287872d1c3c0c69fc47072bc9eb91c0c046557457744e80f100ccde600c420b3348cca33580262b741e31868e3628a80f2198a49e469a1be3a3857629582c636e860223f8f4a1ef91b285d83123de82fa017813236181e286a820917dc5b26b645e72aa8b5115dca2a895455b2799211008ce86008414f053a081151c65e312414f223814d13fdd4e1329f51053c35605344832dd896e1d7436f990a25d053c34a03c80ae21e814e02b834a18684824f8836e50c448302b960603c85a21868a2a58b8c32143a19a4088f7a86fa8a63a38d4aaab8e79053d6468f4905e51240f303c814d104c5f627f436b331974e4d740f30da8da203c436b03c8a2e8ea80320da964200c865a0b1867e03c888e25e9d7628b92e202b9446143a6eaa808f9a1658aa22748da6a6789b20e69422))) (q (q (packedGroup 6 0x1828f623db86de41d9136a2a8d1a8e181822da96b6932a7729d7426316b8e4e194889e3698a3e55f8142aa68c7237782610a6c00292f80f1098c36ea5341fb3938652000828200c9be68b48d4a21287c507bc01607e8576430a1e600080f21688282053803207b80aea1eaa7614387c63e187aa9b28656094869907bce5a194800215d90c680a90ca28480f2168828200c8c6655f87c69b2821a2128d628e9872a094891209788e61d4805a07b8656197869a31241ef15d90da40c800203c85a21ea9c8e03a8f26406a86a07b888a5f241fb005865200080f2168828205380329bc981e67a8e5a02b8c6655f87c6086884a352aa9a5f481fa469a02a8e0a97907ed35e79040e70e68652220409f0e89225005c01600080f200c80e6284857643090da819903207e8616186a55a399964619d8bca0b684162298476a49853202792f24be85a20a0867e17596c289385063da9c8e7b997c613b8bae74e81c20fe41fb0398576436903200080f216886a687f86560058282053867e13484c614380ae09881f909fc0d604380fa0a682760949179099cb6a0b48db2a26426318e8e660278362747a7e677541fb0398576436903200080f216886a687f84c619580160a0803219f85d618e8e66a5c9efd039c01600080f216882820538032606863a18680e607e809e10541fb19f836207e40e719f85d67e4409f39986760b6a926069401700080f21688016186a71e0998576430a1e660d99ea4d79911005c00203c85a2005857687f90da40c86a613584d2131863a008dfba0ef9d4d005c14e00080f2168981e8d39819000c09e00c82fe0989426205801603c800215d90da40c90c281980ae51d865a0b1830e2438ab64329052431a02a0089742213885a5cfa9a65ce402302780320bf82625098816000801603c82c62848576430a06602b832a18580e616f865a0c3891243290ba431a02a3de89660e681e23208382046835a8f384660f080362da9ff237c84b2352815a00884f1098c00200580f20b18a1215d90c2819809e02b832a185878e14382fe03985be196923e0608ab6431a02a3de896600c92fa4bc97f65d5811a09f839a0d6a3ce7d78816119857e49c80ce0f085322a68b0ea05a9ceaae40e702780160008576436903219680f28c082c6430a0660c3890e2ad90ca41490c680a82fe00c80ae5ab94761e396c2509884e20596aaa69885a5a9409f027800215d90c2819801619682c60c38ab649580e6064c8665d040e70bf811a16f9096244800215d90ca42e80f2259839a0d6a3ce48984660f08b6a37c8d4a0e6863a69e853296281922b7409f0008576436903200580f28c090c281982c62ad88665ab4017005809e19780f2027800215d90c287992ceaaf409f098809e312960a039865602b850e0b9863e0bf85be000857643391360e682f21a0811a119a0e22da941a74f42f3039839a02b850e0bf85be0008576433913604684668388b6a5069d390b9c0ae0bf85be0008576433913603c809e00c9646802a54e3258946a5a962a049a03643582061624263000857603c82fe03985be431a02a28489660278032098942618f881648d922e59280ae58285ae143839a320811a0d684662d59ff212c84a217a81d678042630008576436903202780ae591850e186869d039c00215d90da40c90c287980f202780e6197aabe3299c8e57f40e7027964a02b8e66000809e03c8d7657b4017098809e19780160398eba582867e19e863e0e69e563198229098c26200542d3a258bb20828ee5098c0e6027964a0f99609039c2fe16f800215d90c680a80f20278032591960a18e839a09f9226350aa1e58d4017005800215d90da40c80f2027865e72395ed005c09e5928016027867e18696460f983d1008c206a104017027800212095ed000c2fe00582d200880e603c814e000814e5d2400318f867e000811a16f839a11590961198b5607892ca7fc822b07584b1078cd8222e402300582d20bf81e250982c603c8dba05380223e79e41078c0160b480e70788261005c0e60bf80160b4843a053865a09985be509861600c85ae08a881604682e61a392ca4b0974a26c839a0d697d21198b567fc84a211d8ade2e9889a2c597ba17aa3b10b9c14e0b4801610e80e60bf865a09985ae185974a04685be0e6835a42584668f38b5600d9ff212884b211d8ade22685ea0759e2908ac01610e814e08a826718682630539819039c43a0b4801618682fe053867e60683d250983e6008c14e03c865a0b180325c6881625696b623e80ad005c0160b4843a0bf942600885be0f6814e19682c603c92be4b197fe28782e602b850e35c8f9a1a7a8660be8252243891209882664098186081822242e905248e8eea5ee8f1603942e7053822b0f99749008c14e0b180f2a6d865a5ad97fe141895a1a488fa0659e4202b40170bf814e00582d260682c605380f200c85065d296b60e685be046827e11997fe2568d5e861820618ea051005c14e03c82d2) (packedGroup 3 0x430a1e600580f200085a28e887aa143975a02b8dba4d78191053c14e5d2801700581ee0b481fa02b850e03c8002168857643690321a886560a690c680a90ca2848282053803219f82621f1a6ca086a3a61ca825209788e694e8b760b9836257b839a69b9da9098c6529e180ae393957e3078c72313826248da2e63c08ee1098d24609842d300581ee07e865200080f2168828205380324b292c202b829a58e86762f288a611c852e09887c6086884a352aa9a5f4904e5ee885a5fa82d20bcc2520b9eae28af42d332a814e03c800208685a241397ba0a6963a14392c24b2a2ce)) (packedGroup 2 0xcc14e0648e6619d82daa4982a6005800203c85a20a0803207b863eab0a67638187c60bca6c907bc2da19d8e66aaa85764369032432a28642e801600080f225d85a20a0803284197561a984821cb927a143969a1f180ae09f88220998dda14c820d064c576))))
set_option maxRecDepth 524288 in
private def branch1tab1 : List (Nat × Nat) := [(0,17054232),(5,45384221),(8,12934041324558),(9,105667),(12,41714205),(16,28398206607903),(17,55673428),(27,4230180149168661),(28,5232362016805),(29,14521590422153),(36,66446017),(39,16592178076329),(44,28358763021),(57,2337916110315102482564),(59,17144227410089),(64,8812686153195181),(66,11011925246495),(69,66684575),(79,15418972500511),(80,2338025255403793242786),(82,8386822673037361),(83,25199133),(84,34022468255),(98,603213589625130023880574106),(103,27560066699),(105,8988599540599967),(108,16524812834447),(120,17418690845353),(125,31181586473),(130,8988677405264034),(138,16243074877601),(149,141381939357200257404180630532),(154,12956454058760752),(167,34290918041),(170,4476029663903496725),(174,14868145058439),(189,586208347920316431466054810),(200,19737677173279),(203,8744176205341),(214,11911195865736),(218,66437804),(225,6891571705206554138),(233,25948393605),(234,12942094393871),(243,29046971013),(248,15967658264617),(249,34291966637),(254,15967658250281),(257,15967657725993),(260,4511425704497866411),(261,34288523935),(278,34021144731),(283,30913940105),(286,7894518761861180),(287,22592438412),(291,16042431721685),(293,1034912703361620644356),(297,22309786150),(311,65383065),(317,1178105461404713112650906),(319,25270188071),(326,3418733308818457),(329,2217651278115300743744),(337,34132755007),(340,32677945038),(341,12941557522959),(342,8986198528588988),(343,25276521532),(347,22859013681),(348,17557486927010),(351,3139339685628973461589),(353,25948402324),(363,66976499),(370,8918439644193962),(371,33470904473),(374,15766344805012),(375,1182864974000693092908715),(376,1205996216317354640477316),(377,1135521170724745883233412),(379,7826077127376555),(381,4602483681812634281),(385,27296102578),(388,34272269471),(391,8918789554012825),(401,25953923245),(402,2338006324491072139426),(418,22007295267353),(426,15696548432519),(432,66945689),(438,17133872688276),(442,33886107726),(443,8600752596816532),(446,5782654701605),(448,28476211228),(449,20080192932365),(450,33480354509),(451,24874142351),(458,23376048437785),(460,64612595),(464,17411307295898),(471,22279759104525),(474,4476537196813897),(487,8317625795959460),(488,34290918095),(489,39219120649),(491,1196791652228780146369668),(497,17070924277789),(498,8599511865023024),(512,13973148893712902),(513,17065018688057),(515,7516304312079519258),(517,17074698102813),(519,8738941006017064),(520,4511775481122075784),(521,26267918590529),(526,8174203268259881),(529,4476745499316784),(541,25028816327244),(553,34274895007),(559,2651710222579187069462),(571,16376722904615),(576,25550733377),(577,17555732911775),(581,4477021452532792),(616,12955629012672553),(618,6977934486737031),(621,28507683357),(626,54345369),(640,7984500718105),(645,23380213668425),(646,14521326185614),(656,12941557519887),(662,130719),(672,8743768833558),(675,25952338079),(676,34287992462),(677,43848233),(679,32126619301),(681,22323216425),(683,66928270),(691,66968735),(692,34287992991),(694,12964166747085872),(717,17064995877404),(721,2356472132156796452378),(727,8386822673037360),(732,3417909354852400),(755,8988538889667240),(773,27702433451),(774,11581713253936136),(778,155018674632144579256709024772),(779,8740413413953),(784,8248834239844517),(790,793925731600038707793793557),(803,1953844494370181787187226),(813,4476193597595150),(816,13285581985807),(824,16386971746417),(828,20080727443972),(847,34022474399),(849,17143951624361),(874,8988606929140898),(882,595841864647958121852769412),(895,20080727443977),(897,8918855859934362),(911,17143954774724),(914,13079693835915),(920,479652362304532588638313096),(926,10000968147286548),(935,4583550086860013096),(936,17557489042120),(939,8918858810620077),(943,19536366827549),(959,4403690527253647421),(963,4265084947042881),(973,17557486158496),(979,2996171402994012680),(988,3981273227606553),(1007,34276210848),(1008,62738057),(1009,16793897839152),(1010,12814822679302732),(1015,17350658477780),(1018,34154076905),(1019,5992772729069604),(1021,6561154026616152589),(1022,44646542),(1024,4476744296070200),(1025,4087236647467545),(1028,14593810319000),(1037,9856648233628182),(1041,11548249968366105),(1049,2255783218302982729),(1051,14252486201368),(1052,17209580676266),(1055,14786179920862793),(1060,2292234987460901401),(1067,33604335763),(1069,4476193597587999),(1071,3483401557158672921),(1079,34022478017),(1106,4006951489757085355),(1107,7895476791687183),(1108,26267918594639),(1114,22967492579871),(1122,3418939736209942),(1123,2356525902418592488098),(1138,98975),(1139,24739659817),(1140,3983407172594224),(1142,8742249091669160),(1143,34276203177),(1144,55465254414),(1145,34283296927),(1149,66928799),(1150,43116184152),(1154,4602448914733434018),(1155,55465271839),(1167,19662099986958),(1173,123587),(1174,66446049),(1179,26273153612406),(1183,31853726349),(1190,34154317454),(1194,17347426433565),(1204,16313948932745),(1205,13286123049065),(1206,61174439),(1220,22280832846357),(1226,13491065852421),(1227,17556950864097),(1229,17349582608037),(1234,30254926009),(1237,13215788483103),(1240,9291426235685385),(1241,8744182537313),(1242,4494255456309579973),(1247,17144351915678),(1248,2292093698071089689),(1249,2292128671981924400),(1251,4404721040781360),(1256,3807662110110177800),(1271,28369314859),(1296,55355420),(1300,6777820217000372809),(1304,9293627406422532),(1305,16524814699726),(1313,8777845780099256),(1319,4476539328281113),(1322,8918438432289413),(1342,25303962385935),(1345,31168188457),(1350,13449174320464433),(1353,50682527),(1360,2994940296313369),(1364,19670836723226),(1376,16455825729186),(1391,4602555225108492492),(1405,30249676973),(1412,55617600),(1416,59070588),(1423,16317849112744),(1454,1876493417822042649),(1462,16315023723145),(1466,12667109575813),(1470,28364561969),(1500,100450901),(1511,2994939759442457),(1515,6766952918049319),(1519,8882775706114673),(1525,2999617366936408592424),(1531,22279223282185),(1545,8601029356923560),(1573,30252827289),(1576,14511099881997),(1606,28369314986),(1723,4477020381945421),(2071,33476156099),(2125,59070536),(2157,32805062809),(2165,8743643550273),(2214,65372862),(2235,66421407),(2263,5119507910001701913),(2302,12667109585542),(2316,115312),(2380,13288140250761),(2382,2183724724993143316),(2402,4367980190405057186),(2406,4582918413139369536),(2425,17417752901810),(2450,16243745968780),(2466,19664381688345),(2488,15969267257865),(2497,34014856863),(2514,99868),(2605,8601358834130005),(2618,25953915552),(2705,290681581417453888958124066)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem branch1check1 : fits4 (runProg 6 (evenMask 217) (branch1after0,get4 branch1after0 0) branch1part1).1 branch1tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def branch1after1 : Store4 := carry4 6 branch1after0 branch1tab1
set_option maxRecDepth 524288 in
private def branch1part2 : Prog := (q (q (q (q (packedGroup 6 0xfc836518fc0aaa57461b275a565185d6de0009509182cb1a82a458b35e8209155cc129614537a8b9565141cb1a82944f32998dc905be4a20cd41672d28b1a2f54007059800605b445702c997510edb866dd88b268143971d18719066c1ba1b1415f1d1880104bda827534023008819a7d4845604b80222c9819a01f9f521309f261228395008c12e00887fa73e87ee7eb8066057819904bdf5204b819a10e84577ee8506115443b7ed8022066843a0749cfa7ec87b221d911e3ce80221ec81c6753813205944eb121a13110edf52066812e1138b1a008843a115c38a7c2443b1e08b5621f8bd107ac78207a412f7ed9f527b080221ec843a73e84b201884ea7c284567ec8d0a103870681c8fb22f98bee3ce9fba7c9816a04b8c9113ac0627d4819a0f7853633c4457110819910ec1d2066438b0718525066c19a0e29c9a7d480221ec87ee1fe9fae73e805a05b8f3240f97ee7ec843a7c284ce7ee845618f443b34b87ee7eb83761ec8b5610d963e849874621086f20098b021829fbe7c98c06889419b0e29c9a7d480221ec9fb60669cfa014816e3cc8f3e3ce90fa40f8f1e3c28fe213a843a7c944eb2fb860a7ec8d0a3f2443b1ec843a7ee9b8a6e384567ec8d0a2b984265fba8221459fae2e187de1fa84ea7c283b713183b513ac30275393621688a9e7e4445734a8b4a06c9d4e1558b4a2c6a41210d88422f4443b76584ce21d8afa2bd9f0a7ec9fae7ef8b5610d809a1dcaa06366a5e90efd112753419b7ed838a7269f5200887b21fc9fae2be819a0ef9fb23428426a7697d65fb43bf7d49fb60ef9fba63d84367c2a1320f4c4b67c943bf1fc9fae2be87b2765911640f84ce5fb9f0a7ec8b5610d98f61219f2612f85890e2dc9a7d480221ec9ec2015840a0e287fa73e816e57c8f310edc5ee7ea438b7269f527b0840a01580221ec9fb633c8fb23ce838a05b9cf90e2c0221ec9f527ed9ec22bf9c9a015840a33c8fb63c29d967ee819a06f9d4e12fa1327c9436f1a69f25066c17a008c0220db807e0668b267d483be1a583b60e29fb90efc0220db819a7d4848a11543970ed838b10c83bd0dbdec27d480220749cfa018836e1e0861a7ec436f7b0802206681d273e80624b49fae057c5360e5408b01599ae1e940237269f520229cfa0db80221d1815e10e41fba1ea5b1057c19a7d48d2e79c863d008dc9a7d4808a73e8052066836e2c9a08a7eb80227eca9da2bb86163cc815e1a584f27ee415f122815e04d9f25008df52066802229a8d2e79c88927c984c27eea0ea20d84360f4408b7d4836e05f9f26066849a022a4de07e436f7d49c9a7b0840a0db87460e29cfa1948fb2a0f438b726836e7d487467b0840a015838a3ec8f221a7436f066836e73e9c9a7d49ec210280561b983890dbc4ea06f9d4e0db86927ec436f7d4836e12483a9149c4ca753419b06683671499c9907acd2a07a419b0d99cfa7ed9f521cb819a1d185767eb877210edfb210986a61a09d4d066c36673e9fb606684391cbdcfa0149fb67d49ec2102a82a1b9cfb23cea0fa75386a70729e4d1a7d462135469b12d9f091a5cd2696546937b09c9a0299f521029faea769a6d0dbcb0e34b8c869658c060db9fb9194c0521944683014a0faa639461194cf3a3c8815e190c00a03a44577c9845613284c27c285067ee463f1829f25186c5361c1461710990fa3c7a86a03a94627ee80aa753a2667c2460b12d9f0a12f8b5610d858b8289d4d15dc0661f0875e81e816d0e5dec22c280660e545373ec8f3a83e8455149c1da793450710c991507acb4a113a1d1066c6ca014802229a8afa1f0816e3cc8f2a3cf903e3c78f423c297ee4428ff67ec9cde7ee90c234aa066224880a20d9d4e029813212f819a7c984ca1349f0a7ea92da17a9f927e1841e0dc93623ba81ea8f744f310984c27c98c061d48aeea1a90f64408fa63c88706a659ec2753848a84344eb2c8a57d135dd4e06e9e4d0bcc4da7ee402354f888e0089f5221881c675382f20ea4023221802273e83670759e4d0bcc4ca1369f0a9049fb9008c2f27d4802272680520569f5213581ca82084ea0da848aa6c9ec27eb840a0d98fb23ce815e0029a6e1b895ba143870113ad596143850a555a95253f44d72189f526e29b8e75381de29f914a1349fa9120d58a06594d5008c0227c9436b0569fb612c87c210e42f30da82f1115c1c6753443b8229fad0f4ca4275343bf1339f090e8ca36a3c432732983250e7cca632a98b90dbc4ea7c9432b53594d21b894dd0c9d5de32a95b1008c4b612f84c200842d30b498890bfd56a35787010bccc8a0bc9fb50beca2296a42f3548a65a58842a70a997550b9d5cea7495910b4c52661442a75e08c325da429b68b897a28b89a509fc3f27a4426700096a1098c6663029551097cc5a8e0421f0568cc1083c35e70041fb12f9d4d07bcca63319869064c01a0e796e9053c0025e540f3000978d00cc0025ea401750a80030008016087814d005c0320059609) (packedGroup 6 0x62c93206245df30485dd15fc4d615f461f024861d172c63617247f31359f511e1c0022cd472f3528da61e142878a790ca8a1905242e90c680a90c225a8a4a2dda2b60a1872d1f4c7324608e25021c4d60eb8592021849d1efcca6437a87e2da8c1e34347ab086a53a5b1427b6a083c609ea4c91e3cd4a366878728080451d2c34616e8a8d1cbc896086872a429874a0a4471b5e686ef000953d13dc98222782da2998a3a1c2818a1cc8e262e484f51b9d4f20009665176c67e17643a704383a51a9d65e00094e11a7e692737469b000954d1a5d6a25ea93825e846931708d969a0468322c9e05184c3820df8611194c0e22dfa2a918fcd9a2608e1918eccaa474462f0b1a35d176d356042455f558810a538452710883ee776451725f86ed10dc0024f99662111965668c8435141e61e8478e1d13fc59a038897230696c913ad5ae000986d135c62e91d863a04b44c70009545125e49e5e8447b000951d115c95e0868291111d65a00094dd10dd64e00094d110cc96e8cd429b2648a2e09185da0a643d30a090ea5e843ab264a5a507bc1ee966436f70c9e0a1069da90d9c00254b42fb065a14d0bccc320be419b00093b104bc002545406f43a881d008c6a601b9f5200d9c9a0088002157812e7ec84265b78d06066412f01b9aaa157406f1a99f5275382f2157812e7ec9f527269d4e0f69b8a01b83aa98ea412647910620b9cfa1229ec213487067ea8fb20db8f2291a87f6a65801a216a63ea76412f7539f520bc9d4e13f9f0a10d843e01b8b0e7d49b8a0eaa63a904882e1349faa17a836e1fda8163a6858100dc366111812e00d83d27d443671159fba10c83da00d8cfa7d49c9a008800201b847a0d99fb1115c4320c0844510cc0367d49d4e0f4c4560bc438b096896a9304037111838a72680367ec9f5201b83027ee8d06109802200083671309f260f483667b0438b7d49d4e0bc9f52753844601b8bfa2d684d210c8ce500dc4462d580360e2a0a211ec44610d843e838438b7ee838a753403701b803610f86b619b8fe9111df0a7d486521118457349806d111df0a7d486527c284fe7d484c6ab1843319b9fa90f4c48a9e040375c080362d5a1262c38bd2265837a2fe9582a18a282a8943bf301848a2c98c410dbca6217b43672bc83650dac83230542ab1159b0506dcc72463406f01b80227ed800206d82aa7d4836e0f6843610c9fb27268d0a0ef84ea73e85163f68fd63c78f2e0c09d4e4418052a659e9a1d183690efc2aa01b836e7d4842e7ee83be1b184da0729d4d0efc2aa0db839a00883b700097350e2c4da7d442ab06d806e0db838a0ed8b5a0aaa12e47791050aac2aa7b043b70e2836e7d49fba0ed84b21369d4e06ea9510edc06e06d9f527ee84da0ef438b0db83da7b09fb606d806e0e28b5a0aaa12e91a83022ab80a202f9c9a057828211e42ab0f69fb67d48afe008800233e8fc20aa438b00880027d4973612c9fba13684d50dbdf5201b9ad27ee84da04b42ab0d99c9906ddf2601b9f521309fba0ea8302753419b6b49fb9052c14a2d7406f01b83da7ed9f0a0f49f520db819a73e838a7ec8ae634284ca75381b60aa83b50e2df521329d4e06d844a1ad84ce7ee8b4a19b8d2a84b41b77d484b2111419b7d49f0a06684ca75385067d49f0a06d845d066df527ed819a33e8d027ee8b4a06c84fd066df520f684ca753819a7b0838a726845294c419b11281990dbc36e7d443b76e39b8a72680521258746a76a0868228a3a1f783b50dac7b20da43ab0ea9f51141c486111e50a19443d300880020f4806ea4a97350f4df527c284ca135438b2bf802200083650aac44694c41eb2589189059ce4e9d1415f0159af237f406f7c2815e01b9fb205981e906dc4ca06d9d4d07adf520fd9fb6342926a00880025b792662b99c9a07a969a1339fba0aa9cfa12a805230484ca1259d4ea768b32ab1a2e686442ab0fd83d107adc9a7ed8ae67d48d0a0e2406f7c2815e7d49fb6008800201b82aa1419c9a18f81ea5b785ba94c852507acd0207a9fb918fc5067269f52008815e01b969a07484b1141c15e0089f5201b9fb614184ce7ee860a1d187727eb868273e863e412875d1a0c06e0f4c3d25a645077d4802201b969a12884ce7ee8b4a06c85250aac2aaa4f9c990aacbda1d19f52008806e0aa8506194c4ce7ee42ab02a9fb67b080566a78dfd01bc3de0fc83ee7b09c9a7e48566158853a7ef9d8e7e18d3a0aa8de619487461df806e7eb42ab7639fbe2f6877e1e19fae23882a9057df527ed8cfa0578de61a09fb22cf8ae60fd84ca2e19d4e43c8fba0719f520fd8b3e64f9c991a0df521338d2a7ee46536e39b8a0f783f20fb9ec27269f92171807e3858e0a04a80c302e80c1057c16633e815e7ec9f520fd9c9a02a802200085163f68ef6906438b00880027b083670159121057df527ed802200083660579c9a059c38a7d4415f5a68cfa02a84ce7ee85163f6a06e37f9ec2059815e73e83d312183d10d9df52)) (q (packedGroup 6 0x592801659189522848a72432a28616e80164f8a2c208688761e38db2244829257ba406038962900cc03216ea19601189522849cde43090c680a808601680da05b81a348380ad05bc99e16e98364c2816d036c0ae73790ce44d90c2819a1961a7944e60da38a93390dea1f84fa1348ad9016c03201680ae16e835226782ba284804673784d6430a0660b1a19648380da73086b20f186560c383125b18252060850a8bf9d1606297c9036c04673790c2483a1965d6405b00c80ae011a1961a79cde43391364318f7a430a066513a38a280862e9338e7e53e4033011801600c805a26785ba591922e48d816d016c5ba8658059021c3820dd857d016c352135895200580ae5928e36329805a9af8ec9016c01628491b288fa7aa29b962e21c962900cc03200593e28a790ce44da19602b96461ef964900cc0462548a1229c90c680a801686593e21ca86ca3de821a2808e7a3558d661e390ca8a190c287985ba0ea8de6135800202b964a48a9236329960a3b2a53e1958912371a6ca0a4805a00c89be0b382ca9f196320a18e7e0368bf611a84e612e85fe021852e09381a274340db42aa4563ff80da16a42872808d5635989522848a72431a02a1ca90ca8a1905286f8f7a005a5aa21282f230899ba1949e3500cc9522848a72430a1e64318f7a0868a0239e8ca63b2a02a1ca90ce44d8896292851a789906239f87ba00c94fa32d41eb07a947d08fc14204542332de9505070c0460868016590960a94e95ee067c3a6039416f192861d053c352700411773790ca8a190c680a8f7a430a0660b189520868a02096a4ce789872a94e8115050cb76280828637aa3a5045cd520a490a204ca9960198f163f98eea1488ef901ec4d679340332808d6673790c680a872a0868e364339136432a2863de90c287989522258a122929062789806604e81623cc8f2a40f879a1bc8c9a94f8d0e24487520a4401700caa9e00540330508032045816e005819e08c886e01e411705b8016067814205381161ec807b28f807a227833a047823618d41170008eba045823e4c581c1053c19e3ae81420058002053933e4cc89ca4c788726bb931505bc19e0b68eba005826e050800205b83822b2837e2b593260ce89ca8efa2fe4c78cf615a8cc613585c61d0933aa2d933d08fe5d60ed423305080023ae928a053419f00589ca00581422848002067931e4c38a6e9ec90c206091e1067ceba05bc0162728016067802605b800228481425e88dba5e2876a5e4414f045801605381c30b6826e0ce82d68aca9fe0b78049053c14206780025ea8142000814e5e9814200580025dc81c1053c14205341c38de8656125419f00585c626781167ad416f047a3be266826e0ce82d680c823e08c816e06741a70e08376160419f01286d626a418b29b8b7e68a416f2999a82286a931050c33e00540f32dda1c9005c16e22680160b684d6396995203c867615caa7e22eaa9aab0847611c88a614ba92616b91ca29980024a480ae5e3818a1f18e06050855a3778cde897418b0009292135995208688b692ca7725e28ba620840f3226816e062aa7a472a87a1f180160868a02352aa9a03ca4b2000888a5e2418b226816e005a29e433913643091ca1358002062a87a1a588ba1f189b23a9821a02b80f2307a4b287997a25ea978a36e885a911979253e91e1062c89a05b80164728d8eaa68d8e054a29e4339136431a02a3de90c200097aa02b97965e38ca6086872a92c86de5e28d465a8850a34587c278989c2216a89e5e4416f06291ca067aa5222684d6ab0847611c88a614c8e660b68676a498002184801628481a649585d647d97a25a88f6a5e28bae0f883fa0eb81c205b419f2268416062d1ca062801600097aa00097a68a790c2879800212597a2946951a45484fa1cc9791062c18a005a29e432a28643091ca000819e5e997aa0a38e36a27a7a1067e29e43080025e997aa5e58e36086887e5e3a89e92c97922159789062c01622691ca000819e4a281168a790ce44d90c2879800206297a65ea80ae5e38e36329a4363b08b6a36c863d067c01647284d629aa29e4339136432a286430a1e625a80025e997aa02b979638d8ca6280821a3b08d4a244a6ca0a485960358e1e0088b6a39f8d0d062c982366889e0b68a66067a4261c28a3a0f382f68ce818a1cf84f11ccc1ae75244f717085910bdcd9a2278a3a1c2818a1cc82f50a3cd9a4a4928a5e384f684486fe16585c2081978a0a380e25a848bb3528da6280881522dc0025a8a53a5e8469728480021a580ad005d1ca00548a3393a875226c0024729735224c5a65b0488319a827aa8890c28798dba49b467319c83461af48771e3a571212c39a284a0f696a8d4a30785923afa649210cd4a081859107bccfa07b4833255a38d20bc4d67ec480b135a45d0f4c59a0f44803014a0f9040ce6e04043ab13590110d0c3420ea444701184451ffc4d655f458f135858d164c4d6164458313585811ebc4d688b46379c187ad) (packedGroup 6 0xe82ce60d964693482110b3c22a28485b600e811259293e28a790c287996424e0915208c80ad08ac5ba00e85b608a816d0aed63a6078212096981a097c2c638d98169bca3e508fc25e57b4233219963108ad4ca553aa8a551416f57895ea53baa864f5403f675996d00ed52619ba54e2498e6608c863286585b2a5c803a1af835205b822a00f81da439971e580973254394120ae823d00fc562159853a8c788d500ec23286582ce605402b00f802a007803a0a142cf00c95450b2cb620a4c36e103840a70f428f2de829108cc28e8658e6619b85b205b82ca3b780ae08c8bda21691d90b2d6b600c94f50a4c50a7db428f0a3863219c428f16d85b219b859605ba54e36c828e532963a02ba7d257b428f16c822a02b8232097d6b653d80265b0422b865866e0b28bd9087c6321af421350f93b20099449082c6329d541cf0cb9831044c0261b0822203fe9ae009c02603f811216e81ce084a8ee3359446a8890c2819825d073c11216c80fe009821205bc4d619b8e66495a972953a8ee9e1816e1af894624f8dde376820a96283b212c81ba0738e61044c0fe135a8da08440ff0098a1203fa416430a0660978222335a8ed03fc0260b1a29619584d69e1925603f8daa1af8c5e0ec822903fca1290590c2819832e219a68a5fe40d370e9c4639f9c41009c2c6087828e1658a1203480d60a4941616c85ba28485960358292084802608fa54e36c82f65114027399816e13580fe044828621680250a1e7869b740d30a385b2034941616582c600c8a128a5a4160e2a3e20a490ce08191365a68286038a13a5ce40d30a3859616c85ba135a78600c8a120b58212399816e0b3a9722f6823e4398562159853a0eb85fe8c784864cd949a235a5ae248892a25385e20348182930944624482f797680ad0b3c4d60b386bd0b2c97e16e85b21358bce2aa848e0b2853e8c742d70a3859616c85ba1358a1229aa3e20a482ba2f6823e1af80360bb81d690b842674142bb003803222785b225fa93213586be0ae82cf953a8ee377885a33aa0460758bfa12a42cb2f3a12214542bb0e282c68a5801666e80ae13b84a50a4c96a096a402905428f0b1a68e087c65619b821d097c25e505428713484fa02b826a5cf425f9a2974108fc2c6284940225a825a8a5a41693090ce44d84d213e80ae5afa96a5a942230cb9759087e296084c32e51341c30729299063e436a018d91061e69229d4143258896a4fa411768a8a71036cd4a39f946e38940870689831016cca60624033016803202484d6011808673790ca42e80daa36a19216585b636ca75a511a4c651240db011808673790ca42e90c281982c602484d625480da04585b60d4818e1ac865698d8252244a2fe05096c660d97ca3578b8237c4143819a1e60e1a61633186e9045c0da02180920119cde431a02a045944e8c59835045dcde430a1e6a5ba4d251240db011808673790c2879a0660b1809213580da16d83521ac8656061838660b40db02198329349445021c4d601180da3aea8da16d8085036c092135801604580da16d83521ac8656592801693d9645036c11601180160368d5e28093e1045c016590405b016803201189520879cde430a066045818e05080ad063c3520b181c1050c5b61358352050804673790c680a90ca414a8e25b18b7a142863a5fe885a5f2884e09797e1050c4d6050418719b9831050e8e260c411702b80320168186087818e0119cde431a02a43282120b882228c581424bb92f6045422319b8e66a3a82e251280463579cde433913643290ba430a0662548002088891237c8b6a17da651088e4c298d84d206584fa09aa96a50d906e50c421373790ca51392fe4c1823d063c03201681860f680460879cde431a02a3de90c281982c62258a12292800260c94460b8821a0968a02789a4ce1caa6ca60b8e7a01985aa4188ffe1ee8f2e7a6418702b8286011821e0a382e20119cde431a02a061825a8c588929b2418719b804673790ce44d90ca42e895246e91c2500944a2de8d5e6788df2088821236c891236f8db63b8a4c2325850a063818630a8d110a3c7aa5134287087804673790ce44d90ca8a190524318f7a430a0660b189522258a12292983251196be0b8821a0968a0218ba4ce60b961e39e82921948e7e418841e10a97c2344881221697f1087c21e16d84d60058352a389649087c046021c01659296424f882e208699e2591405b0218059070c586a3a8206195983a0878311021c086011416f13590ad016c0320118016284805a0d4895202b964236e8ca605b95eea3a86569c3416f2de850a18e818a58c885a58a405b00c8046016859616c816e0058a129b2a6ea02b938257b416f00593e1016c03201680da00593e21cb81c202b40db0059645016c032011805a021c69e02b405b135801601685b60d486ba195a4f6590405b00580ae59090924f8403300c84d6865804602485ce8a686562548a1229c90c2819a1e601682c68e2944e0e19449016c016))) (q (q (packedGroup 6 0x3638086067402700d800e0839c020d1814e07381a200a8212070a7b6975804626da87e43783aa31c8c4e97d82f66078a5250f80265a095fa59c80da59a4027073821a225800e193803608386b61958de639c867e0b1a72e55090be03f8f8e188802680a900e40580521ca91463ce8b0235a8d360168f4a04e8161084c2e2003420f00381a200a981600a800e068864e9da963a084802a00382e2068a6f207380ae607949e50f41cf00a800e54f81a300d820d021c03636981a628f864ea1fa8122608c721b48e5100ac00e193a76a09780329ed821200a82e202194468a790c20689641021ca125a594c29058086430402b09780320038da6aa68a3e00d880a08e8e5a1ff8c1e06982ba36e8a12193a76a08481ce4f8a29e43090ce48da1e644d80ae9119382329865657b8d0e00aa7724b542bb003864e9da82e2084825e00c8e5a1ff8c1e592913a4339136430a0660ae944e93394fa02b425f097800e0b3a7b6551425f00382ce0b2864e9da8212369aa9a02b8dba09789ae28293be9ae94d50b3c00e0118a060b2864e9da8212097c25e53242cb00382e255341cf07391390aee38a51342130038036053400f18c80369b3800d061c50a268405b80a8f7a789957a1ca40270b1a5929cb400f00382ba0d7981a0ae802686582120038059036cb7e5ae400f03696460b2821200982ba0d4835e00392aa036a4d206142cb00980da8659835061e19653194b606193f9036c026084803200382ba0d792aa04482ca0b3962e02b8e368a790ce44d90c686f90c2879898200d8c320bc8e82329a53e36c80d90b3c212009a1960db42cb08482ba0d481124f8421308482ba0d7953d003c00e0ae835e606802686582ba00382ca016c3520d7963a50f825a6078e368ab80ad003c2ca05e82ba0d4802600ca1962278982366a05e28e870a1bf8e3e003805a0a4c3fa512400f00387da00d839a9929a7a974849e1f98411016c3520448a120a4964a66e80ae01696290b2c2ba0d78352009821253893ca09695ce86595d238d8a8221395a5084c2ba0b2835208494ee0c493d5084ca0e0ae82ca0d482ce553821253243fb60da4d259143e348396f10c4d5ea66295d90b3d3a64f693ce4f5920e283a4da43093c229b885a4ee42cb86580250a4c1125928e360a493e1016c50a01642938a790c294980ad097d3b2084e416073e69202b40ff0b3a72d009e9ae00982120c4825e01188c607380fd097e9ae00982120c488ae00c83ce03fc0fe6369686637a6ea09740270f380360c486b61958212a6b80269c7944a59182c68e298d69ae98e1009e9ae0b28292009825a097981d0f7d63a096825d0b2c2ca93d943d084d54600d95f654f831200da9ae1ad8656084816d03fd4a652f80fe4fd43cf00d95f50edcdd652143a739687fd0e7c762a9187590e1ca16210a4b10e0dbfe6f088b2689436f04496490d3d54693d8666532431319b8036191430f366a1423878dd660942f7375899697741cf59081ce60b42cf0968f928a184550b2d4ae04493fd0aec0361b1429358ea4f6592421f00da43d084e4f6553403b0ff9dc900dc5b600e82e216c859600d82129eda2ee08782b9084c03616d821200e809239682e239c85b218c859619f800e3698542159a7660ae8a360d7887a22188621afa37e2f68cee246914a12781d206f814a188900e81b9e6e77087a6712403716e8035087c35e8624037084803a02485b218c800e159a5d600d8a360d7888621886be8df8bda246914a12781d209d403700e85b20848542369856615a8d4a16582ce8bba5d601180920b886321af860617fa5e612481da00d821e00c80ae08f9ad26a08e2e0a4883e0e7429374282ee76842770db8292709842676d421f54f958e73790c20bda5769be421316d803a18c821289d8a3e28d8ea61ab866a0b885b216582ba087853a12285c9087c0462a999d66aa83c611fa7ee1c882c9084c63200e821e3a9a2769de848a8c78a3e0b8835e0d483463968eae16c859614f82ba01181da08f9aaa0f1801a3e28fc608482750bdd4ea575920e57942bb0ae94f50b5c56252642cf1ab8aa609fd9d6a7a424b75b83f675e423f092823ea79827d0aec04600c95fa5038e9e5e7420b32995c900ec2ba00e834e08242bb16e803a23180460b386320d78fbe16582ba0b598360bd96450b5c2d60bda72a59042f7199979d0b5d64a096a2da60c42bb552954e53288c601182ba55142cf16e82ce16d93e10b3c2ce16d94490b3c03a18c835e3ef88c6011859616d944e51182bb199891509ddcae72888b2708424b08f9c6a0f79c7908fdc8aa799ead08ac7ee1e7421310284267b5403b16e822a60685b2084822a00e82ba19a827a08f86329e185965ad98164b28dba8d180460d182760eb81760929d690aec33e50f403b08a803a607423f54f822b16e8212005954a0848016551822a16c8882084422b084801600e954d084c03a16d821208a85ba0ae422b54f821316e85b616c823e08a85b6) (packedGroup 6 0x1a3940501dc216011817e6bd9b220dd807615b4217011838208580921359b0627a889e27384123ac9b1a39f85890e0c04613583820759a490e0c0460e081d6148417f21c817d0e0c046135837627a89ce104840a0e683aa3ac838201d9af612f99dd0e0c092227892e246878a15f81d616080026978e7e61f404713588720dd892e24683821e2858610e85b265a80465608d2e79c96fa66145b30aa80b262899f510ed98e02c9b21011c89e273804627a8eb2660843a162d5c2000987d0e0c3825108587085858a02c998d110c3fe18343830e082aa02484d627b89ea2278002161858a0e683fe5b5860e14e844265a82ee67d444302c997210883ee65f844265842ab13582a9162c21602c85890e0c4d621c89ea22789ce3ac80920e0800216185b210e987e16289ea27384d63ac889e000987e02c821510ec89e16b8e7e10e97cd16cd9826df82ee685438321c84d627a89ce3ac889e0e097ce5709bea16bc5aa1f09bbe39f9b7516ad97639f998d162d95a22c9979161da2266382ee6e145371428535160d6fe1c0457f34a8b962ee457312f99c115bc4be676455b011945e00093c50a9c54e0a941a72af8aaa26081a514cdfee39282f1148da5667988b269a451b34b83cd141cc168fb81c1126c59a40d43171e4865a065849a0c5a702243a4850f4ca0a29d4333000867e14183d1069c1a60cc402b1518029044c37e04441030f7810105bc0f605b43270c980ad145c00254d40870658cc602145071b895a113ec9d641c44f300095310f4d83e000957501bc06e201881e0f4946913ac09213a44ef6b79ae639f9ac9128c9ea27984a23bf9b79139c0925ea44e3167859a4f444bb19e9f5d12cc00252844af0b9860d12acd3202b44a763a98ee27f44a36f29bc627f41132d28111127d79a0059529126e0664308f96420a7aa23aa47d086c5d208644977b884ce7cb412b1d18129124c2bea13448f7c69f7a1389ef5122d9ae71644871fd87e111fc91e24e82ad11ec56e79e447718980021884473556850e56a446b347a80629e4193158853a91b4033064803100dc03600c409f027803108ac22a00c435b0d680310a1c28600c41670598031040c10200c40e70398031078c1e200c43e70f98031115d4aa00c41b706d8031105cc4e00c441312680310ebc3ae00c440b12180310ffc48a00c43fb11d80310e6c39a00c43df31180310f3c4b200c43b331780310eac3b200c436f127803105cc17200c417705d80310d7c47200c435331e803105ec17a00c43330cc8e250d3c0566a79c59044cc120a4403704480350a1c1120a140db04480d90d1c11248241b704481b50cfc1125224333044a2810c4c11217742f7044a9a90bcc11292842e7044a0e50b8c1120cc42d30448e5d0b3c11288942cb044a3390afc1128b942bb044a03d0a9c11281042930448add012c112012425f18e979108cc0ae5e98c325e342235948002535400f0a982e600380020b4421f1d18bd1086c99e38942176c4a2fa67d42139c58031083c00248741eb00091ed073c7da00c41c3128803106aea9a00c41a32aaa799067c1120dfa6b505bc73a06a9fa1058c1123a9a66628d898e394414f1359fb5050cc6600c413ba9e8031044c092044412f13580fd044e74a000929103fc4aa00c40930038031016c4ae00c405395caa4e1a4858900cc0525d29516005960a54580025cd805a00ca7b65d5a196088405354580025cd88c65458002024973601685ba84d874696385060149e5e1b8973d016d752016974a5458112005913a430a1e6000973600c941658280fe228a8c25d640ff00080fe5cd4113016951600097365d2801600c960a50980ff0449755016c4d6545975203f80025cd85b601688ae02484d67e9833e5d6960a0b1962238d8a5201698961ae973e19587b503fc0025cd941603f8db236ea1925d640ff588805a00088ae02497368d185961b140db17087d1024e9225cd40878ee82be3b4405b014812e2319735014c04611e973500dc37e9b9402b55b8666533402777e842670d400f009800e02483ce606808601684d600da29a195874a173802a00983ce50f96b60368e3658e82c609686020148db25eea14203880fe01140db1358036a3680260f3981d021c02a00984d60f38036a36952602183de607408700983cea6b943d016c03600384d61b18bc20769b0d00ac3ce54f802754984d6003809200d80268a685ce195802a01680323668e1e2ef80868e29645021d3fa8f481e9016c00e024802a5524053222800d00ac03600384d6009a29a19585ce024802a00c8112a368d9a8508e1e36c8bbe59281428b0402b532800e009a29a1358036a3686565538e3600aa44e46ca81e085402b13585ce4ec40271358036003a8da00a809208783520a4802500ac4d600d800ea368a0e024802a01481120168dba222962a1da8231016c00e024811259040530d3802b00380920db954d009c6329da8036003a8da024816d003c00e00d820e0538026)) (q (packedGroup 6 0x24c09210d443b024843901bc09201b42230248221198c0921a94473024847108cc09208c402b0248029194c0921b9455f024855d04fc09204f41ef02481ed0bfc0920bf464f024937d192c0929fa464702489dd154c092154463f024932118ec0924c74363024836118dc0924a34633024928518bc0924a24627024985d188c0925e3461f0249559185c09261846130249871183c092516460b0249655181c0925e44603024986517fc09250a45f70249345178c09258945d702485d5177c09219e45cf43985cb117826505fe002106817d011c89e011a085131c5c60c2411f0478365049c1260d942630e68265021c0862708261060c1822a4444333e84410c2c4c617242ab0b18a121d9830a23c890e9b18a71098c196021955209889ba3e5890a0aa45cb02497a1110c906110449f024849d16ec09254a43af0eb83cd16dc12e0db8b2631f45370248535016e266016453714d826516cc6a247e93850d9c36616c416336385c205845b3024978916bcbc217085ab0e68465169c50e808458b785868275c45870249799160c0925e940770f7807513dc39a13d425f024979a0979795099c09209994f5147c27282b44d7024871912ec0921a684d64d584ba02484d64d580ae1a6a04a198a4f6000951250990b654044bb19880ae0c1811a00884ba1a39002341a61aa3944bb02484b9135c51e1a642f733782f501dc4d601d457f1358a8915dc4d662642171358215146c4d61464507135850513ec4d613e44af13584ad084c4d608441631358161073c4d6073422b1358229034c4d603442871358285059c4d60594573135a935116c4d611643cf13583cd15bc4d6402455313599a90dbc4d60db452f1359e45148c4d676b41c313581c113bc4d678744e31359a4512fc4d66e244a71359dd5128c4d677f44971359c39123c4d6747448b1359f91052c4d6052446f135836e1fe81c1008c4d60084443135aac110ec43a55a85a64ed443b00084e110dd78a5e8979221197a9100d47211d43b71dfa80e7aca1122f643a314b819d0e4c4d624043831359ec10ccc2be897405b1358b5a06f81b2016432b1d188d10c8c4d678f40c309c80c20ad43131358ea50a9c2a612342f30bca4950c0caae0c08acd03fc0fe7f69fd63409f71018c06212240ffa719f7633f8d0a7df407701d80fd0a4cd7e36782910bec4b677b42a712584c212d9f0d0a2c4d673e41bb0029a6d068cb062c29fc5021c666021417f1009da5044c4d60e840b386b8092a948862263888e21e81ba56f828a05f8dd213580b28ea89daa13855206885c638a83b604482a607040b339980b2223887a0be822222184350bec0028cc865621e828a352a4320be97ce40194550bec2c6000a3321958dd20bea72e0968f9622f908251e42fb2d1945902ce33219581ba21e888e02c80ae4ed93be4e993d60be93c102cc1ba263887a2238dd2221936a0ca9e82275a5be0c48c960e0825a79780b20cca3ae56595720c895890cce7c20cc4383536822253494e653b9066111432b263888e21e81ba56f828a37484d607583ce03f8b2e35e856638a8112a13431353395564ed955a0968792065a5490aad08220a428b374a84e135817e4cb8392263888e1eb887a56f828a0aa81c222186090aad32e2238c122d2886233a428b374844a2e88bb6399a33207083120d142173048bfa070417f223898e13583760df817e21a81ba56f81c106ecd8e1eb417f0df8376223898e1358ea207381c21fe95bd02cc002120832a065833101dcc1234c4047011889e21ca5b1011c9ee27a8872135804615e854a02480b201d817e6c487ca06e87c20a2996906ed85a000959905fc74621c84d6011856215e854a02c807605f8c1e27b89ce08581ba108841e0fb84a213b8b5611b93a265241bb08580760e68092011854a15e84d621c89ee27a81ba5b385ae0a2c40a18341bb085874621c84d6011856215e854a02c807605f80021a39b7606e857616a41bb1a39a4a10281ba15c9af5085c74621c84d6011856215e854a0e680b201d817e02482161029919085c74608580021a39b7615d9975085d85a5b8842210782166eb878264b42171f0997e1e098e905fc0926d39b566d98e7e4f79af610299721f0985a000857502cc9ea27b804615284d615e89ce1108eb101dc04615284d627b89ea183839a024804615884d60ff9b7e6c69b5e1a380765eb9add01dc92e2469aaa6758789011c04615384d627b89ea1108076011856615384d621c8746024839a6c180b26bd817e6c099f66c49afe6c6996a0bb805e1f0875e53f9556410859a3d6822502cc4d6011854e4f74077011854e13589ee27a860e01d80b2011856605f997208583fe66042170e680921e0997e3428422222861501dc0b2011856627b89ea2798936273a03601d817e65c82aa65684a6107868e0a280920e6940501dc9ea27b804615384d61834047085804605f9b221359b860e68092688893601d994a646853a80d9b66107828a) (packedGroup 6 0x158853a04d9d7277d81e601782ee66c8ff23ce8f0605a822e1ec88ae5b68589051c3da0fa9daa02f9dea1599e162ba84a27838bee39f853a77d8d3a10084762dea26d02fc3be0519cce1599e161289e0e39f829695781aa28fa5b278187c25f38562162402b005802900ec4a200983da6759ad26a082760779e1249f85667838ce27858be610040270f6803a0099e0a77e842a6759c3100ec03a1499e2e0fd9dd100ede0a00e9df9009c3da02f842200983f66759dd102fde2e10783ee70f99d6776407f0de841207780be686807e12b82e627c8e5a055804a0b7812a0638682a4544d31438ca61978eca1a28e42a95a8563468d163718ae63098b8d03ceabe92980f112fc87a91041630588265126c5ae02b446b1a080ad115ca2295a44330df86ad0ccc37e0cc417f035817d105c37e14c41a32bc81a10e2c7461c443671d1871d0d0c7461c5432f1d18bd90c6c7720d942f71dd8365048c1220d942eb2e783650b4c7820d942cf1db8365041c1060d942c725f83650aac7360d9426b2658365097c4f2188419b06685fd000c60e00093c1094c51618142331898002567420f1a684e507ac63200091e9065c1ea18b416708385f504fc63600091f104ec63e000920500fc3da00f41036da9b261a384bd03bdc0e6a19c1d021c1ee8c640432f1836500cc8860d9401700c888e03b80320b1804200580021358a1202184e60a7830a44e90c2431866e126403300c80ad03cc56e0a540ef000849e1a940c3091898622785be027839a29881020af80c28fe40430108032036c86602b40430008605005c03202b8042005888e135404300c80da01080b202b885e1a980021398606021ccc602140430368032000836203985fe135829600c80028a790c281980ae1a9832e9a282d201040e704e80ad036c30a036813e1a940db00ca431024ccfa008403300c888600c8002135849e03b86a500cc09200c86a6036800218b80e628d81661eb8112188a3aa06d841617f8f720bd8605039c09200c86a6036800213582ce17f9b0a03c8309024c0321a9836600084e602483e2135409300084e619982c621e886218886060c68196244a88d00cc0020368a5a139849e0d98d3e218830a024860625b8b76192907e142872642e9052099843237ca2b61d580d635285961b7834200ca45203940db0008296036849e218860609482320aa425300080da221849d08cc0020d98a5a0ba84e5045cca613940db03686a6000888613580ef045885a18140db09786a60b1829628a80020d9826a135a38a258a7fa17f918a432a7de24490ba41480da0c28b76514a16a1d5961235286de86d40db1a9825e09a84d60d98962036800204586068e285fe03b84da2138366258829628a8cfa000823211aa60e2da8266174811a16a40ef00086a60a5826a135832e1398dd2097a38a17f899e0d9a7fa4339136258918a09481161818cfa06182661b6820660e815a03b839a213867d09ac36609786a60b1829600088621818caa45aa69a0e29082244830a46ba22a02c84e5097c6a60008666139825e09a83660a580b20c280020e28862181438b32aa6060aac87a188426b221825f00086a619984e619584d68028c9600081161818296216836625880da1348269063c8720d940db2848a72430a06600082960cb84e604586060e2923e17f86568028c96000862e09a850a09980da063825d036c85a0d98b760c2899e036426b2848a724339136000826a097c84e18840f3000811618180f22dd816d03cc00204580f2181411732a82a903cd13a430920e00084e6431a02a5098cfa37988162598a122138622097826603c850a3258115097c5be0e6838605bc85a0d940f36c2830a5098cfa205895a9c490ca42e8a6a2878e4e00082662de850a03c825e1958ee6a5c82de36c816e9768df20a18596352845503cca1e25680029c490c243190ca819a02a414923e98d81962438912181884e21686220d9a9a603c42ab06582a907bc1ee02b43a702085760e9a87a5b6456f04e830913ac7ee3e2449b21f86210b4c7a21394297552800216040532148365010c4ea010863a187a38a195829616582d20144297187896a9e2a38a19590ca8a1825a0a5a2ce08186162608d9a23589d685680539348611010c96a9e290ca8a1825a01082661268681010c96a9e290c2436903215b8002480865a1a8804201484351aec28204f46b772c84ca73643ab0ea83cd1acc99a0d946af30183b212444679b89c49101c46610182651a9d4ca00085e1125dc1e756875275843271288496109832107bc32600081ed1a7c78a0d94603180800256942d715982d51a5c49670b9c3e7119c422fb8d0a10046930f38b1e19f4683222836519fc3cea46836d19ec98a0d946730448c1e1eb8d4a41586a236c902a90791363258d15100caf639f840230d460b1828002536466f41d8196a70a47e623880d19ac5c20c242cf0a0a38a04f86569038309036cdd23368cde0b380d910dd5b20008611)))) (q (q (q (packedGroup 6 0xa885de00a9baa146a7761734023001822a0118022001803e013808e020851a0f38b220e288ae7869cd67609dc279b9c4a1c1808a3eb80123d6822d00fc0ba028830a00f802202d80060e58b2a1638342227a44204a837e0f381be07485ce17a82e2026898611fa5f208d851e012409b0e485e21ae85fd011c0ba028830a00880b600180ae2dd809a04a81920e583429108ae22ca859216383ce07485ea01183da7829db67949e6a79883221a18e7e0de404701188de175409b001822a02380060f380b64948a5e020808e02e80062c8838a02681de2278e5a28f836a27f8da611640bb00180ba03440a300180a203280d304a81c1032c0a200180bb023836d028c1920288b2a3668389028c02213d8006008858e17a80b609980a202e841609e808208f40a3171859100fc01e028402300f802202580a304a800605c83cd00fc0961fa88ce0d0402302581920d088ca910832a04aa55e02d800600888660f381be074840600f853e154403f001840616585ce02583962ae82f207083ce05685062b88ab22aa8342232889e0caa55e0a586de452a5120b280a203380ca252a93200f8db2170830a378896e0fb85729e28a4a283aa0a0b090c2431a1ca353906a86f8b6e034874e0518e7e39d84e213b8522123906232390a60dc815e01583ae1b38796095414774887ce0eb40234948a5e02b889e0a583ce0748406173a932170830a0518021064c00608a416b246889e98c824d051cb76a44412b2c88169041dec673f9d527f09c9e037c13202240b700180de04180ae08a83a604a83ce070886205d84be07580b504ac0de001822a2c883960e28096a67410749680df037a43103bc4b204740e32df8b7619a8265037ccfa001822a0268b222c583ce070886201f81d202dc5ce9048ce1026c396023867d01fc1d60f38b2219f4007001a5b201f809a28b82d60d58299026c0b600181fa0e6809a099830a0a5811e135aa2243690328c086a5026c00696c807e0918b3202683960b1826e03785660ce82b1037c00696c807e8d489da038807e09b800696c82462cc809a0e582c60ab82b2aa98106064819e03740e30ce807d02dc00696c84de01fc07e02d839a099849e02e40b70e6826602d859a06640df14e84fa0b540b700181fa0e6807e09980ba296820e066829609984d68dda36501fc0060e6807e96c8a2e0b5830d01fc0062cc809a0e581fa01f80b502ec36201740b70e682660519e320e680b600c836102dc266051834a02d9f96122811e1a19f4502dc2960c2865619d84d693d820d01fc39a175404702b80b6008400702e817a001839a191809a2cc80460dd818e1fa87de21e807e0d989fe0b682e6037836207740df0268b3209282728d4824615982b502ec39a09981ca017407f076807d001c00606340b709982960c28b7aa44400721f800501bc59e047400702d839a2cc809a0d983760ae80062d3832e8448d9a158a13d001c39a09980ae2df806e0dd82ba0e682661ec9ca67e280de038817a74180063cc8f560899d9e158857a0919f9a069814501bc9d614e854e152a352909806e0cb9f9902dc39a2cc809a0d98266275887e02b8b7e02d853a153854a8d4a4260ed806e7e640b70e689fa2cc809a0d982660118e660dd82ba21f80ae2df864604a835e17c83f603b80ba02d8336179802a7d642031e1811d04ac17a1fb812d03bc12a01282ca080401700580ed104c0166db440b0059a85018c0160184403005914d0fdc01614d43f30058471082c01608243ef005855d022c01602242ff00582fd0efc01620043af0058481089c016089437b00586290c9c01683e422f005822d001c016001431300595390bec01656842ef00595b50bac0164f2427f00595c509dc016574424b1ac89860d9412704985a907dc1760eb41e70e685be81f82b506acaaa1aa416b1fb839503fc0fe12a4157068838d047c01616e40bf106826501fc266017c16a02f815601781d204b407b04782ea175405f017803a2c381560b480be77a807e772807a0f6803a0878b4a23b405f01e805d055c0be01f9c2e70c84b670a407b01f8aa600e807a34880be11e9e1901eccfa02f807a77c9e7605585660799e7d02fc0be712816b01f9de60fc9e1902fc0be01f8aa502fc0be055c07e4734147005843902fc03a159aa120c4829601e9e7639f9e7d01fc03a02f803a2d583da82881de01f840a3fe40bf2d583da686407f0f6827d017c50a02b403b07d80270098146017803a0f683fe1c3807d00ec05e0f6803a6b48ce100ec03a2a5805d00ec05e00e80260f6832602f9a8207740bf10285661a584267989e6a0799ded017c02600e8146055856602f805e06a83f605a9ddd079cbee10041ab798816b39f83120a5415715980be01783da49f856209283fe05583f60be41577739cca7718d3a079813614a8ff23cea86d051c53a00940bf77883f679a405f12983f60c8403b0099e0a00e883a77283ea76a856678584a20f680be77a814649f9cce) (packedGroup 6 0x8418f0638021007c01e0e54183008801e060417f05f802105ec17a008417305c802108dc672008415f008801e05742330f88021051c0220078145050c01e050802108ac5a6008412b04a8021016c05a008410f043802103ec0fa008400f007800e008422784a8021061c18600842236628021062c18a008421f1108021085c28e00840d30348021024c09200840cb0328021084d20e008420b411802107fc01e47940bb008801e02e41fb41f802107dcf0e00841f3875802102dc01e02d802107be85600840a3008801e02841e36118021077d4760084097008801e02541cf90a8021070d132008408f007808e00841b7008801e5ef41b345b8021069e8aa0084087008801e0214197008801ea16416b4598021020c082008412fa118021041cc9e00840ff341802103dcb7a00840e71448021038cca600840df3428021036cc3200840d7007a0f200840c73438021030cd1600840af83b8021027c01e291409b2df802101dcb76008405f32a8021013c01e188404b3468021011c50a0084037143802100acd1e008c11e00a857e00d8e6600881d20738046012804e159853a0318491012c1ce04180760f382be026402311a8022012802a797402300a8021012c6de00a805e119804a79e405f00a805e09986de119802a0479e1a15f843e1339de500dc12e007825e03682521e4846a9fe87264309076069881900ac11e04b80ae0c280d60ce80c200a80e693d82960388e5a17782de07d828603d80fe16f839a0d6809e0f081e200d80dd03fc30a09087868a88265039c20e030c46a035812e06aa7fa436903202b830a0ce801a723826606586a60c5825203f829693e80c20c440d704b8a6a0358362296820d035c12e11a81aa06ca7fa61090c102bc0ae066812e05a833a039829603581b3036825106ac01e09740d700780d630ba4da08840d700786520c5823102bc12e29a82820d8aa5211a80e60a5a36643690324329052430a1e625a8de608381ea04f865e1a2aa9202b82662428dc63708cb212680d60e741a7331820d04be432135404701183a9013c3fa013812d067ce2e686869d064df821fc8e7e7dd40f30aa869d00bccfa00b40af03c80ad063ccfa087418333e9251030c0c202b417f33e81ed05eccfa9ff417333e832d05ac29e02b415f33e8691051ccfa19f414333e85b504accfa12e407701d80ad016ccfa016410f33e83f5041c51a02b40ff0f980ad03eccfa51940e305080ad037c21202b400f33e800d027c09e02b40d333e8209032ccfa06c40c70cf80ad02eccfa82640b733eaab9028ccfaa6f409ba5180ad025ccfaa45408f33ea8f5021ccfa693408333ea411013c3de02b404b34a80ad011c3b202b403f7059d421d49d4500ec75270340270c884a2341852d007c03e21f884e0218026213887e00e846e0df8a6200f801e05e83ce399835e01181de173805a2b4a835011c0fa04382e601288aa121403b099803e0078039009c03e007839a009826500fc87e02b818e011803e2df826100fc04621f803e0079f71011c87a063887e02b801e07681ca005846e101884e173a41207583ce0d480e230780ae01384961369fd1007c84e21f804630780ae2da887a06383520a5801e013807ea0090ce44d8d0e32a83f101fc50e161404f0a58d1e44a913e41da1e688fa80216186025b9882692086620608275011c01605e861a213887e06383ce04b85560e683f60cb802f96f802d00fc39a0fd402f07b9f7d007cb4a519401b19686a5005c01e00582f60c6803e001801a099a00205f8f4d007c016007801a005818e0f181aa0f2401f006831a0bd82ce001889e09989e2a4c401b005816e1a0831a0bd8006117801a070a41203f401b0068b2a005818e00182f61a0816e00f831a117801e82ca7a600ba8162fe8b5a0a4402f005803e0c68682a4280ad007cb2a007808e141836e0f381de1a4a412a0d8c06a0e8e963a683320b681ee6fd89fd006c0160bd80060c6845e00f868205b8046163802e006808e07d836e077a26617e85ea9e581ee79e402f001804616380160bd831a117a7a600f868202b816e01f81de05c804e001804616380160bd831a191845e0b3802e22a81fe9dd407f06f80c60e8836d011c0160bd831a001845e025804606f80c60db83ce067823a13a404700582f600f809601180060c68646117a7a605b86820b381de05c807e00b81f29dd407f02580ae013c04a0f0a90a0858ce9011c93622a816900fc00607580161a0818e01f81ca05b831a0bd83ce073836e173a41206d81ee7f69caa7b79d660379d09005c00600881d60f3822a2c8838a005a87a01f4017001802207583ce04a801e0db822a2c8838a22788ae025804e00681ca07680b6146886634985ce141843200f836229983c604783da00581060c785ee230a775005c04602080167dc868620b40172bca47a3eb8fb23d68f3a005808a0ef801208b9d11020c28a1a19cf5011deae1a1838100fc1da075851a101889e0ce8986)) (q (packedGroup 6 0x9998195010c11e010804e0d286ed013c11e39c800615f404306a811e39c800603681020109f76053868e7e7404306a811e36490c287982da39c800629a800e299a66602e809e07ba14100fc3d206a403b0a5a18a0c2402f04487ae3cd8c1e3528c96070402b00d80e219785b1007cb0a016400f135811e0c2801e0f490ce44d801228880da176800e00d8202078802a2da8125007c30a0048a22036a7ba433913600786a63258ace045817e00d81e205b401f007826603180c24d982262da803613981221788302118401f01180f600a401339c8005003c036196938d001c0060a5800e064800b00d811d001c00e0028012007802e158800500bc012002802e0c2839a05a8265001c0063d78311007c0060e6856209980e63f1401300280060078296003803a58485620048fc500ec00a0018b2600b800e15881962388f5e24982c60c2808601d81167f6401322b803a043400b005804e0f6801e00b800a010803e0a5800e170830a35780520558fae3d6805614f9f72767806a08b801213084127ca991e741405700b8296007800a01385c20c2800e0f680520558fa23f98d4e010803e7dc9f8a1309f2a6479d06018801214a405300b800a7b5404f002802e0439f71010cb062c09ec900ec5c20bf400b00f801e0a580fe002830a35780f601d80167ab86f67d9400b00b85c20058266026826a025819e002803a0db403f0038296025801e00b803e64781462b88b226478c1e00280c644a913e41da23e416805600d804e0148a223579cde01084c616185c217f803221882660828605015dcee7da9ea2032840a751405301396129148586a00a78a05b88ea8fc860500fc36e005803e00b81d6074846500fc0160db811e00b801e0a581d607481be173803e24a826a0b1830a357810a925844500fc6461a780f2250892e9dd403b07485cd00bc11e02d8bfa00e81b60a580962c38ad63018bfe00b817a007830a35680a20f6845210f816e3538be2014805600d9c8600f9ef1015c0367a940531de80520e380363fb40533e8805e041813a42c403f02a834d00bc346014803600b803e05b40530459f7e7cc810e12d843e7c440430c282fe9eea452161403b02580b6301803a2c3818e099801e0518562001804673d87f27c79d867d981364c4a07aa1b403b112836d007c01e00e82660108b0e1128145010c03a099801e003804200281420db8bfa10b82a5010c00e7f7403b0f6810e0039f81007c00e00790c600e81aa0109f8209980e60f48585010c29606a8a2200e801e43185c20c2a7ba135403b00e81a900fc5c2063403b007912e003803a0568c1e92d80169149612218822a0be403b00e867a6478096003803e01480f900fc2a6a3283d600580f100ec01e458800e1658b6a37d830a010810e7e0401f0568c1e0a58456003804e007830a17082660399f81007c0960038de6007807600e8b0e05e403b01380367db401f003801601381b60078b0e00d82167aa80727d8401f01381b6647800e06580360a99eaa7d892da068a64d003c596352803e00e8b6a2c482960c28df6458906a86f8056112815e056800e307808e025991e15a854205e82c613e88da1b781aa28887d5003c03a015844a057815a0f68d4a1658b6a0a5803e0c28df645ca23e4588b1205d806605e801e3f7934a22b800e7b69fce11586f9019c03a35285962da829600f830a37d917288f80320039f76a88807d015c03e00e8b1205c80ae0998b56159807a08f403b019803e159803a2c7808e02580d606581d206f801617380560f580cea7381820b180f100ec0660758039019c56605740570059349003c296a88800d00fc5661708e0e1918e1200f8056099a932439405715981d2057403f15985c23839ab200f82666f59ab20fa99d66ba403f6f580be653403b79d9e1a0379e6d002d91e00280fe00f8af210380560169d0a0059d021329ce60208b5a05ba8ca00e405b04c8061015c05607681c674940570058b6a0168496647800a03f803e1038016016806605b80827078af21e980563ec8f2209180ea02a9cb5019cb6a7069d567579cbe06e8089016c00a00f840e03f83fe2da805a0729e7900fc03e07683fe770403f0ff803e0059c6a1d49ed1016e266172403f00280fe64783fe2da801605b803e0168082714806670484ca71340674ca9d2e5188f1a3cb83261ad405b03f9ece7189d2a73880661099462a63832500fc3fe07285ce0169db9002c3fe7ab991e002803e70181da733403f002991e0059cea1d4841a69b80a672e81ca733400b093824a005813200f800a75081ca781403f0ff8b6a0f6841a4399a82705400b04c800a2da824a00582561d4803e0729c31095c3fe05b9a6e70581ca099845e020a8367218ad205f424f2bc8411092caf210281c60769d19091c6420184237038820d07fca3602c830a07f80ee25d801a08d41ef36c8dd207b820d090c39a009c1aa0e18311008c026008407f01f802100bc02e0084117045802108ec4d2) (packedGroup 5 0x4c01a024a27e0c2400b024801a000800e001800a0c280b200581661948436a04825a09f80420238161002c00e0028021003c862006400b0038002006809200280a1001c01a024800200c834a0018862004807600b801e008c07e10d401f006834a001807a00c401b13580020248022099801e00f90c243190da433a1e680a903244d801a170839a04f81ea088809e1a98152009401b006820d008c0020068022135820e000896a00a401f000830a0048036099839a0029e1a7ab801607281d67d99d4a0079cf500dc00e0f680461759f45006c0923938036195801a3b7821e20d8aad00dc00e00e86760d8803500ec00a7d740370029e19003c282000c19a00086a60ce826e925a3ea06b817e04b9e79000c03600e800e0ba808a000400f003800a0c1804a099811a01384021808056017805a4228b6a40c8fd214083ba1188596019404f0228251012c09200384d6022803e43090da084903210d806a01b4037024803a05b8016066806201c830aa04800e012826600d82760bb80d20214037002803608d8189012c09201c830aa04899e046804a08c827e0138206079404b02480720c2a812003800a0c182760bb82120348042423912a7d58082012864e3528b6a0864087026818644a913e879905a3b3890a0214073025807a09d4063024806201bdb0a0c2406305b800a00384d6024803629b8072431859601ba02a0999426090403b00c803a218819a0d5800601f807a10d403b00c809228da3aa02c830a1eb8d4a0188da61564007001803900ac02a04740a307f811d006c01a047409f047823a06a409704a811d024c0060a5408f13f811d022c1aa0c5811d021c83206a408328581a901fc1aa07d811d01ec1f204740732dc811d01adc8e0474067077811d018c1ce06a405b06c81a9015c1a606a4053a26811d013e4b206a40431b881a900dca0a06a4023166811d004c5a2047400f196811d001c00e21881aa0478e72036800e00d80067dd809603e9f7e017817e00480b20d59f4603b8309004c11e39c809600d800e010860a03e810a0c280b205f9e11003c1aa00480da013814e39c800e0358c06025809207482d20db844e063401306a80da013814e39c800e0358c0606580120728149004c1aa39c80da013814e0038196008400f06a800e036804e0538b1e2c38012387404f06a800e39c8052374a84e00181aa04780da39c804e7e7868e06a80da7dd4053047804239c800617785467e5868e7d7404f))) (packedGroup 1 0x200c8019000c00e0018002002801201d8dba014915e42e81faa648609)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem branch1check2 : (runProg 6 (evenMask 217) (branch1after1,get4 branch1after1 0) branch1part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h8 h16 h22 h23 h27 h64 h78 h87 h88 h90 h91 h93 h104 h128
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xaa:=zu 19 0 [18,3,51] (by decide)
  have Xab:=zl 28 1 [29,30,24,20,60] (by decide)
  have Xac:=zu 19 1 [18,3,51] (by decide)
  have Xad:=zu 25 1 [24,27,57] (by decide)
  have Xae:=zl 25 1 [24,27,29,17,57] (by decide)
  have Xaf:=zu 31 0 [30,29,27] (by decide)
  have Xag:=zu 22 0 [23,20,54] (by decide)
  have Xah:=zu 27 1 [25,19,59] (by decide)
  have Xai:=zu 19 0 [17,27,3] (by decide)
  have Xaj:=zu 23 0 [19,31,55] (by decide)
  have Xak:=zl 28 1 [30,24,20,12,60] (by decide)
  have Xal:=zc 11 (by decide)
  have Xam:=zu 25 1 [24,9,57] (by decide)
  have Xan:=zu 21 1 [20,5,53] (by decide)
  have Xao:=zl 25 1 [27,29,17,9,57] (by decide)
  have Xap:=zu 22 0 [23,30,6] (by decide)
  have Xaq:=zu 19 0 [23,27,51] (by decide)
  have Xar:=zl 29 0 [28,31,25,21,61] (by decide)
  have Xas:=zu 25 1 [27,17,9] (by decide)
  have Xat:=zu 30 0 [31,14,62] (by decide)
  have Xau:=zl 21 1 [20,23,17,29,53] (by decide)
  have Xav:=zu 27 0 [31,11,59] (by decide)
  have Xaw:=zl 31 0 [30,27,23,15,63] (by decide)
  have Xax:=zu 22 0 [20,18,54] (by decide)
  have Xay:=zu 24 1 [25,28,56] (by decide)
  have Xaz:=zu 20 1 [21,28,4] (by decide)
  have XaA:=zu 30 1 [31,14,62] (by decide)
  have XaB:=zl 21 1 [23,17,29,5,53] (by decide)
  have XaC:=zu 27 1 [25,31,19] (by decide)
  have XaD:=zl 31 1 [30,29,27,23,15] (by decide)
  have XaE:=zu 22 0 [18,30,54] (by decide)
  have XaF:=zu 28 1 [30,20,60] (by decide)
  have XaG:=zu 19 0 [18,23,3] (by decide)
  have XaH:=zu 19 0 [17,23,27] (by decide)
  have XaI:=zu 23 0 [22,19,31] (by decide)
  have XaJ:=zl 28 1 [29,30,24,12,60] (by decide)
  have XaK:=zc 4 (by decide)
  have XaL:=zu 31 0 [30,29,23] (by decide)
  have XaM:=zu 22 0 [23,18,30] (by decide)
  have XaN:=zu 27 1 [25,11,59] (by decide)
  have XaO:=zu 19 0 [17,27,51] (by decide)
  have XaP:=zl 23 0 [21,19,31,7,55] (by decide)
  have XaQ:=zl 19 1 [18,17,23,27,3] (by decide)
  have XaR:=zc 2 (by decide)
  have XaS:=zs 30 (by decide)
  have XaT:=zs 27 (by decide)
  have XaU:=zc 10 (by decide)
  have XaV:=zu 22 0 [23,30,54] (by decide)
  have XaW:=zu 19 0 [23,3,51] (by decide)
  have XaX:=zc 3 (by decide)
  have XaY:=zl 19 1 [17,23,27,3,51] (by decide)
  have XaZ:=zu 25 1 [27,17,57] (by decide)
  have Xba:=zu 30 0 [22,14,62] (by decide)
  have Xbb:=zu 27 0 [19,11,59] (by decide)
  have Xbc:=zl 31 0 [29,27,23,15,63] (by decide)
  have Xbd:=zu 20 1 [21,28,52] (by decide)
  have Xbe:=zu 30 1 [28,14,62] (by decide)
  have Xbf:=zu 22 0 [23,20,18] (by decide)
  have Xbg:=zu 27 1 [25,31,11] (by decide)
  have Xbh:=zu 22 0 [18,6,54] (by decide)
  have Xbi:=zu 19 0 [18,23,51] (by decide)
  have Xbj:=zu 19 0 [17,23,3] (by decide)
  have Xbk:=zu 23 0 [22,19,55] (by decide)
  have Xbl:=zl 28 1 [29,30,20,12,60] (by decide)
  have Xbm:=zc 5 (by decide)
  have Xbn:=zu 25 1 [24,17,9] (by decide)
  have Xbo:=zu 21 1 [20,17,53] (by decide)
  have Xbp:=zu 31 0 [30,27,23] (by decide)
  have Xbq:=zu 22 0 [23,18,6] (by decide)
  have Xbr:=zu 19 0 [17,3,51] (by decide)
  have Xbs:=zu 29 0 [31,13,61] (by decide)
  have Xbt:=zl 19 1 [18,17,23,27,51] (by decide)
  have Xbu:=zu 30 0 [31,22,14] (by decide)
  have Xbv:=zu 27 0 [31,19,11] (by decide)
  have Xbw:=zl 31 0 [30,29,27,15,63] (by decide)
  have Xbx:=zu 22 0 [23,6,54] (by decide)
  have Xby:=zu 19 0 [27,3,51] (by decide)
  have Xbz:=zu 25 1 [27,9,57] (by decide)
  have XbA:=zu 30 1 [31,28,14] (by decide)
  have XbB:=zu 28 1 [30,24,20] (by decide)
  have XbC:=zu 19 0 [18,17,51] (by decide)
  have XbD:=zu 25 1 [24,27,17] (by decide)
  have XbE:=zc 0 (by decide)
  have XbF:=zu 25 1 [17,9,57] (by decide)
  have XbG:=zl 30 1 [31,26,22,14,62] (by decide)
  have XbH:=zu 27 1 [25,31,59] (by decide)
  have XbI:=zu 22 0 [30,6,54] (by decide)
  have XbJ:=zu 19 0 [17,23,51] (by decide)
  have XbK:=zu 23 0 [22,31,55] (by decide)
  have XbL:=zl 28 1 [29,24,20,12,60] (by decide)
  have XbM:=zl 25 1 [24,29,17,9,57] (by decide)
  have XbN:=zu 31 0 [29,27,23] (by decide)
  have XbO:=zu 22 0 [23,18,54] (by decide)
  have XbP:=zu 19 0 [23,27,3] (by decide)
  have XbQ:=zl 24 0 [25,26,28,16,8] (by decide)
  have XbR:=zu 30 0 [31,22,62] (by decide)
  have XbS:=zl 21 1 [20,23,17,29,5] (by decide)
  have XbT:=zu 27 0 [31,19,59] (by decide)
  have XbU:=zl 31 0 [30,29,23,15,63] (by decide)
  have XbV:=zu 24 1 [25,28,8] (by decide)
  have XbW:=zu 30 1 [31,28,62] (by decide)
  have XbX:=zu 31 1 [30,27,15] (by decide)
  have XbY:=zu 28 1 [30,20,12] (by decide)
  have XbZ:=zu 19 0 [18,23,27] (by decide)
  have Xca:=zu 25 1 [24,27,9] (by decide)
  have Xcb:=zl 25 1 [24,27,29,17,9] (by decide)
  have Xcc:=zs 31 (by decide)
  have Xcd:=zu 22 0 [23,20,6] (by decide)
  have Xce:=zu 27 1 [25,19,11] (by decide)
  have Xcf:=zl 28 1 [29,30,24,20,12] (by decide)
  have Xcg:=zu 19 0 [18,27,51] (by decide)
  have Xci:=zu 3 1 [2,11,19] (by decide)
  have Xcj:=zl 8 1 [9,10,12,24,40] (by decide)
  have Xck:=zl 59 0 [58,63,51,43,27] (by decide)
  have Xcl:=zl 13 0 [15,9,5,29,45] (by decide)
  have Xcm:=zu 33 1 [35,41,49] (by decide)
  have Xco:=zb 0 4 (by decide)
  have Xcp:=zu 53 1 [52,55,61] (by decide)
  have Xct:=zu 15 1 [14,11,47] (by decide)
  have Xcu:=zl 34 1 [35,32,38,50,2] (by decide)
  have Xcw:=zu 39 1 [35,47,55] (by decide)
  have Xcy:=zu 57 1 [56,61,25] (by decide)
  have Xcz:=zs 11 (by decide)
  have XcA:=zu 47 1 [43,39,15] (by decide)
  have XcB:=zl 61 0 [60,63,57,53,45] (by decide)
  have XcC:=zu 35 1 [39,51,3] (by decide)
  have XcD:=zu 51 0 [59,35,19] (by decide)
  have XcH:=zs 12 (by decide)
  have XcJ:=zl 62 0 [63,60,58,54,46] (by decide)
  have XcK:=zu 37 0 [33,53,5] (by decide)
  have XcL:=zu 51 1 [55,59,19] (by decide)
  have XcO:=zl 55 0 [54,53,51,63,23] (by decide)
  have XcP:=zu 9 0 [8,13,41] (by decide)
  have XcQ:=zl 14 0 [15,12,6,30,46] (by decide)
  have XcR:=zl 33 1 [32,35,37,41,49] (by decide)
  have XcT:=zu 39 1 [38,35,47] (by decide)
  have XcW:=zs 10 (by decide)
  have XcY:=zu 35 0 [33,51,3] (by decide)
  have XcZ:=zl 39 1 [38,37,35,47,55] (by decide)
  have Xda:=zu 6 0 [2,14,38] (by decide)
  have Xdc:=zu 57 1 [59,49,41] (by decide)
  have Xdd:=zl 11 0 [10,9,15,3,43] (by decide)
  have Xde:=zl 61 0 [63,57,53,45,29] (by decide)
  have Xdf:=zl 17 0 [16,19,21,1,49] (by decide)
  have Xdh:=zu 51 1 [50,55,59] (by decide)
  have Xdi:=zl 2 1 [3,6,10,18,34] (by decide)
  have Xdj:=zu 41 1 [33,57,9] (by decide)
  have Xdk:=zu 54 1 [55,50,62] (by decide)
  have Xdo:=zl 51 1 [50,49,55,35,19] (by decide)
  have Xdp:=zl 38 0 [39,36,46,54,6] (by decide)
  have Xdq:=zu 53 0 [52,55,61] (by decide)
  have Xds:=zu 55 1 [54,53,51] (by decide)
  have Xdt:=zu 9 0 [13,1,41] (by decide)
  have Xdv:=zl 59 1 [58,57,63,43,27] (by decide)
  have Xdw:=zl 33 1 [32,37,41,49,1] (by decide)
  have Xdy:=zb 3 4 (by decide)
  have XdA:=zu 53 1 [55,61,37] (by decide)
  have XdB:=zl 5 0 [4,7,1,21,37] (by decide)
  have XdC:=zu 57 0 [59,49,41] (by decide)
  have XdG:=zl 15 1 [14,13,11,31,47] (by decide)
  have XdI:=zb 11 0 (by decide)
  have XdJ:=zu 54 0 [55,62,38] (by decide)
  have XdK:=zu 57 1 [61,49,25] (by decide)
  have XdL:=zl 61 1 [60,63,57,53,45] (by decide)
  have XdM:=zu 17 1 [19,21,49] (by decide)
  have XdO:=zu 51 1 [50,59,19] (by decide)
  have XdP:=zb 17 0 (by decide)
  have XdQ:=zu 3 0 [11,19,35] (by decide)
  have XdR:=zl 41 1 [40,43,33,57,9] (by decide)
  have XdT:=zl 58 1 [59,56,62,50,26] (by decide)
  have XdU:=zu 12 1 [4,28,44] (by decide)
  have XdV:=zu 33 0 [35,37,41] (by decide)
  have XdW:=zl 62 1 [63,58,54,46,30] (by decide)
  have XdX:=zu 19 0 [18,17,27] (by decide)
  have XdY:=zu 37 1 [36,39,53] (by decide)
  have XdZ:=zu 53 0 [55,61,37] (by decide)
  have Xec:=zl 55 1 [54,53,51,63,23] (by decide)
  have Xed:=zu 9 1 [8,11,25] (by decide)
  have Xef:=zs 60 (by decide)
  have Xei:=zb 5 2 (by decide)
  have Xek:=zu 53 1 [49,61,21] (by decide)
  have Xel:=zl 47 0 [46,45,43,63,15] (by decide)
  have Xem:=zs 61 (by decide)
  have Xen:=zu 35 1 [33,39,51] (by decide)
  have Xeo:=zu 41 0 [33,57,9] (by decide)
  have Xep:=zu 54 0 [52,62,22] (by decide)
  have Xeq:=zl 6 1 [4,2,14,22,38] (by decide)
  have Xer:=zs 58 (by decide)
  have Xes:=zl 11 1 [10,9,15,27,43] (by decide)
  have Xeu:=zl 61 1 [60,57,53,45,29] (by decide)
  have Xev:=zu 17 1 [21,25,49] (by decide)
  have Xew:=zs 37 (by decide)
  have Xex:=zu 51 1 [49,55,19] (by decide)
  have Xey:=zb 17 4 (by decide)
  have XeA:=zl 54 1 [55,50,62,38,22] (by decide)
  have XeD:=zl 59 0 [58,57,63,51,43] (by decide)
  have XeE:=zl 13 0 [12,15,9,5,29] (by decide)
  have XeF:=zl 33 0 [32,35,37,49,1] (by decide)
  have XeH:=zb 0 2 (by decide)
  have XeI:=zu 37 1 [39,33,5] (by decide)
  have XeL:=zu 55 0 [54,51,23] (by decide)
  have XeM:=zs 9 (by decide)
  have XeO:=zl 59 0 [57,63,51,43,27] (by decide)
  have XeP:=zs 14 (by decide)
  have XeQ:=zu 33 1 [35,41,1] (by decide)
  have XeS:=zu 39 1 [38,37,47] (by decide)
  have XeT:=zu 53 1 [52,55,21] (by decide)
  have XeW:=zl 56 1 [57,58,60,40,24] (by decide)
  have XeX:=zu 9 1 [11,25,41] (by decide)
  have XeY:=zl 45 1 [47,41,37,61,13] (by decide)
  have Xfa:=zs 35 (by decide)
  have Xfc:=zu 6 0 [4,14,22] (by decide)
  have Xfe:=zu 57 1 [56,41,25] (by decide)
  have Xff:=zl 47 1 [46,45,43,63,15] (by decide)
  have Xfg:=zl 61 0 [60,63,57,53,29] (by decide)
  have Xfi:=zu 54 0 [62,38,22] (by decide)
  have Xfj:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Xfl:=zl 31 1 [29,27,23,15,63] (by decide)
  have Xfm:=zl 62 0 [63,60,58,46,30] (by decide)
  have Xfn:=zl 18 1 [19,16,22,26,2] (by decide)
  have Xfo:=zl 37 0 [36,39,33,45,53] (by decide)
  have Xfp:=zu 51 1 [59,35,19] (by decide)
  have Xfq:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Xfs:=zu 3 1 [1,11,19] (by decide)
  have Xft:=zl 55 0 [54,53,63,39,23] (by decide)
  have Xfv:=zl 14 0 [15,10,6,30,46] (by decide)
  have Xfy:=zu 53 1 [55,49,61] (by decide)
  have XfA:=zu 57 0 [56,61,41] (by decide)
  have XfC:=zl 35 0 [34,33,39,43,51] (by decide)
  have XfG:=zs 54 (by decide)
  have XfH:=zu 6 0 [14,22,38] (by decide)
  have XfJ:=zu 57 1 [59,49,25] (by decide)
  have XfK:=zl 11 0 [10,9,15,27,43] (by decide)
  have XfL:=zu 51 1 [50,55,35] (by decide)
  have XfM:=zb 14 3 (by decide)
  have XfN:=zs 3 (by decide)
  have XfO:=zl 41 1 [40,43,45,33,57] (by decide)
  have XfP:=zu 54 1 [55,62,38] (by decide)
  have XfT:=zl 62 1 [63,60,58,54,46] (by decide)
  have XfU:=zl 18 1 [16,22,26,2,50] (by decide)
  have XfV:=zb 23 1 (by decide)
  have XfW:=zl 38 0 [39,34,46,54,6] (by decide)
  have XfX:=zu 3 1 [11,19,35] (by decide)
  have XfZ:=zl 59 1 [58,57,51,43,27] (by decide)
  have Xga:=zl 14 1 [15,12,10,6,46] (by decide)
  have Xgc:=zb 3 5 (by decide)
  have Xge:=zu 53 1 [55,61,21] (by decide)
  have Xgg:=zu 57 0 [61,49,41] (by decide)
  have Xgj:=zu 60 1 [62,44,28] (by decide)
  have Xgk:=zl 50 1 [51,54,58,34,18] (by decide)
  have Xgl:=zb 11 1 (by decide)
  have Xgo:=zu 54 0 [55,62,22] (by decide)
  have Xgp:=zu 57 1 [61,41,25] (by decide)
  have Xgq:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Xgr:=zl 61 1 [60,63,57,53,29] (by decide)
  have Xgt:=zb 17 1 (by decide)
  have Xgu:=zl 41 1 [40,45,33,57,9] (by decide)
  have Xgv:=zs 59 (by decide)
  have Xgw:=zu 13 0 [12,9,29] (by decide)
  have Xgy:=zl 62 1 [60,58,54,46,30] (by decide)
  have Xgz:=zu 19 0 [18,17,3] (by decide)
  have XgA:=zu 37 1 [36,33,53] (by decide)
  have XgC:=zb 24 0 (by decide)
  have XgD:=zu 38 1 [39,54,6] (by decide)
  have XgH:=zl 14 1 [12,10,6,30,46] (by decide)
  have XgJ:=zs 50 (by decide)
  have XgL:=zu 39 1 [37,47,55] (by decide)
  have XgN:=zu 57 1 [56,59,61] (by decide)
  have XgP:=zl 47 0 [46,45,39,63,15] (by decide)
  have XgQ:=zu 51 0 [55,59,35] (by decide)
  have XgR:=zb 13 0 (by decide)
  have XgT:=zl 41 0 [40,43,45,33,57] (by decide)
  have XgV:=zl 11 1 [10,9,3,27,43] (by decide)
  have XgW:=zl 31 1 [30,29,27,23,63] (by decide)
  have XgX:=zl 61 1 [63,57,53,45,29] (by decide)
  have XgY:=zu 37 0 [36,33,53] (by decide)
  have XgZ:=zu 51 1 [49,59,19] (by decide)
  have Xha:=zl 54 1 [52,50,62,38,22] (by decide)
  have Xhb:=zl 13 0 [12,15,9,5,45] (by decide)
  have Xhf:=zu 55 0 [53,51,23] (by decide)
  have Xhg:=zl 14 0 [15,12,10,6,46] (by decide)
  have Xhh:=zu 33 1 [37,41,49] (by decide)
  have Xhj:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Xhk:=zu 53 1 [52,61,37] (by decide)
  have Xhm:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Xhn:=zs 57 (by decide)
  have Xho:=zu 9 1 [1,25,41] (by decide)
  have Xhs:=zu 57 1 [59,61,41] (by decide)
  have Xht:=zl 61 0 [60,63,57,45,29] (by decide)
  have Xhu:=zl 17 0 [16,19,21,25,1] (by decide)
  have Xhv:=zl 51 0 [50,49,55,35,19] (by decide)
  have Xhw:=zb 14 0 (by decide)
  have Xhy:=zu 54 1 [55,52,62] (by decide)
  have Xhz:=zl 62 0 [63,60,54,46,30] (by decide)
  have XhA:=zl 18 1 [19,16,22,26,50] (by decide)
  have XhB:=zl 37 0 [36,39,33,45,5] (by decide)
  have XhC:=zl 51 1 [50,49,55,59,35] (by decide)
  have XhE:=zl 38 0 [39,36,34,46,54] (by decide)
  have XhG:=zl 55 0 [54,51,63,39,23] (by decide)
  have XhH:=zu 9 0 [11,13,41] (by decide)
  have XhJ:=zl 59 1 [58,57,63,51,43] (by decide)
  have XhK:=zl 14 0 [12,10,6,30,46] (by decide)
  have XhL:=zl 33 1 [32,35,37,49,1] (by decide)
  have XhN:=zs 5 (by decide)
  have XhR:=zu 60 1 [61,44,28] (by decide)
  have XhS:=zu 15 1 [11,31,47] (by decide)
  have XhW:=zu 57 1 [59,41,25] (by decide)
  have XhX:=zl 11 0 [10,15,3,27,43] (by decide)
  have XhY:=zu 17 1 [19,21,25] (by decide)
  have XhZ:=zl 36 0 [37,38,32,52,4] (by decide)
  have Xia:=zb 14 4 (by decide)
  have Xib:=zl 41 1 [40,43,45,33,9] (by decide)
  have Xic:=zu 54 1 [52,62,38] (by decide)
  have Xif:=zu 12 1 [14,28,44] (by decide)
  have Xig:=zl 62 1 [63,60,58,46,30] (by decide)
  have Xih:=zs 19 (by decide)
  have Xii:=zl 51 1 [50,55,59,35,19] (by decide)
  have Xik:=zu 53 0 [55,49,61] (by decide)
  have Xim:=zl 59 1 [58,63,51,43,27] (by decide)
  have Xin:=zl 14 1 [15,12,10,30,46] (by decide)
  have Xiq:=zu 39 1 [37,35,47] (by decide)
  have Xir:=zu 53 1 [55,37,21] (by decide)
  have Xit:=zl 57 0 [56,59,61,49,25] (by decide)
  have Xiv:=zs 47 (by decide)
  have Xiw:=zu 60 1 [56,44,28] (by decide)
  have Xix:=zs 51 (by decide)
  have Xiy:=zb 11 2 (by decide)
  have XiB:=zu 54 0 [55,38,22] (by decide)
  have XiD:=zu 57 1 [49,41,25] (by decide)
  have XiE:=zl 11 1 [10,9,15,3,27] (by decide)
  have XiG:=zl 61 1 [60,63,57,45,29] (by decide)
  have XiH:=zu 51 1 [49,55,59] (by decide)
  have XiI:=zb 17 2 (by decide)
  have XiJ:=zl 3 0 [2,1,7,19,35] (by decide)
  have XiK:=zl 54 1 [55,52,50,38,22] (by decide)
  have XiL:=zu 33 0 [37,41,49] (by decide)
  have XiO:=zu 38 1 [36,54,6] (by decide)
  have XiP:=zl 53 0 [52,55,49,37,21] (by decide)
  have XiR:=zu 9 1 [8,25,41] (by decide)
  have XiS:=zu 29 1 [28,25,21] (by decide)
  have XiV:=zb 5 4 (by decide)
  have XiX:=zu 53 1 [61,37,21] (by decide)
  have XiZ:=zu 57 1 [56,59,25] (by decide)
  have Xjb:=zl 47 0 [46,43,39,63,15] (by decide)
  have Xjc:=zu 51 0 [55,59,19] (by decide)
  have Xjd:=zb 13 1 (by decide)
  have Xjf:=zl 41 0 [40,43,45,33,9] (by decide)
  have Xji:=zl 11 1 [10,15,3,27,43] (by decide)
  have Xjj:=zs 62 (by decide)
  have Xjk:=zu 51 1 [49,35,19] (by decide)
  have Xjl:=zb 18 0 (by decide)
  have Xjn:=zs 55 (by decide)
  have Xjq:=zl 59 0 [58,57,63,43,27] (by decide)
  have Xjr:=zl 13 0 [12,15,9,29,45] (by decide)
  have Xjs:=zu 37 1 [39,53,5] (by decide)
  have Xjx:=zl 55 0 [54,53,51,63,39] (by decide)
  have Xjz:=zl 14 0 [15,12,10,30,46] (by decide)
  have XjA:=zu 33 1 [37,41,1] (by decide)
  have XjC:=zu 53 1 [52,61,21] (by decide)
  have XjE:=zl 9 1 [8,11,13,1,41] (by decide)
  have XjH:=zu 15 1 [14,31,47] (by decide)
  have XjK:=zu 6 0 [2,14,22] (by decide)
  have XjM:=zu 57 1 [59,61,25] (by decide)
  have XjN:=zl 11 0 [10,9,15,3,27] (by decide)
  have XjO:=zl 61 0 [60,63,53,45,29] (by decide)
  have XjP:=zl 17 0 [16,19,21,25,49] (by decide)
  have XjQ:=zs 36 (by decide)
  have XjR:=zb 14 1 (by decide)
  have XjV:=zl 62 0 [63,58,54,46,30] (by decide)
  have XjW:=zl 18 1 [19,16,22,2,50] (by decide)
  have XjX:=zl 51 1 [50,49,55,59,19] (by decide)
  have XjZ:=zs 53 (by decide)
  have Xka:=zl 59 1 [58,57,63,51,27] (by decide)
  have Xkb:=zl 33 1 [32,35,41,49,1] (by decide)
  have Xkd:=zu 39 1 [38,47,55] (by decide)
  have Xke:=zu 53 1 [55,49,21] (by decide)
  have Xkg:=zu 57 0 [59,61,41] (by decide)
  have Xkn:=zl 11 0 [9,15,3,27,43] (by decide)
  have Xkp:=zu 51 1 [50,59,35] (by decide)
  have Xkq:=zb 14 5 (by decide)
  have Xkr:=zl 41 1 [40,43,45,57,9] (by decide)
  have Xks:=zu 54 1 [50,62,38] (by decide)
  have Xkv:=zu 12 1 [8,28,44] (by decide)
  have Xkw:=zs 33 (by decide)
  have Xkx:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Xky:=zl 62 1 [63,60,54,46,30] (by decide)
  have Xkz:=zu 19 0 [18,17,23] (by decide)
  have XkA:=zu 37 1 [36,39,33] (by decide)
  have XkB:=zl 51 1 [49,55,59,35,19] (by decide)
  have XkC:=zb 23 3 (by decide)
  have XkE:=zu 55 1 [53,51,39] (by decide)
  have XkG:=zl 59 1 [57,63,51,43,27] (by decide)
  have XkH:=zl 14 1 [15,12,6,30,46] (by decide)
  have XkI:=zu 53 1 [49,61,37] (by decide)
  have XkK:=zl 57 0 [56,59,49,41,25] (by decide)
  have XkM:=zu 60 1 [52,44,28] (by decide)
  have XkN:=zs 41 (by decide)
  have XkP:=zl 57 1 [56,59,61,49,41] (by decide)
  have XkQ:=zl 61 1 [60,63,53,45,29] (by decide)
  have XkR:=zu 17 1 [21,25,1] (by decide)
  have XkS:=zl 36 1 [37,38,32,52,4] (by decide)
  have XkT:=zu 51 1 [49,55,35] (by decide)
  have XkV:=zl 54 1 [55,52,62,38,22] (by decide)
  have XkX:=zu 59 0 [57,51,27] (by decide)
  have XkY:=zu 13 0 [9,5,29] (by decide)
  have Xla:=zu 37 1 [39,33,53] (by decide)
  have Xlb:=zl 38 1 [36,34,46,54,6] (by decide)
  have Xld:=zu 9 1 [11,1,25] (by decide)
  have Xlf:=zu 15 1 [14,11,31] (by decide)
  have Xlg:=zl 53 1 [52,55,49,61,37] (by decide)
  have Xli:=zl 10 1 [11,8,14,2,26] (by decide)
  have Xlj:=zu 61 0 [57,53,29] (by decide)
  have Xlk:=zu 35 1 [33,51,3] (by decide)
  have Xll:=zb 13 2 (by decide)
  have Xln:=zl 41 0 [40,43,45,57,9] (by decide)
  have Xlo:=zu 54 0 [50,62,22] (by decide)
  have Xlr:=zl 11 1 [9,15,3,27,43] (by decide)
  have Xls:=zl 31 1 [30,29,23,15,63] (by decide)
  have Xlu:=zl 18 0 [19,16,26,2,50] (by decide)
  have Xlv:=zu 37 0 [36,53,5] (by decide)
  have Xlw:=zu 51 1 [55,59,35] (by decide)
  have Xlx:=zu 55 0 [54,53,51] (by decide)
  have Xly:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Xlz:=zl 59 0 [58,57,51,43,27] (by decide)
  have XlA:=zl 13 0 [12,15,5,29,45] (by decide)
  have XlB:=zu 33 1 [35,37,41] (by decide)
  have XlD:=zu 37 1 [33,45,53] (by decide)
  have XlG:=zu 37 1 [33,53,5] (by decide)
  have XlH:=zl 22 0 [23,18,30,6,54] (by decide)
  have XlJ:=zu 55 0 [54,53,23] (by decide)
  have XlK:=zs 45 (by decide)
  have XlM:=zu 39 1 [38,37,35] (by decide)
  have XlP:=zu 9 1 [11,1,41] (by decide)
  have XlQ:=zu 29 1 [28,21,61] (by decide)
  have XlS:=zb 6 0 (by decide)
  have XlT:=zu 21 1 [20,17,29] (by decide)
  have XlU:=zl 53 1 [52,55,49,61,21] (by decide)
  have XlV:=zs 6 (by decide)
  have XlX:=zb 13 3 (by decide)
  have XlY:=zu 41 1 [43,45,33] (by decide)
  have XlZ:=zu 54 0 [50,38,22] (by decide)
  have Xma:=zu 7 1 [6,3,15] (by decide)
  have Xmb:=zl 31 1 [30,27,23,15,63] (by decide)
  have Xmc:=zu 18 1 [19,2,50] (by decide)
  have Xmd:=zb 20 0 (by decide)
  have Xmf:=zu 38 0 [36,54,6] (by decide)
  have Xmg:=zu 3 1 [1,7,35] (by decide)
  have Xmi:=zu 59 1 [57,43,27] (by decide)
  have Xmk:=zu 19 1 [27,3,51] (by decide)
  have Xml:=zu 53 1 [52,37,21] (by decide)
  have Xmm:=zu 57 0 [56,59,41] (by decide)
  have Xmn:=zu 29 1 [25,21,61] (by decide)
  have Xmp:=zu 15 1 [11,7,31] (by decide)
  have Xmr:=zb 9 1 (by decide)
  have Xmt:=zl 53 1 [55,49,61,37,21] (by decide)
  have Xmu:=zl 31 0 [30,29,27,23,15] (by decide)
  have Xmw:=zb 14 2 (by decide)
  have Xmx:=zu 7 1 [5,3,39] (by decide)
  have Xmy:=zu 27 1 [19,11,59] (by decide)
  have XmB:=zl 62 0 [60,58,54,46,30] (by decide)
  have XmC:=zl 18 1 [19,16,26,2,50] (by decide)
  have XmD:=zl 37 0 [36,39,45,53,5] (by decide)
  have XmE:=zb 22 5 (by decide)
  have XmG:=zu 3 1 [7,19,35] (by decide)
  have XmH:=zl 24 0 [25,26,28,16,56] (by decide)
  have XmI:=zu 14 1 [15,6,30] (by decide)
  have XmJ:=zl 19 1 [18,23,27,3,51] (by decide)
  have XmK:=zu 39 1 [38,47,7] (by decide)
  have XmM:=zl 35 0 [34,39,43,51,3] (by decide)
  have XmN:=zs 2 (by decide)
  have XmP:=zu 6 1 [7,4,38] (by decide)
  have XmQ:=zl 43 1 [41,47,35,59,11] (by decide)
  have XmR:=zu 11 1 [10,15,27] (by decide)
  have XmT:=zl 54 1 [55,52,50,62,38] (by decide)
  have XmV:=zu 28 1 [29,30,12] (by decide)
  have XmW:=zs 49 (by decide)
  have XmX:=zs 52 (by decide)
  have XmY:=zb 23 4 (by decide)
  have Xna:=zu 19 1 [18,17,3] (by decide)
  have Xnb:=zu 38 1 [39,36,6] (by decide)
  have Xnc:=zu 29 1 [28,31,21] (by decide)
  have Xnd:=zl 14 1 [15,10,6,30,46] (by decide)
  have Xne:=zu 39 1 [37,35,7] (by decide)
  have Xnf:=zu 5 1 [4,7,21] (by decide)
  have Xng:=zu 25 1 [29,17,57] (by decide)
  have Xni:=zl 57 0 [56,61,49,41,25] (by decide)
  have Xnl:=zu 51 0 [50,35,19] (by decide)
  have Xnm:=zb 11 5 (by decide)
  have Xnp:=zl 3 0 [1,7,11,19,35] (by decide)
  have Xns:=zl 37 1 [36,33,45,53,5] (by decide)
  have Xnt:=zu 3 1 [2,11,35] (by decide)
  have Xnv:=zu 19 1 [17,27,3] (by decide)
  have Xnw:=zu 25 1 [24,29,17] (by decide)
  have Xnx:=zu 29 1 [31,25,21] (by decide)
  have Xny:=zu 15 1 [14,7,31] (by decide)
  have XnA:=zb 8 1 (by decide)
  have XnB:=zu 21 1 [20,17,5] (by decide)
  have XnC:=zu 39 1 [35,47,7] (by decide)
  have XnD:=zl 53 1 [52,55,49,37,21] (by decide)
  have XnE:=zl 25 1 [24,27,29,9,57] (by decide)
  have XnF:=zu 11 0 [10,3,27] (by decide)
  have XnG:=zs 17 (by decide)
  have XnH:=zu 35 1 [43,51,3] (by decide)
  have XnI:=zl 51 0 [50,49,55,59,19] (by decide)
  have XnJ:=zb 13 5 (by decide)
  have XnK:=zu 41 1 [43,33,57] (by decide)
  have XnL:=zu 7 1 [6,3,39] (by decide)
  have XnO:=zb 20 2 (by decide)
  have XnP:=zu 38 0 [34,54,6] (by decide)
  have XnQ:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have XnR:=zu 9 0 [11,13,1] (by decide)
  have XnS:=zs 29 (by decide)
  have XnT:=zu 59 1 [51,43,27] (by decide)
  have XnU:=zl 33 1 [32,35,37,41,1] (by decide)
  have XnV:=zb 3 0 (by decide)
  have XnW:=zu 39 1 [38,35,55] (by decide)
  have XnX:=zl 4 1 [5,6,12,20,36] (by decide)
  have XnY:=zu 25 1 [27,29,17] (by decide)
  have Xob:=zu 15 1 [11,7,47] (by decide)
  have Xoc:=zb 9 2 (by decide)
  have Xod:=zu 21 1 [17,29,53] (by decide)
  have Xoe:=zl 31 0 [30,29,27,23,63] (by decide)
  have Xog:=zu 61 1 [60,57,53] (by decide)
  have Xoh:=zl 17 0 [16,21,25,1,49] (by decide)
  have Xoj:=zu 7 1 [5,15,39] (by decide)
  have Xok:=zl 27 1 [26,31,19,11,59] (by decide)
  have Xon:=zl 37 0 [36,33,45,53,5] (by decide)
  have Xoo:=zl 51 1 [50,49,59,35,19] (by decide)
  have Xoq:=zu 53 0 [52,55,37] (by decide)
  have Xor:=zl 24 0 [25,26,16,8,56] (by decide)
  have Xos:=zu 55 1 [54,53,39] (by decide)
  have Xot:=zl 9 0 [8,11,13,1,25] (by decide)
  have Xou:=zl 29 0 [28,25,21,13,61] (by decide)
  have Xox:=zu 39 1 [38,55,7] (by decide)
  have Xoy:=zl 5 0 [4,7,13,21,37] (by decide)
  have XoA:=zl 35 0 [33,39,43,51,3] (by decide)
  have XoB:=zl 21 1 [20,23,17,5,53] (by decide)
  have XoC:=zu 6 1 [7,2,14] (by decide)
  have XoE:=zu 11 1 [15,3,27] (by decide)
  have XoF:=zu 17 1 [19,25,1] (by decide)
  have XoG:=zu 51 1 [50,35,19] (by decide)
  have XoH:=zl 3 0 [2,1,7,11,19] (by decide)
  have XoI:=zu 22 0 [20,30,6] (by decide)
  have XoJ:=zl 54 1 [55,52,50,62,22] (by decide)
  have XoL:=zu 28 1 [29,24,20] (by decide)
  have XoN:=zu 33 0 [35,41,1] (by decide)
  have XoP:=zu 19 1 [18,17,51] (by decide)
  have XoQ:=zl 53 0 [52,55,49,61,21] (by decide)
  have XoS:=zu 25 1 [24,27,29] (by decide)
  have XoU:=zu 9 1 [8,11,41] (by decide)
  have XoV:=zu 29 1 [28,31,61] (by decide)
  have XoW:=zb 5 3 (by decide)
  have XoX:=zu 53 1 [49,37,21] (by decide)
  have XoY:=zu 5 1 [7,1,21] (by decide)
  have XoZ:=zu 25 1 [29,9,57] (by decide)
  have Xpa:=zu 61 0 [60,57,53] (by decide)
  have Xpc:=zu 35 1 [33,39,3] (by decide)
  have Xpd:=zu 54 0 [52,38,22] (by decide)
  have Xpe:=zu 7 1 [6,5,3] (by decide)
  have Xph:=zl 17 1 [16,19,21,1,49] (by decide)
  have Xpi:=zb 17 5 (by decide)
  have Xpj:=zu 3 1 [2,7,11] (by decide)
  have Xpm:=zu 28 1 [24,20,12] (by decide)
  have Xpo:=zl 59 0 [58,57,63,51,27] (by decide)
  have Xpp:=zl 33 0 [32,35,41,49,1] (by decide)
  have Xpq:=zu 37 1 [39,45,53] (by decide)
  have Xpr:=zl 52 0 [53,54,60,36,20] (by decide)
  have Xpt:=zs 38 (by decide)
  have Xpu:=zu 3 1 [1,7,11] (by decide)
  have Xpv:=zu 9 0 [8,11,13] (by decide)
  have Xpx:=zu 59 1 [58,51,27] (by decide)
  have Xpy:=zu 19 1 [17,27,51] (by decide)
  have Xpz:=zu 39 1 [38,37,55] (by decide)
  have XpA:=zu 29 1 [31,25,61] (by decide)
  have XpB:=zl 60 0 [61,62,56,52,28] (by decide)
  have XpC:=zu 15 1 [14,7,47] (by decide)
  have XpD:=zu 35 0 [34,33,3] (by decide)
  have XpE:=zb 8 2 (by decide)
  have XpG:=zu 39 1 [35,55,7] (by decide)
  have XpH:=zl 53 1 [52,55,61,37,21] (by decide)
  have XpI:=zu 6 0 [4,14,38] (by decide)
  have XpJ:=zl 25 1 [24,27,17,9,57] (by decide)
  have XpK:=zu 11 0 [9,3,27] (by decide)
  have XpM:=zl 35 1 [34,33,43,51,3] (by decide)
  have XpN:=zu 41 1 [43,33,9] (by decide)
  have XpO:=zu 7 1 [6,15,39] (by decide)
  have XpP:=zu 27 1 [31,19,11] (by decide)
  have XpR:=zl 58 0 [59,56,62,50,26] (by decide)
  have XpV:=zb 20 3 (by decide)
  have XpW:=zl 52 1 [53,54,60,36,20] (by decide)
  have XpX:=zu 3 1 [7,11,19] (by decide)
  have XpY:=zs 24 (by decide)
  have Xqa:=zb 3 1 (by decide)
  have Xqb:=zu 39 1 [38,35,7] (by decide)
  have Xqc:=zu 53 1 [55,49,37] (by decide)
  have Xqd:=zu 25 1 [27,29,9] (by decide)
  have Xqe:=zu 57 0 [59,61,49] (by decide)
  have Xqf:=zl 35 0 [34,33,39,43,3] (by decide)
  have Xqg:=zb 9 3 (by decide)
  have Xqh:=zu 21 1 [17,5,53] (by decide)
  have Xqj:=zu 54 0 [55,52,62] (by decide)
  have Xqk:=zl 6 0 [7,4,2,14,38] (by decide)
  have Xqm:=zu 61 1 [57,53,45] (by decide)
  have Xqn:=zu 51 1 [50,55,19] (by decide)
  have Xqo:=zu 3 0 [2,11,19] (by decide)
  have Xqp:=zu 7 1 [3,15,39] (by decide)
  have Xqq:=zu 28 1 [29,30,24] (by decide)
  have Xqt:=zl 37 0 [39,33,45,53,5] (by decide)
  have Xqu:=zb 23 2 (by decide)
  have Xqv:=zl 38 0 [36,34,46,54,6] (by decide)
  have Xqw:=zl 3 1 [2,1,11,19,35] (by decide)
  have Xqx:=zl 24 0 [25,28,16,8,56] (by decide)
  have Xqy:=zu 55 1 [54,51,39] (by decide)
  have Xqz:=zl 9 0 [8,11,1,25,41] (by decide)
  have XqA:=zl 29 0 [31,25,21,13,61] (by decide)
  have XqD:=zb 5 0 (by decide)
  have XqE:=zs 20 (by decide)
  have XqF:=zl 5 0 [4,1,13,21,37] (by decide)
  have XqH:=zu 35 1 [34,33,51] (by decide)
  have XqI:=zl 21 1 [20,23,29,5,53] (by decide)
  have XqJ:=zu 6 1 [7,2,38] (by decide)
  have XqK:=zl 27 0 [26,25,31,19,59] (by decide)
  have XqL:=zu 31 1 [30,29,15] (by decide)
  have XqM:=zu 17 1 [19,25,49] (by decide)
  have XqO:=zu 22 0 [20,6,54] (by decide)
  have XqS:=zu 59 0 [58,57,27] (by decide)
  have XqT:=zu 13 0 [12,5,29] (by decide)
  have XqV:=zb 0 0 (by decide)
  have XqW:=zu 37 1 [39,33,45] (by decide)
  have XqX:=zu 19 1 [18,27,3] (by decide)
  have Xrb:=zu 15 1 [14,11,7] (by decide)
  have Xrd:=zu 20 1 [28,4,52] (by decide)
  have Xre:=zu 39 1 [37,47,7] (by decide)
  have Xrf:=zu 5 1 [7,21,37] (by decide)
  have Xrg:=zu 61 0 [60,57,29] (by decide)
  have Xri:=zu 35 1 [33,43,51] (by decide)
  have Xrj:=zu 22 0 [23,20,30] (by decide)
  have Xrk:=zu 54 0 [50,62,38] (by decide)
  have Xrl:=zu 7 1 [6,5,15] (by decide)
  have Xrm:=zl 31 1 [30,29,27,15,63] (by decide)
  have Xro:=zs 18 (by decide)
  have Xrp:=zu 37 0 [36,33,5] (by decide)
  have Xrq:=zu 3 1 [2,7,19] (by decide)
  have Xrr:=zu 28 1 [24,20,60] (by decide)
  have Xrs:=zl 33 0 [32,37,41,49,1] (by decide)
  have Xru:=zb 0 3 (by decide)
  have Xrv:=zu 19 0 [18,27,3] (by decide)
  have Xrw:=zu 38 0 [36,34,54] (by decide)
  have Xrx:=zu 3 1 [1,7,19] (by decide)
  have Xry:=zu 9 0 [8,11,41] (by decide)
  have Xrz:=zu 59 1 [57,51,27] (by decide)
  have XrA:=zs 1 (by decide)
  have XrB:=zu 19 1 [17,3,51] (by decide)
  have XrC:=zu 39 1 [38,37,7] (by decide)
  have XrD:=zu 25 1 [24,17,57] (by decide)
  have XrE:=zs 43 (by decide)
  have XrF:=zu 57 0 [56,59,61] (by decide)
  have XrG:=zu 29 1 [31,21,61] (by decide)
  have XrH:=zu 35 0 [34,51,3] (by decide)
  have XrI:=zb 9 0 (by decide)
  have XrJ:=zu 21 1 [20,29,53] (by decide)
  have XrK:=zu 39 1 [47,55,7] (by decide)
  have XrL:=zl 53 1 [52,49,61,37,21] (by decide)
  have XrN:=zl 51 0 [50,49,59,35,19] (by decide)
  have XrP:=zu 41 1 [45,33,9] (by decide)
  have XrQ:=zu 54 1 [55,52,38] (by decide)
  have XrR:=zu 7 1 [5,3,15] (by decide)
  have XrS:=zu 27 1 [31,11,59] (by decide)
  have XrV:=zl 37 0 [36,39,33,53,5] (by decide)
  have XrW:=zb 22 0 (by decide)
  have XrX:=zl 38 0 [39,36,34,46,6] (by decide)
  have XrY:=zu 3 1 [7,11,35] (by decide)
  have Xsa:=zl 55 0 [53,51,63,39,23] (by decide)
  have Xsb:=zu 9 0 [11,1,41] (by decide)
  have Xsc:=zl 29 0 [28,31,25,21,13] (by decide)
  have Xse:=zu 14 1 [15,10,30] (by decide)
  have Xsf:=zb 3 2 (by decide)
  have Xsh:=zl 19 1 [18,17,23,3,51] (by decide)
  have Xsi:=zl 5 0 [4,7,1,13,21] (by decide)
  have Xsj:=zu 25 1 [27,29,57] (by decide)
  have Xsk:=zu 15 1 [7,31,47] (by decide)
  have Xsl:=zl 35 0 [34,33,43,51,3] (by decide)
  have Xsm:=zb 9 4 (by decide)
  have Xsn:=zl 1 1 [3,5,9,17,33] (by decide)
  have Xso:=zu 54 0 [55,50,22] (by decide)
  have Xsp:=zu 6 1 [7,4,14] (by decide)
  have Xsq:=zu 57 1 [61,49,41] (by decide)
  have Xss:=zu 61 1 [57,53,29] (by decide)
  have Xst:=zu 17 1 [19,21,1] (by decide)
  have Xsu:=zu 3 0 [1,19,35] (by decide)
  have Xsv:=zu 22 0 [20,18,6] (by decide)
  have Xsw:=zl 7 1 [6,5,3,15,23] (by decide)
  have Xsx:=zu 28 1 [29,30,20] (by decide)
  have Xsy:=zu 19 1 [18,17,27] (by decide)
  have Xsz:=zu 38 1 [39,36,54] (by decide)
  have XsA:=zu 53 0 [55,49,37] (by decide)
  have XsB:=zs 4 (by decide)
  have XsD:=zl 9 0 [8,13,1,25,41] (by decide)
  have XsE:=zu 29 1 [28,31,25] (by decide)
  have XsH:=zb 5 1 (by decide)
  have XsJ:=zl 20 0 [21,16,28,4,52] (by decide)
  have XsK:=zu 39 1 [37,35,55] (by decide)
  have XsL:=zl 5 0 [7,1,13,21,37] (by decide)
  have XsM:=zu 25 1 [29,17,9] (by decide)
  have XsN:=zl 47 0 [46,45,43,39,63] (by decide)
  have XsP:=zu 35 1 [33,39,43] (by decide)
  have XsQ:=zu 51 0 [50,59,35] (by decide)
  have XsR:=zb 11 3 (by decide)
  have XsT:=zl 21 1 [20,17,29,5,53] (by decide)
  have XsU:=zu 54 0 [52,62,38] (by decide)
  have XsV:=zu 6 1 [7,14,38] (by decide)
  have XsW:=zl 27 0 [26,25,19,11,59] (by decide)
  have XsX:=zl 11 1 [10,9,15,3,43] (by decide)
  have XsZ:=zb 17 3 (by decide)
  have Xta:=zl 3 0 [2,7,11,19,35] (by decide)
  have Xtb:=zu 22 0 [18,30,6] (by decide)
  have Xtc:=zl 8 0 [9,10,12,24,40] (by decide)
  have Xtd:=zu 33 0 [37,41,1] (by decide)
  have Xtg:=zu 19 1 [18,27,51] (by decide)
  have Xth:=zl 53 0 [52,49,61,37,21] (by decide)
  have Xtk:=zu 29 1 [28,25,61] (by decide)
  have Xto:=zb 5 5 (by decide)
  have Xtq:=zl 20 1 [21,22,16,4,52] (by decide)
  have Xtr:=zu 39 1 [37,55,7] (by decide)
  have Xts:=zl 5 1 [4,1,13,21,37] (by decide)
  have Xtt:=zu 57 1 [56,61,41] (by decide)
  have Xtu:=zu 47 1 [45,39,15] (by decide)
  have Xtw:=zu 51 0 [55,35,19] (by decide)
  have Xtx:=zu 7 1 [6,5,39] (by decide)
  have Xty:=zu 62 0 [60,58,54] (by decide)
  have Xtz:=zb 18 2 (by decide)
  have XtA:=zu 3 1 [2,7,35] (by decide)
  have XtB:=zl 22 0 [23,20,18,30,54] (by decide)
  have XtE:=zp true [11,19,26] [] 0 0 (by decide)
  have XtF:=zp false [57,63] [46] 0 1 (by decide)
  have XtG:=zp false [15,23,30] [] 0 0 (by decide)
  have XtH:=zp true [19,38,62] [] 0 0 (by decide)
  have XtI:=zb 57 0 (by decide)
  have XtJ:=zp true [14,26,59] [] 0 0 (by decide)
  have XtK:=zp false [23,27,51] [] 0 0 (by decide)
  have XtL:=zb 38 3 (by decide)
  have XtM:=zp false [3,23,51] [] 0 0 (by decide)
  have XtN:=zc 1 (by decide)
  have XtO:=zp false [9,15,63] [] 0 0 (by decide)
  have XtP:=zp false [17,18] [46] 0 1 (by decide)
  have XtQ:=zp false [23,57,63] [] 0 0 (by decide)
  have XtR:=zb 47 0 (by decide)
  have XtS:=zp false [15,17,63] [] 0 0 (by decide)
  have XtT:=zb 29 3 (by decide)
  have XtU:=zp false [3,18] [46] 0 1 (by decide)
  have XtV:=zp false [15,23,54] [] 0 0 (by decide)
  have XtW:=zb 35 2 (by decide)
  have XtX:=zp false [3,17,23] [] 0 0 (by decide)
  have XtY:=zp false [3,63] [46] 0 1 (by decide)
  have XtZ:=zp false [15,30] [46] 0 1 (by decide)
  have Xua:=zb 41 1 (by decide)
  have Xub:=zb 61 2 (by decide)
  have Xuc:=zp false [17,18,63] [] 0 0 (by decide)
  have Xud:=zp false [27,29,63] [] 0 0 (by decide)
  have Xue:=zb 47 4 (by decide)
  have Xuf:=zp false [18,30] [46] 0 1 (by decide)
  have Xug:=zb 31 1 (by decide)
  have Xuh:=zb 36 0 (by decide)
  have Xui:=zb 59 1 (by decide)
  have Xuj:=zp false [3,33,63] [] 0 0 (by decide)
  have Xuk:=zc 6 (by decide)
  have Xul:=zp false [6,17] [46] 0 1 (by decide)
  have Xum:=zp true [19,26,31] [] 0 0 (by decide)
  have Xun:=zp false [17,23,51] [] 0 0 (by decide)
  have Xuo:=zp true [47,61,62] [] 0 0 (by decide)
  have Xup:=zp false [6,63] [46] 0 1 (by decide)
  have Xuq:=zp true [11,14,26] [] 0 0 (by decide)
  have Xur:=zp true [26,37,62] [] 0 0 (by decide)
  have Xus:=zb 31 5 (by decide)
  have Xut:=zp true [26,59,62] [] 0 0 (by decide)
  have Xuu:=zp false [15,18] [46] 0 1 (by decide)
  have Xuv:=zb 37 3 (by decide)
  have Xuw:=zb 59 4 (by decide)
  have Xux:=zb 44 0 (by decide)
  have Xuy:=zb 62 4 (by decide)
  have Xuz:=zp false [6,23] [46] 0 1 (by decide)
  have XuA:=zp false [29,51,63] [] 0 0 (by decide)
  have XuB:=zp false [20,54] [46] 0 1 (by decide)
  have XuC:=zb 51 5 (by decide)
  have XuD:=zp false [18,27,51] [] 0 0 (by decide)
  have XuE:=zb 33 4 (by decide)
  have XuF:=zp true [11,26,59] [] 0 0 (by decide)
  have XuG:=zp false [3,54] [46] 0 1 (by decide)
  have XuH:=zp true [14,26,61] [] 0 0 (by decide)
  have XuI:=zp false [23,27,63] [] 0 0 (by decide)
  have XuJ:=zb 61 0 (by decide)
  have XuK:=zp false [9,23,63] [] 0 0 (by decide)
  have XuL:=zp false [17,23] [46] 0 1 (by decide)
  have XuM:=zp false [17,18,23] [] 0 0 (by decide)
  have XuN:=zb 47 1 (by decide)
  have XuO:=zp true [11,61,62] [] 0 0 (by decide)
  have XuP:=zp true [19,26,62] [] 0 0 (by decide)
  have XuQ:=zp true [26,47,59] [] 0 0 (by decide)
  have XuR:=zp false [6,15,18] [] 0 0 (by decide)
  have XuS:=zp false [23,51] [46] 0 1 (by decide)
  have XuT:=zp false [5,6] [46] 0 1 (by decide)
  have XuU:=zb 41 2 (by decide)
  have XuV:=zp false [3,27,63] [] 0 0 (by decide)
  have XuW:=zb 61 4 (by decide)
  have XuX:=zp false [27,30,63] [] 0 0 (by decide)
  have XuY:=zp false [6,54] [46] 0 1 (by decide)
  have XuZ:=zp false [15,18,29] [] 0 0 (by decide)
  have Xva:=zb 31 2 (by decide)
  have Xvb:=zp true [26,55,61] [] 0 0 (by decide)
  have Xvc:=zp false [15,27,29] [] 0 0 (by decide)
  have Xvd:=zp true [19,47,62] [] 0 0 (by decide)
  have Xve:=zp false [20,29,63] [] 0 0 (by decide)
  have Xvf:=zb 37 0 (by decide)
  have Xvg:=zb 59 2 (by decide)
  have Xvh:=zp false [5,18] [46] 0 1 (by decide)
  have Xvi:=zp false [15,54] [46] 0 1 (by decide)
  have Xvj:=zp false [23,33,63] [] 0 0 (by decide)
  have Xvk:=zb 62 1 (by decide)
  have Xvl:=zp false [15,18,63] [] 0 0 (by decide)
  have Xvm:=zp false [18,23,27] [] 0 0 (by decide)
  have Xvn:=zp false [53,57] [46] 0 1 (by decide)
  have Xvo:=zp true [11,26,38] [] 0 0 (by decide)
  have Xvp:=zp true [26,61,62] [] 0 0 (by decide)
  have Xvq:=zb 55 3 (by decide)
  have Xvr:=zp true [14,26,41] [] 0 0 (by decide)
  have Xvs:=zp false [15,29,30] [] 0 0 (by decide)
  have Xvt:=zb 38 0 (by decide)
  have Xvu:=zp true [11,35,47] [] 0 0 (by decide)
  have Xvv:=zp false [3,18,51] [] 0 0 (by decide)
  have Xvw:=zb 44 1 (by decide)
  have Xvx:=zp true [19,26,47] [] 0 0 (by decide)
  have Xvy:=zp false [17,63] [46] 0 1 (by decide)
  have Xvz:=zp false [33,53] [46] 0 1 (by decide)
  have XvA:=zp false [29,53,63] [] 0 0 (by decide)
  have XvB:=zp false [3,6] [46] 0 1 (by decide)
  have XvC:=zp true [11,19,41] [] 0 0 (by decide)
  have XvD:=zp true [26,41,61] [] 0 0 (by decide)
  have XvE:=zp false [3,17] [46] 0 1 (by decide)
  have XvF:=zp false [23,29] [46] 0 1 (by decide)
  have XvG:=zp false [18,29,63] [] 0 0 (by decide)
  have XvH:=zp true [11,26,61] [] 0 0 (by decide)
  have XvI:=zp false [3,15,63] [] 0 0 (by decide)
  have XvJ:=zp true [14,26,62] [] 0 0 (by decide)
  have XvK:=zb 38 5 (by decide)
  have XvL:=zp false [3,23,63] [] 0 0 (by decide)
  have XvM:=zb 61 1 (by decide)
  have XvN:=zp false [5,54] [46] 0 1 (by decide)
  have XvO:=zp false [17,18,27] [] 0 0 (by decide)
  have XvP:=zb 47 2 (by decide)
  have XvQ:=zp false [6,30] [46] 0 1 (by decide)
  have XvR:=zp false [15,18,23] [] 0 0 (by decide)
  have XvS:=zp false [51,53] [46] 0 1 (by decide)
  have XvT:=zp true [26,47,61] [] 0 0 (by decide)
  have XvU:=zp false [6,15,23] [] 0 0 (by decide)
  have XvV:=zp false [9,53] [46] 0 1 (by decide)
  have XvW:=zp false [15,23,63] [] 0 0 (by decide)
  have XvX:=zp true [19,47,55] [] 0 0 (by decide)
  have XvY:=zb 41 3 (by decide)
  have XvZ:=zp false [6,15] [46] 0 1 (by decide)
  have Xwa:=zp false [17,23,27] [] 0 0 (by decide)
  have Xwb:=zb 47 5 (by decide)
  have Xwc:=zp false [18,51] [46] 0 1 (by decide)
  have Xwd:=zp false [51,63] [46] 0 1 (by decide)
  have Xwe:=zb 31 3 (by decide)
  have Xwf:=zp false [9,63] [46] 0 1 (by decide)
  have Xwg:=zp false [15,27,30] [] 0 0 (by decide)
  have Xwh:=zp false [23,63] [46] 0 1 (by decide)
  have Xwi:=zb 37 1 (by decide)
  have Xwj:=zp false [3,17,63] [] 0 0 (by decide)
  have Xwk:=zc 8 (by decide)
  have Xwl:=zp false [27,63] [40] 1 0 (by decide)
  have Xwm:=zp true [11,47,61] [] 0 0 (by decide)
  have Xwn:=zb 62 2 (by decide)
  have Xwo:=zp false [6,18] [46] 0 1 (by decide)
  have Xwp:=zp false [15,17,23] [] 0 0 (by decide)
  have Xwq:=zp false [17,54] [46] 0 1 (by decide)
  have Xwr:=zp false [29,30,63] [] 0 0 (by decide)
  have Xws:=zb 48 4 (by decide)
  have Xwt:=zp true [11,26,41] [] 0 0 (by decide)
  have Xwu:=zc 9 (by decide)
  have Xwv:=zp true [14,26,47] [] 0 0 (by decide)
  have Xww:=zp false [15,23] [46] 0 1 (by decide)
  have Xwx:=zp false [3,18,63] [] 0 0 (by decide)
  have Xwy:=zp false [15,63] [46] 0 1 (by decide)
  have Xwz:=zp false [6,24] [46] 0 1 (by decide)
  have XwA:=zp false [18,20] [46] 0 1 (by decide)
  have XwB:=zp false [17,27,51] [] 0 0 (by decide)
  have XwC:=zp false [29,54,63] [] 0 0 (by decide)
  have XwD:=zp true [14,19,47] [] 0 0 (by decide)
  have XwE:=zp false [9,23] [46] 0 1 (by decide)
  have XwF:=zp false [15,23,27] [] 0 0 (by decide)
  have XwG:=zp false [18,23,63] [] 0 0 (by decide)
  have XwH:=zp false [54,63] [46] 0 1 (by decide)
  have XwI:=zb 29 2 (by decide)
  have XwJ:=zp true [11,19,47] [] 0 0 (by decide)
  have XwK:=zp true [26,41,62] [] 0 0 (by decide)
  have XwL:=zb 53 0 (by decide)
  have XwM:=zp false [23,30] [46] 0 1 (by decide)
  have XwN:=zp true [11,26,62] [] 0 0 (by decide)
  have XwO:=zp false [3,17,18] [] 0 0 (by decide)
  have XwP:=zp false [6,29,63] [] 0 0 (by decide)
  have XwQ:=zp false [15,29] [46] 0 1 (by decide)
  have XwR:=zp false [15,29,63] [] 0 0 (by decide)
  have XwS:=zc 7 (by decide)
  have XwT:=zp false [17,18,51] [] 0 0 (by decide)
  have XwU:=zp false [29,63] [46] 0 1 (by decide)
  have XwV:=zb 47 3 (by decide)
  have XwW:=zp true [26,37,41] [] 0 0 (by decide)
  have XwX:=zb 31 0 (by decide)
  have XwY:=zp true [26,47,62] [] 0 0 (by decide)
  have XwZ:=zp false [3,23] [46] 0 1 (by decide)
  have Xxa:=zp false [6,15,29] [] 0 0 (by decide)
  have Xxb:=zp true [19,47,59] [] 0 0 (by decide)
  have Xxc:=zp false [3,17,51] [] 0 0 (by decide)
  have Xxd:=zp false [15,33,63] [] 0 0 (by decide)
  have Xxe:=zb 41 4 (by decide)
  have Xxf:=zb 62 0 (by decide)
  have Xxg:=zp false [17,51] [46] 0 1 (by decide)
  have Xxh:=zp false [30,54] [46] 0 1 (by decide)
  have Xxi:=zb 48 0 (by decide)
  have Xxj:=zb 31 4 (by decide)
  have Xxk:=zp true [26,59,61] [] 0 0 (by decide)
  have Xxl:=zp true [14,26,37] [] 0 0 (by decide)
  have Xxm:=zp false [3,18,23] [] 0 0 (by decide)
  have Xxn:=zp false [27,63] [46] 0 1 (by decide)
  have Xxo:=zb 62 3 (by decide)
  have Xxp:=zp false [6,20] [46] 0 1 (by decide)
  have Xxq:=zp false [17,23,63] [] 0 0 (by decide)
  have Xxr:=zp false [29,33,63] [] 0 0 (by decide)
  have Xxs:=zp false [3,5] [46] 0 1 (by decide)
  have Xxt:=zp true [14,19,26] [] 0 0 (by decide)
  have Xxu:=zp false [18,63] [46] 0 1 (by decide)
  have Xxv:=zp false [18,23,51] [] 0 0 (by decide)
  have Xxw:=zp false [53,63] [46] 0 1 (by decide)
  have Xxx:=zp true [11,26,47] [] 0 0 (by decide)
  have Xxy:=zp false [3,53] [46] 0 1 (by decide)
  have Xxz:=zb 38 2 (by decide)
  have XxA:=zp false [15,57,63] [] 0 0 (by decide)
  have XxB:=zp true [19,26,59] [] 0 0 (by decide)
  have XxC:=zp false [18,23] [46] 0 1 (by decide)
  have XxD:=zp false [17,27,63] [] 0 0 (by decide)
  have XxE:=zp false [5,30,63] [] 0 0 (by decide)
  have XxF:=zp false [15,23,29] [] 0 0 (by decide)
  have XxG:=zp true [26,41,47] [] 0 0 (by decide)
  have XxH:=zu 28 1 [30,24,60] (by decide)
  have XxI:=zu 28 1 [30,24,12] (by decide)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u26 := (R u90 (zs 25 (by decide)) 90)
  have u29 := (R u93 (zs 28 (by decide)) 93)
  have u40 := (R u104 (zs 39 (by decide)) 104)
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xch:=bk113.2.2.1.1.2.1
  have Xcn:=bk49.1.2.2.2.2.2
  have Xcq:=bk113.2.2.2.1.2.1
  have Xcr:=bk109.2.1.2.1.2
  have Xcs:=bk45.2.2.2.2.2.2
  have Xcv:=bk65.1.2.1.2.1.1
  have Xcx:=bk107.2.1.2.2.1.1
  have XcE:=bk65.2.1.2.1.2.1
  have XcF:=bk45.2.1.1.2.2.2
  have XcG:=bk43.2.2.2.1.1
  have XcI:=bk113.1.1.2.2.1
  have XcM:=bk113.2.2.1.2.2.1
  have XcN:=bk43.2.1.1.2.1.2
  have XcS:=bk113.1.2.2.1.2.1
  have XcU:=bk65.2.2.1.1.1
  have XcV:=bk43.2.1.2.1.2.2
  have XcX:=bk43.2.2.1.2.1.1
  have Xdb:=bk107.2.1.2.2.1.2
  have Xdg:=bk45.1.1.2.2.1
  have Xdl:=bk109.1.2.2.2.1
  have Xdm:=bk107.2.2.2.2.1.2
  have Xdn:=bk109.1.1.1.2.1
  have Xdr:=bk107.1.2.2.2.1.2
  have Xdu:=bk45.2.1.2.1.2.1
  have Xdx:=bk113.1.2.2.2.1
  have Xdz:=bk1.1.2.1.2.2.2
  have XdD:=bk43.1.1.2.1.1
  have XdE:=bk107.2.2.1.2.1.1
  have XdF:=bk109.2.2.2.2.2.1
  have XdH:=bk113.2.1.1.1.2.1
  have XdN:=bk109.1.1.2.2.1
  have XdS:=bk109.2.1.1.1.2
  have Xea:=bk1.2.2.1.2.1.2
  have Xeb:=bk107.1.2.2.1.2.2
  have Xee:=bk109.2.1.2.2.2.2
  have Xeg:=bk107.1.1.2.1.2.2
  have Xeh:=bk113.1.2.1.2.1
  have Xej:=bk1.1.2.1.1.2.1
  have Xet:=bk113.1.1.1.2.2.2
  have Xez:=bk43.1.2.2.2.1.1
  have XeB:=bk65.2.2.2.2.2.1
  have XeC:=bk109.1.2.1.2.1
  have XeG:=bk49.1.2.1.2.1
  have XeJ:=bk113.2.2.1.1.1
  have XeK:=bk43.2.1.1.1.2.1
  have XeN:=bk45.2.2.1.1.2.1
  have XeR:=bk49.1.2.2.2.2.1
  have XeU:=bk65.2.2.1.1.2.2
  have XeV:=bk107.2.1.1.2.1.2
  have XeZ:=bk45.2.2.2.2.2.1
  have Xfb:=bk65.1.2.2.1.2.1
  have Xfd:=bk107.2.1.2.1.1
  have Xfh:=bk65.2.1.1.2.1.2
  have Xfk:=bk43.2.2.2.2.2.2
  have Xfr:=bk113.2.1.2.2.2.1
  have Xfu:=bk45.2.1.2.2.1
  have Xfw:=bk113.1.2.1.2.2.2
  have Xfx:=bk1.1.2.1.1.2.2
  have Xfz:=bk43.2.1.2.1.2.1
  have XfB:=bk43.2.2.1.1.2.1
  have XfD:=bk113.2.1.2.1.1
  have XfE:=bk65.1.2.2.2.1.1
  have XfF:=bk43.1.2.1.1.2.1
  have XfI:=bk107.2.1.1.2.2.2
  have XfQ:=bk109.2.1.1.1.1
  have XfR:=bk107.2.2.2.1.2.2
  have XfS:=bk109.1.1.1.1.2
  have XfY:=bk107.2.1.1.1.1
  have Xgb:=bk43.1.1.2.1.2.2
  have Xgd:=bk1.1.2.2.1.1
  have Xgf:=bk43.2.1.2.2.2.2
  have Xgh:=bk43.1.1.1.2.1.2
  have Xgi:=bk107.2.2.1.1.2.1
  have Xgm:=bk1.2.1.2.1.2.2
  have Xgn:=bk107.1.2.1.2.1.1
  have Xgs:=bk109.1.1.2.1.2
  have Xgx:=bk49.1.2.1.2.2.2
  have XgB:=bk49.2.2.1.1.2.2
  have XgE:=bk107.1.2.2.1.1
  have XgF:=bk109.2.2.1.1.2
  have XgG:=bk45.2.2.2.2.1.1
  have XgI:=bk107.1.1.2.2.1.1
  have XgK:=bk65.1.2.1.2.1.2
  have XgM:=bk43.2.2.1.1.1
  have XgO:=bk107.1.1.2.1.1
  have XgS:=bk65.2.1.2.1.2.2
  have XgU:=bk43.2.2.2.2.1.1
  have Xhc:=bk49.1.2.2.2.1
  have Xhd:=bk113.2.2.2.1.1
  have Xhe:=bk43.1.2.1.2.2.2
  have Xhi:=bk49.1.2.1.1.2.2
  have Xhl:=bk65.2.2.1.2.2.2
  have Xhp:=bk43.2.2.1.2.1.2
  have Xhq:=bk113.2.1.2.1.2.2
  have Xhr:=bk107.2.1.2.2.2.1
  have Xhx:=bk65.2.1.1.1.2.1
  have XhD:=bk65.1.1.1.1.2.1
  have XhF:=bk107.1.2.2.2.2.1
  have XhI:=bk45.2.1.2.2.2.1
  have XhM:=bk1.1.2.1.2.1.1
  have XhO:=bk43.2.1.2.2.1.1
  have XhP:=bk43.1.1.1.1.1
  have XhQ:=bk107.2.2.1.2.1.2
  have XhT:=bk113.2.1.1.1.2.2
  have XhU:=bk65.1.2.1.1.2.1
  have XhV:=bk107.2.1.1.2.2.1
  have Xid:=bk109.1.2.2.1.2
  have Xie:=bk107.2.2.2.1.1
  have Xij:=bk65.1.1.2.1.2.1
  have Xil:=bk107.1.2.2.2.1.1
  have Xio:=bk113.2.1.1.1.1
  have Xip:=bk1.1.2.2.1.2.2
  have Xis:=bk43.2.1.2.2.1.2
  have Xiu:=bk107.1.1.1.2.1.1
  have Xiz:=bk1.2.1.2.1.1
  have XiA:=bk107.1.2.1.2.1.2
  have XiC:=bk45.2.1.1.1.1
  have XiF:=bk113.1.1.1.2.1
  have XiM:=bk49.2.2.1.1.1
  have XiN:=bk65.1.1.2.2.2.1
  have XiQ:=bk1.2.2.1.2.1.1
  have XiT:=bk109.2.1.2.2.1
  have XiU:=bk49.2.1.2.1.2.1
  have XiW:=bk65.1.2.1.2.2.1
  have XiY:=bk107.2.1.2.1.2.2
  have Xja:=bk107.1.1.1.2.1.2
  have Xje:=bk65.2.1.1.2.2.2
  have Xjg:=bk45.1.2.1.2.2.1
  have Xjh:=bk43.2.2.2.2.1.2
  have Xjm:=bk43.1.2.2.1.2.2
  have Xjo:=bk65.2.2.2.2.1.2
  have Xjp:=bk109.2.1.2.1.1
  have Xjt:=bk113.2.2.1.2.1
  have Xju:=bk1.1.1.2.1.2.2
  have Xjv:=bk113.2.2.1.2.2.2
  have Xjw:=bk43.1.2.1.2.2.1
  have Xjy:=bk45.2.2.1.1.2.2
  have XjB:=bk113.1.2.2.1.1
  have XjD:=bk65.2.2.2.1.1
  have XjF:=bk43.2.2.1.1.2.2
  have XjG:=bk109.2.2.2.1.2.2
  have XjI:=bk113.2.1.2.2.1
  have XjJ:=bk65.1.2.2.1.1
  have XjL:=bk107.2.1.2.2.2.2
  have XjS:=bk109.1.2.2.2.2.1
  have XjT:=bk107.2.2.2.2.1.1
  have XjU:=bk113.1.2.1.1.1
  have XjY:=bk65.1.1.1.2.1
  have Xkc:=bk113.1.2.2.2.2.1
  have Xkf:=bk43.2.1.2.1.1
  have Xkh:=bk43.1.1.1.1.2.1
  have Xki:=bk107.2.2.1.1.2.2
  have Xkj:=bk109.2.2.2.2.2.2
  have Xkk:=bk113.2.1.1.2.2.2
  have Xkl:=bk107.1.2.1.1.2.1
  have Xkm:=bk107.2.2.1.1.1
  have Xko:=bk109.1.1.2.1.1
  have Xkt:=bk109.2.1.1.2.2.2
  have Xku:=bk107.2.2.2.2.2.2
  have XkD:=bk65.1.1.2.1.2.2
  have XkF:=bk109.2.2.1.1.1
  have XkJ:=bk43.2.1.1.2.2.2
  have XkL:=bk107.1.1.1.1.1
  have XkO:=bk45.1.2.2.1.2.2
  have XkU:=bk43.2.1.1.1.1
  have XkW:=bk109.1.2.1.2.2.1
  have XkZ:=bk49.1.2.1.2.2.1
  have Xlc:=bk107.1.2.1.2.2.2
  have Xle:=bk109.2.1.2.2.2.1
  have Xlh:=bk107.2.1.2.1.2.1
  have Xlm:=bk65.2.1.2.1.1
  have Xlp:=bk45.1.2.1.2.1
  have Xlq:=bk43.2.2.2.1.2.2
  have Xlt:=bk113.1.1.2.1.2.2
  have XlC:=bk49.1.2.2.1.2.1
  have XlE:=bk113.2.2.1.1.2.2
  have XlF:=bk1.1.1.1.1.2.1
  have XlI:=bk43.2.1.1.1.2.2
  have XlL:=bk65.1.1.2.2.2.2
  have XlN:=bk65.2.2.1.2.1.2
  have XlO:=bk107.1.2.1.2.2.1
  have XlR:=bk49.2.1.1.2.1
  have XlW:=bk65.2.1.1.1.1
  have Xme:=bk1.1.1.2.2.2.1
  have Xmh:=bk45.2.1.2.2.2.2
  have Xmj:=bk1.1.2.1.2.1.2
  have Xmo:=bk109.2.2.2.1.2.1
  have Xmq:=bk113.2.1.2.1.2.1
  have Xms:=bk65.1.2.2.1.2.2
  have Xmv:=bk49.1.1.1.2.2.1
  have Xmz:=bk65.2.1.2.2.1.1
  have XmA:=bk113.1.1.2.2.2.2
  have XmF:=bk65.1.1.1.1.1
  have XmL:=bk43.2.1.2.2.2.1
  have XmO:=bk107.1.2.1.1.2.2
  have XmS:=bk49.1.1.2.2.2.1
  have XmU:=bk1.2.2.2.2.2.1
  have XmZ:=bk65.1.1.1.2.2.2
  have Xnh:=bk43.2.1.1.2.2.1
  have Xnj:=bk107.1.1.1.1.2.1
  have Xnk:=bk1.2.1.1.1.1
  have Xnn:=bk1.2.1.1.2.1.2
  have Xno:=bk45.1.2.2.1.2.1
  have Xnq:=bk49.2.2.1.2.2.2
  have Xnr:=bk1.1.1.1.2.1
  have Xnu:=bk65.1.2.1.1.1
  have Xnz:=bk49.2.1.1.1.2.1
  have XnM:=bk45.1.1.1.1.1
  have XnN:=bk113.1.1.2.1.2.1
  have XnZ:=bk43.1.1.1.2.1.1
  have Xoa:=bk109.2.2.2.1.1
  have Xof:=bk49.1.1.2.1.2.1
  have Xoi:=bk45.1.1.2.2.2.1
  have Xol:=bk65.2.1.2.2.1.2
  have Xom:=bk113.1.1.2.2.2.1
  have Xop:=bk65.1.1.1.1.2.2
  have Xov:=bk45.2.1.2.1.1
  have Xow:=bk113.1.2.2.1.2.2
  have Xoz:=bk1.1.2.2.2.1.2
  have XoD:=bk45.1.2.2.2.1
  have XoK:=bk1.2.2.2.2.1.2
  have XoM:=bk109.1.2.1.2.2.2
  have XoO:=bk65.1.1.2.1.1
  have XoR:=bk1.2.2.1.1.2.2
  have XoT:=bk49.2.2.2.1.2.2
  have Xpb:=bk65.1.2.2.2.1.2
  have Xpf:=bk45.1.2.1.2.2.2
  have Xpg:=bk113.1.1.1.1.2.2
  have Xpk:=bk43.1.2.2.1.2.1
  have Xpl:=bk65.2.2.2.2.2.2
  have Xpn:=bk109.1.2.1.1.2
  have Xps:=bk1.1.1.2.1.2.1
  have Xpw:=bk45.2.2.1.1.1
  have XpF:=bk65.1.2.1.2.2.2
  have XpL:=bk49.1.1.1.1.2.2
  have XpQ:=bk109.1.2.2.2.2.2
  have XpS:=bk45.1.1.1.2.1
  have XpT:=bk1.2.1.2.2.1.1
  have XpU:=bk113.1.1.2.1.1
  have XpZ:=bk113.1.2.1.2.2.1
  have Xqi:=bk43.1.2.1.2.1.2
  have Xql:=bk49.1.1.2.1.2.2
  have Xqr:=bk65.2.1.2.2.2.1
  have Xqs:=bk113.1.2.1.1.2.2
  have XqB:=bk45.2.2.1.2.1
  have XqC:=bk43.1.1.2.2.2.2
  have XqG:=bk1.1.2.2.2.2.1
  have XqN:=bk109.1.1.2.2.2.2
  have XqP:=bk43.1.2.2.2.1.2
  have XqQ:=bk1.2.2.2.2.1.1
  have XqR:=bk109.1.2.2.1.1
  have XqU:=bk49.1.2.2.1.1
  have XqY:=bk107.2.1.1.1.2.1
  have XqZ:=bk49.2.2.2.1.1
  have Xra:=bk45.2.2.2.1.2.2
  have Xrc:=bk107.1.1.2.2.2.1
  have Xrh:=bk65.1.2.2.2.2.1
  have Xrn:=bk113.1.1.1.1.2.1
  have Xrt:=bk49.1.2.2.1.2.2
  have XrM:=bk49.1.1.1.2.1
  have XrO:=bk65.2.1.1.1.2.2
  have XrT:=bk45.1.1.1.1.2.2
  have XrU:=bk1.2.1.2.2.2.1
  have XrZ:=bk107.1.2.2.2.2.2
  have Xsd:=bk45.2.1.2.1.2.2
  have Xsg:=bk1.1.2.2.1.2.1
  have Xsr:=bk49.1.1.2.2.2.2
  have XsC:=bk107.1.2.2.1.2.1
  have XsF:=bk43.1.1.2.2.2.1
  have XsG:=bk113.1.2.2.2.2.2
  have XsI:=bk1.1.2.2.2.1.1
  have XsO:=bk1.1.2.2.2.2.2
  have XsS:=bk1.2.1.1.2.1.1
  have XsY:=bk113.1.1.1.2.2.1
  have Xte:=bk49.2.1.2.2.2.2
  have Xtf:=bk65.1.1.2.2.1.2
  have Xti:=bk1.2.2.1.2.2.1
  have Xtj:=bk49.2.2.2.2.1
  have Xtl:=bk45.2.2.2.1.2.1
  have Xtm:=bk107.1.2.1.1.1
  have Xtn:=bk49.2.1.1.2.2.2
  have Xtp:=bk65.1.2.1.1.2.2
  have Xtv:=bk65.1.2.2.2.2.2
  have XtC:=bk43.1.2.2.1.1
  have XtD:=bk65.2.2.2.1.2.1
  by_cases h72 : (∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1)
  · have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
    have good : Claims4 f s34443 := ⟨⟨⟨⟨⟨⟨XlF,(zb 27 2 (by decide)),XlF,XlF⟩,⟨Xaa,(R (R XtE u27 27) u91 91),Xaa,Xaa⟩,⟨XlG,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u27 27) u91 91),XlG,XlG⟩,⟨Xch,(R (R XtF u64 64) u128 128),Xch,Xch⟩⟩,⟨⟨Xci,(zb 51 4 (by decide)),Xci,Xci⟩,⟨(R u23 XlH 23),(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),(R u23 XlH 23),(R u23 XlH 23)⟩,⟨XlI,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),XlI,XlI⟩,⟨XlJ,(R (R (zp false [5,33,63] [] 0 0 (by decide)) u64 64) u128 128),XlJ,XlJ⟩⟩,⟨⟨Xcj,(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),Xcj,Xcj⟩,⟨(R u93 Xab 93),(zp true [14,19,59] [] 0 0 (by decide)),(R u93 Xab 93),(R u93 Xab 93)⟩,⟨XlK,(zp false [9,27] [40] 1 0 (by decide)),XlK,XlK⟩,⟨(R Xck u64 64),(R (R XtG u16 16) u88 88),(R Xck u64 64),(R Xck u64 64)⟩⟩,⟨⟨(R Xcl u16 16),(R (R (zp true [26,62] [16] 1 0 (by decide)) u27 27) u91 91),(R Xcl u16 16),(R Xcl u16 16)⟩,⟨Xcm,XtH,Xcm,Xcm⟩,⟨Xcn,(R (zp false [23,27] [40] 1 0 (by decide)) u88 88),Xcn,Xcn⟩,⟨Xco,(zp false [18,27,30] [] 0 0 (by decide)),Xco,Xco⟩⟩⟩,⟨⟨⟨XlL,(zb 33 3 (by decide)),XlL,XlL⟩,⟨Xac,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u27 27) u91 91),Xac,Xac⟩,⟨(R u104 XlM 104),(zp true [31,35,55] [] 0 0 (by decide)),(R u104 XlM 104),(R u104 XlM 104)⟩,⟨Xcp,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Xcp,Xcp⟩⟩,⟨⟨XlN,XtI,XlN,XlN⟩,⟨(R u90 Xad 90),(R (R (R (zp true [13,26,55] [] 0 0 (by decide)) u27 27) u78 78) u91 91),(R u90 Xad 90),(R u90 Xad 90)⟩,⟨XlO,(zp false [3,54] [40] 1 0 (by decide)),XlO,XlO⟩,⟨Xcq,(R (zp false [6,23,33] [] 0 0 (by decide)) u88 88),Xcq,Xcq⟩⟩,⟨⟨XlP,(zp true [14,41] [16] 1 0 (by decide)),XlP,XlP⟩,⟨(R u93 XlQ 93),(R (R XtJ u27 27) u91 91),(R u93 XlQ 93),(R u93 XlQ 93)⟩,⟨Xcr,(R (zp false [15,27] [40] 1 0 (by decide)) u16 16),Xcr,Xcr⟩,⟨Xcs,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),Xcs,Xcs⟩⟩,⟨⟨Xct,(zp true [31,61] [32] 0 1 (by decide)),Xct,Xct⟩,⟨Xcu,(R (R (R (zp true [21,26,38] [] 0 0 (by decide)) u22 22) u27 27) u91 91),Xcu,Xcu⟩,⟨XlR,(zp false [24,53] [40] 1 0 (by decide)),XlR,XlR⟩,⟨XlS,(R XtK u88 88),XlS,XlS⟩⟩⟩,⟨⟨⟨Xcv,XtL,Xcv,Xcv⟩,⟨XlT,(zp true [11,35,62] [] 0 0 (by decide)),XlT,XlT⟩,⟨(R u104 Xcw 104),(zp true [31,41,62] [] 0 0 (by decide)),(R u104 Xcw 104),(R u104 Xcw 104)⟩,⟨XlU,(R XtM u88 88),XlU,XlU⟩⟩,⟨⟨XlV,XtN,XlV,XlV⟩,⟨(R u90 Xae 90),(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),(R u90 Xae 90),(R u90 Xae 90)⟩,⟨Xcx,(zp false [5,53] [40] 1 0 (by decide)),Xcx,Xcx⟩,⟨(R u90 Xcy 90),(R (R (R XtO u16 16) u64 64) u128 128),(R u90 Xcy 90),(R u90 Xcy 90)⟩⟩,⟨⟨Xcz,(R (zp true [21,59] [32] 0 0 (by decide)) u22 22),Xcz,Xcz⟩,⟨Xaf,(zp true [14,47,55] [] 0 0 (by decide)),Xaf,Xaf⟩,⟨(R u104 XcA 104),XtP,(R u104 XcA 104),(R u104 XcA 104)⟩,⟨(R XcB u64 64),(zp false [17,18,20] [] 0 0 (by decide)),(R XcB u64 64),(R XcB u64 64)⟩⟩,⟨⟨(R u113 XlW 113),(zp true [41,61] [16] 1 0 (by decide)),(R u113 XlW 113),(R u113 XlW 113)⟩,⟨(R u104 XcC 104),(R (zp true [21,47,55] [] 0 0 (by decide)) u22 22),(R u104 XcC 104),(R u104 XcC 104)⟩,⟨XcD,(zp false [29,54] [40] 1 0 (by decide)),XcD,XcD⟩,⟨XlX,(R (R (R XtQ u64 64) u88 88) u128 128),XlX,XlX⟩⟩⟩,⟨⟨⟨XcE,XtR,XcE,XcE⟩,⟨(R u23 Xag 23),(zp true [11,59,62] [] 0 0 (by decide)),(R u23 Xag 23),(R u23 Xag 23)⟩,⟨XlY,(zp true [41,47,59] [] 0 0 (by decide)),XlY,XlY⟩,⟨(R u23 XlZ 23),(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),(R u23 XlZ 23),(R u23 XlZ 23)⟩⟩,⟨⟨(R u72 Xma 72),(R (R (zp true [11,26] [32] 0 0 (by decide)) u27 27) u91 91),(R u72 Xma 72),(R u72 Xma 72)⟩,⟨(R u90 Xah 90),(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),(R u90 Xah 90),(R u90 Xah 90)⟩,⟨XcF,(zp false [6,29] [40] 1 0 (by decide)),XcF,XcF⟩,⟨XcG,(R (R (R XtS u16 16) u64 64) u128 128),XcG,XcG⟩⟩,⟨⟨XcH,(R (R (zp true [26,47] [16] 1 0 (by decide)) u27 27) u91 91),XcH,XcH⟩,⟨(R (R Xmb u88 88) u128 128),(R (R (zp true [19,26,61] [] 0 0 (by decide)) u27 27) u91 91),(R (R Xmb u88 88) u128 128),(R (R Xmb u88 88) u128 128)⟩,⟨XcI,(zp false [18,24] [40] 1 0 (by decide)),XcI,XcI⟩,⟨(R XcJ u64 64),(R (R (zp false [17,29,63] [] 0 0 (by decide)) u64 64) u128 128),(R XcJ u64 64),(R XcJ u64 64)⟩⟩,⟨⟨Xmc,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Xmc,Xmc⟩,⟨XcK,(R (R (zp true [26,35,59] [] 0 0 (by decide)) u27 27) u91 91),XcK,XcK⟩,⟨XcL,(R (R (zp false [33,63] [40] 1 0 (by decide)) u64 64) u128 128),XcL,XcL⟩,⟨Xmd,(R (R (zp false [30,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xmd,Xmd⟩⟩⟩⟩,⟨⟨⟨⟨Xme,XtT,Xme,Xme⟩,⟨Xai,(zp true [11,19,59] [] 0 0 (by decide)),Xai,Xai⟩,⟨Xmf,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u27 27) u91 91),Xmf,Xmf⟩,⟨XcM,(zp false [3,6,17] [] 0 0 (by decide)),XcM,XcM⟩⟩,⟨⟨(R u72 Xmg 72),(zb 53 1 (by decide)),(R u72 Xmg 72),(R u72 Xmg 72)⟩,⟨Xaj,(R (zp true [13,19,61] [] 0 0 (by decide)) u78 78),Xaj,Xaj⟩,⟨XcN,XtU,XcN,XcN⟩,⟨(R XcO u64 64),(R (R (zp false [6,9,63] [] 0 0 (by decide)) u64 64) u128 128),(R XcO u64 64),(R XcO u64 64)⟩⟩,⟨⟨XcP,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),XcP,XcP⟩,⟨(R u93 Xak 93),(R (zp true [14,21,41] [] 0 0 (by decide)) u22 22),(R u93 Xak 93),(R u93 Xak 93)⟩,⟨Xmh,(zp false [9,51] [40] 1 0 (by decide)),Xmh,Xmh⟩,⟨Xmi,(R (R XtV u16 16) u88 88),Xmi,Xmi⟩⟩,⟨⟨(R XcQ u16 16),(zp true [31,35] [32] 0 1 (by decide)),(R XcQ u16 16),(R XcQ u16 16)⟩,⟨XcR,(zp true [19,41,61] [] 0 0 (by decide)),XcR,XcR⟩,⟨XcS,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),XcS,XcS⟩,⟨Xal,(R (R (zp false [18,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xal,Xal⟩⟩⟩,⟨⟨⟨Xmj,XtW,Xmj,Xmj⟩,⟨Xmk,(zp true [11,31,35] [] 0 0 (by decide)),Xmk,Xmk⟩,⟨(R u104 XcT 104),(zp true [31,37,47] [] 0 0 (by decide)),(R u104 XcT 104),(R u104 XcT 104)⟩,⟨Xml,(R XtX u88 88),Xml,Xml⟩⟩,⟨⟨XcU,(zb 58 1 (by decide)),XcU,XcU⟩,⟨(R u90 Xam 90),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R u90 Xam 90),(R u90 Xam 90)⟩,⟨XcV,(R (R XtY u64 64) u128 128),XcV,XcV⟩,⟨Xmm,(R (R (zp false [6,30,63] [] 0 0 (by decide)) u64 64) u128 128),Xmm,Xmm⟩⟩,⟨⟨XcW,(R (R (zp true [19,26] [32] 0 1 (by decide)) u27 27) u91 91),XcW,XcW⟩,⟨(R u90 Xmn 90),(zp true [14,31,37] [] 0 0 (by decide)),(R u90 Xmn 90),(R u90 Xmn 90)⟩,⟨(R u45 XcX 45),(R XtZ u16 16),(R u45 XcX 45),(R u45 XcX 45)⟩,⟨Xmo,(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),Xmo,Xmo⟩⟩,⟨⟨(R u72 Xmp 72),(zp true [35,41] [32] 0 1 (by decide)),(R u72 Xmp 72),(R u72 Xmp 72)⟩,⟨XcY,(R (R (R (zp true [21,26,59] [] 0 0 (by decide)) u22 22) u27 27) u91 91),XcY,XcY⟩,⟨Xmq,(zp false [27,30] [40] 1 0 (by decide)),Xmq,Xmq⟩,⟨Xmr,(R (R (R (zp false [23,29,63] [] 0 0 (by decide)) u64 64) u88 88) u128 128),Xmr,Xmr⟩⟩⟩,⟨⟨⟨Xms,Xua,Xms,Xms⟩,⟨Xan,(zp true [11,38,59] [] 0 0 (by decide)),Xan,Xan⟩,⟨(R u104 XcZ 104),(zp true [35,37,41] [] 0 0 (by decide)),(R u104 XcZ 104),(R u104 XcZ 104)⟩,⟨Xmt,(zp false [3,27,51] [] 0 0 (by decide)),Xmt,Xmt⟩⟩,⟨⟨Xda,Xub,Xda,Xda⟩,⟨(R u90 Xao 90),(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),(R u90 Xao 90),(R u90 Xao 90)⟩,⟨Xdb,(R (R (zp false [5,63] [46] 0 1 (by decide)) u64 64) u128 128),Xdb,Xdb⟩,⟨Xdc,(zp false [9,33,57] [] 0 0 (by decide)),Xdc,Xdc⟩⟩,⟨⟨(R Xdd u16 16),(R (R (zp true [26,31] [32] 0 1 (by decide)) u27 27) u91 91),(R Xdd u16 16),(R Xdd u16 16)⟩,⟨(R Xmu u16 16),(zp true [14,59,61] [] 0 0 (by decide)),(R Xmu u16 16),(R Xmu u16 16)⟩,⟨Xmv,(zp false [17,30] [40] 1 0 (by decide)),Xmv,Xmv⟩,⟨(R Xde u64 64),(R (R Xuc u64 64) u128 128),(R Xde u64 64),(R Xde u64 64)⟩⟩,⟨⟨(R Xdf u22 22),(zp true [47,61] [32] 0 1 (by decide)),(R Xdf u22 22),(R Xdf u22 22)⟩,⟨Xdg,(R (R (zp true [26,31,38] [] 0 0 (by decide)) u27 27) u91 91),Xdg,Xdg⟩,⟨Xdh,(zp false [30,33] [40] 1 0 (by decide)),Xdh,Xdh⟩,⟨Xmw,(R (R Xud u64 64) u128 128),Xmw,Xmw⟩⟩⟩,⟨⟨⟨Xdi,Xue,Xdi,Xdi⟩,⟨(R u23 Xap 23),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R u23 Xap 23),(R u23 Xap 23)⟩,⟨Xdj,(zp true [41,61,62] [] 0 0 (by decide)),Xdj,Xdj⟩,⟨Xdk,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),Xdk,Xdk⟩⟩,⟨⟨(R u104 (R u72 Xmx 72) 104),(zp true [11,37] [32] 0 1 (by decide)),(R u104 (R u72 Xmx 72) 104),(R u104 (R u72 Xmx 72) 104)⟩,⟨Xmy,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Xmy,Xmy⟩,⟨Xdl,(zp false [6,54] [40] 1 0 (by decide)),Xdl,Xdl⟩,⟨Xdm,(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),Xdm,Xdm⟩⟩,⟨⟨Xdn,(R (R (zp true [26,55] [16] 1 0 (by decide)) u27 27) u91 91),Xdn,Xdn⟩,⟨(R u113 Xmz 113),(zp true [19,31,38] [] 0 0 (by decide)),(R u113 Xmz 113),(R u113 Xmz 113)⟩,⟨XmA,Xuf,XmA,XmA⟩,⟨XmB,(R (R (zp false [17,33,63] [] 0 0 (by decide)) u64 64) u128 128),XmB,XmB⟩⟩,⟨⟨(R XmC u91 91),(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),(R XmC u91 91),(R XmC u91 91)⟩,⟨(R XmD u40 40),(R (R (zp true [26,37,47] [] 0 0 (by decide)) u27 27) u91 91),(R XmD u40 40),(R XmD u40 40)⟩,⟨Xdo,(zp false [51,57] [40] 1 0 (by decide)),Xdo,Xdo⟩,⟨XmE,(R (R (zp false [33,54,63] [] 0 0 (by decide)) u64 64) u128 128),XmE,XmE⟩⟩⟩⟩,⟨⟨⟨⟨XmF,Xug,XmF,XmF⟩,⟨Xaq,(R (zp true [11,21,55] [] 0 0 (by decide)) u22 22),Xaq,Xaq⟩,⟨(R Xdp u40 40),(R (R (zp true [26,55,59] [] 0 0 (by decide)) u27 27) u91 91),(R Xdp u40 40),(R Xdp u40 40)⟩,⟨Xdq,(R (R (zp false [3,9,63] [] 0 0 (by decide)) u64 64) u128 128),Xdq,Xdq⟩⟩,⟨⟨(R u72 XmG 72),(zb 53 5 (by decide)),(R u72 XmG 72),(R u72 XmG 72)⟩,⟨(R (R (R XmH u26 26) u27 27) u29 29),(R (R (zp true [13,21,55] [] 0 0 (by decide)) u22 22) u78 78),(R (R (R XmH u26 26) u27 27) u29 29),(R (R (R XmH u26 26) u27 27) u29 29)⟩,⟨Xdr,(zp false [3,24] [40] 1 0 (by decide)),Xdr,Xdr⟩,⟨Xds,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),Xds,Xds⟩⟩,⟨⟨Xdt,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Xdt,Xdt⟩,⟨(R (R (R Xar u22 22) u26 26) u29 29),(R (zp true [14,21,61] [] 0 0 (by decide)) u22 22),(R (R (R Xar u22 22) u26 26) u29 29),(R (R (R Xar u22 22) u26 26) u29 29)⟩,⟨Xdu,(zp false [9,57] [40] 1 0 (by decide)),Xdu,Xdu⟩,⟨(R Xdv u128 128),(R (R (R (zp false [15,24,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R Xdv u128 128),(R Xdv u128 128)⟩⟩,⟨⟨XmI,(zp true [31,38] [32] 0 0 (by decide)),XmI,XmI⟩,⟨Xdw,(zp true [19,47,61] [] 0 0 (by decide)),Xdw,Xdw⟩,⟨Xdx,(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),Xdx,Xdx⟩,⟨Xdy,(zp false [20,29,54] [] 0 0 (by decide)),Xdy,Xdy⟩⟩⟩,⟨⟨⟨Xdz,Xuh,Xdz,Xdz⟩,⟨(R XmJ u88 88),(zp true [11,31,47] [] 0 0 (by decide)),(R XmJ u88 88),(R XmJ u88 88)⟩,⟨(R u104 (R u72 XmK 72) 104),(zp true [31,38,41] [] 0 0 (by decide)),(R u104 (R u72 XmK 72) 104),(R u104 (R u72 XmK 72) 104)⟩,⟨XdA,(zp false [3,17,54] [] 0 0 (by decide)),XdA,XdA⟩⟩,⟨⟨(R (R XdB u8 8) u22 22),Xui,(R (R XdB u8 8) u22 22),(R (R XdB u8 8) u22 22)⟩,⟨(R u90 Xas 90),(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),(R u90 Xas 90),(R u90 Xas 90)⟩,⟨XmL,(zp false [5,18] [40] 1 0 (by decide)),XmL,XmL⟩,⟨XdC,(R (R (zp false [6,51,63] [] 0 0 (by decide)) u64 64) u128 128),XdC,XdC⟩⟩,⟨⟨XdD,(zp true [19,47] [32] 0 1 (by decide)),XdD,XdD⟩,⟨Xat,(zp true [14,31,55] [] 0 0 (by decide)),Xat,Xat⟩,⟨(R u109 XdE 109),(R (zp false [15,54] [40] 1 0 (by decide)) u16 16),(R u109 XdE 109),(R u109 XdE 109)⟩,⟨XdF,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),XdF,XdF⟩⟩,⟨⟨(R XdG u78 78),(zp true [35,62] [32] 0 1 (by decide)),(R XdG u78 78),(R XdG u78 78)⟩,⟨(R XmM u40 40),(R (zp true [21,35,59] [] 0 0 (by decide)) u22 22),(R XmM u40 40),(R XmM u40 40)⟩,⟨XdH,(zp false [27,54] [40] 1 0 (by decide)),XdH,XdH⟩,⟨XdI,(R (zp false [23,33,57] [] 0 0 (by decide)) u88 88),XdI,XdI⟩⟩⟩,⟨⟨⟨XmN,(zb 41 5 (by decide)),XmN,XmN⟩,⟨(R Xau u88 88),(zp true [11,47,55] [] 0 0 (by decide)),(R Xau u88 88),(R Xau u88 88)⟩,⟨(R u109 XmO 109),(zp true [37,47,61] [] 0 0 (by decide)),(R u109 XmO 109),(R u109 XmO 109)⟩,⟨XdJ,(R (R Xuj u64 64) u128 128),XdJ,XdJ⟩⟩,⟨⟨(R u72 XmP 72),Xuk,(R u72 XmP 72),(R u72 XmP 72)⟩,⟨Xav,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Xav,Xav⟩,⟨XmQ,Xul,XmQ,XmQ⟩,⟨(R u90 XdK 90),(R (R (zp false [9,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R u90 XdK 90),(R u90 XdK 90)⟩⟩,⟨⟨XmR,(R (R (zp true [26,37] [16] 1 0 (by decide)) u27 27) u91 91),XmR,XmR⟩,⟨(R (R Xaw u16 16) u64 64),(R (R Xum u27 27) u91 91),(R (R Xaw u16 16) u64 64),(R (R Xaw u16 16) u64 64)⟩,⟨XmS,(zp false [17,53] [40] 1 0 (by decide)),XmS,XmS⟩,⟨(R XdL u128 128),(R Xun u88 88),(R XdL u128 128),(R XdL u128 128)⟩⟩,⟨⟨XdM,(zp true [61,62] [32] 0 1 (by decide)),XdM,XdM⟩,⟨XdN,(R (R (zp true [26,31,59] [] 0 0 (by decide)) u27 27) u91 91),XdN,XdN⟩,⟨XdO,(zp false [30,57] [40] 1 0 (by decide)),XdO,XdO⟩,⟨XdP,(zp false [29,30,33] [] 0 0 (by decide)),XdP,XdP⟩⟩⟩,⟨⟨⟨XdQ,(zb 48 1 (by decide)),XdQ,XdQ⟩,⟨(R u23 Xax 23),(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),(R u23 Xax 23),(R u23 Xax 23)⟩,⟨XdR,Xuo,XdR,XdR⟩,⟨XmT,(zp false [5,17,54] [] 0 0 (by decide)),XmT,XmT⟩⟩,⟨⟨XmU,(zp true [11,62] [32] 0 1 (by decide)),XmU,XmU⟩,⟨(R u93 XmV 93),(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),(R u93 XmV 93),(R u93 XmV 93)⟩,⟨XdS,(R (R Xup u64 64) u128 128),XdS,XdS⟩,⟨(R XdT u91 91),(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),(R XdT u91 91),(R XdT u91 91)⟩⟩,⟨⟨(R u109 (R u93 XdU 93) 109),(R (R (zp true [26,59] [16] 1 0 (by decide)) u27 27) u91 91),(R u109 (R u93 XdU 93) 109),(R u109 (R u93 XdU 93) 109)⟩,⟨XdV,(zp true [19,31,61] [] 0 0 (by decide)),XdV,XdV⟩,⟨XmW,(zp false [18,54] [40] 1 0 (by decide)),XmW,XmW⟩,⟨(R XdW u128 128),(zp false [18,20,57] [] 0 0 (by decide)),(R XdW u128 128),(R XdW u128 128)⟩⟩,⟨⟨XdX,(R (R Xuq u27 27) u91 91),XdX,XdX⟩,⟨(R u104 XdY 104),(R (R Xur u27 27) u91 91),(R u104 XdY 104),(R u104 XdY 104)⟩,⟨XmX,(zp false [53,57] [40] 1 0 (by decide)),XmX,XmX⟩,⟨XmY,(R (R (zp false [53,54,63] [] 0 0 (by decide)) u64 64) u128 128),XmY,XmY⟩⟩⟩⟩,⟨⟨⟨⟨XmZ,Xus,XmZ,XmZ⟩,⟨Xna,(R (R (zp true [11,26,37] [] 0 0 (by decide)) u27 27) u91 91),Xna,Xna⟩,⟨(R u104 Xnb 104),(R (R Xut u27 27) u91 91),(R u104 Xnb 104),(R u104 Xnb 104)⟩,⟨XdZ,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),XdZ,XdZ⟩⟩,⟨⟨Xea,(zb 55 2 (by decide)),Xea,Xea⟩,⟨(R u93 (R u90 Xay 90) 93),(R (R (R (zp true [13,26,37] [] 0 0 (by decide)) u27 27) u78 78) u91 91),(R u93 (R u90 Xay 90) 93),(R u93 (R u90 Xay 90) 93)⟩,⟨Xeb,(zp false [3,51] [40] 1 0 (by decide)),Xeb,Xeb⟩,⟨(R (R Xec u88 88) u128 128),(zp false [6,18,29] [] 0 0 (by decide)),(R (R Xec u88 88) u128 128),(R (R Xec u88 88) u128 128)⟩⟩,⟨⟨(R u90 Xed 90),(R (R (zp true [14,26] [32] 0 0 (by decide)) u27 27) u91 91),(R u90 Xed 90),(R u90 Xed 90)⟩,⟨(R u93 Xnc 93),(R (R (zp true [14,26,38] [] 0 0 (by decide)) u27 27) u91 91),(R u93 Xnc 93),(R u93 Xnc 93)⟩,⟨Xee,(R Xuu u16 16),Xee,Xee⟩,⟨Xef,(R (R (R (zp false [15,27,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xef,Xef⟩⟩,⟨⟨Xnd,(zp true [31,55] [16] 1 0 (by decide)),Xnd,Xnd⟩,⟨Xeg,(zp true [19,59,61] [] 0 0 (by decide)),Xeg,Xeg⟩,⟨Xeh,(zp false [24,29] [40] 1 0 (by decide)),Xeh,Xeh⟩,⟨Xei,(R (R (zp false [20,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xei,Xei⟩⟩⟩,⟨⟨⟨Xej,Xuv,Xej,Xej⟩,⟨(R u93 Xaz 93),(zp true [11,35,41] [] 0 0 (by decide)),(R u93 Xaz 93),(R u93 Xaz 93)⟩,⟨(R u104 (R u72 Xne 72) 104),(zp true [31,38,62] [] 0 0 (by decide)),(R u104 (R u72 Xne 72) 104),(R u104 (R u72 Xne 72) 104)⟩,⟨Xek,(zp false [3,18,27] [] 0 0 (by decide)),Xek,Xek⟩⟩,⟨⟨(R u72 Xnf 72),Xuw,(R u72 Xnf 72),(R u72 Xnf 72)⟩,⟨(R u90 Xng 90),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R u90 Xng 90),(R u90 Xng 90)⟩,⟨Xnh,(zp false [5,27] [40] 1 0 (by decide)),Xnh,Xnh⟩,⟨(R Xni u26 26),(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u88 88),(R Xni u26 26),(R Xni u26 26)⟩⟩,⟨⟨Xnj,(R (R (R (zp true [21,26] [16] 1 0 (by decide)) u22 22) u27 27) u91 91),Xnj,Xnj⟩,⟨XaA,(zp true [14,37,47] [] 0 0 (by decide)),XaA,XaA⟩,⟨(R (R Xel u16 16) u64 64),(R (R (R (zp false [15,63] [40] 0 0 (by decide)) u16 16) u64 64) u128 128),(R (R Xel u16 16) u64 64),(R (R Xel u16 16) u64 64)⟩,⟨Xem,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),Xem,Xem⟩⟩,⟨⟨(R u49 Xnk 49),(zp true [37,62] [32] 0 1 (by decide)),(R u49 Xnk 49),(R u49 Xnk 49)⟩,⟨(R u104 Xen 104),(R (zp true [21,38,55] [] 0 0 (by decide)) u22 22),(R u104 Xen 104),(R u104 Xen 104)⟩,⟨Xnl,(zp false [29,30] [40] 1 0 (by decide)),Xnl,Xnl⟩,⟨Xnm,(R (R (R (zp false [23,51,63] [] 0 0 (by decide)) u64 64) u88 88) u128 128),Xnm,Xnm⟩⟩⟩,⟨⟨⟨Xnn,Xux,Xnn,Xnn⟩,⟨(R XaB u88 88),(zp true [11,55,59] [] 0 0 (by decide)),(R XaB u88 88),(R XaB u88 88)⟩,⟨Xeo,(zp true [38,41,62] [] 0 0 (by decide)),Xeo,Xeo⟩,⟨(R u23 Xep 23),(zp false [5,6,17] [] 0 0 (by decide)),(R u23 Xep 23),(R u23 Xep 23)⟩⟩,⟨⟨(R Xeq u87 87),Xuy,(R Xeq u87 87),(R Xeq u87 87)⟩,⟨(R u90 XaC 90),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R u90 XaC 90),(R u90 XaC 90)⟩,⟨Xno,(R Xuz u88 88),Xno,Xno⟩,⟨Xer,(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),Xer,Xer⟩⟩,⟨⟨Xes,(R (R (zp true [26,41] [16] 1 0 (by decide)) u27 27) u91 91),Xes,Xes⟩,⟨(R XaD u88 88),(R (R (zp true [19,26,41] [] 0 0 (by decide)) u27 27) u91 91),(R XaD u88 88),(R XaD u88 88)⟩,⟨Xet,(R (R (zp false [17,63] [40] 1 0 (by decide)) u64 64) u128 128),Xet,Xet⟩,⟨Xeu,(R (R (zp false [17,24,63] [] 0 0 (by decide)) u64 64) u128 128),Xeu,Xeu⟩⟩,⟨⟨(R u90 Xev 90),(R (R (R (zp true [11,13,26] [] 0 0 (by decide)) u27 27) u78 78) u91 91),(R u90 Xev 90),(R u90 Xev 90)⟩,⟨Xew,(R (R (zp true [26,35,38] [] 0 0 (by decide)) u27 27) u91 91),Xew,Xew⟩,⟨Xex,(zp false [33,53] [40] 1 0 (by decide)),Xex,Xex⟩,⟨Xey,(R (R XuA u64 64) u128 128),Xey,Xey⟩⟩⟩,⟨⟨⟨(R Xnp u8 8),(zb 51 0 (by decide)),(R Xnp u8 8),(R Xnp u8 8)⟩,⟨(R u23 XaE 23),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u23 XaE 23),(R u23 XaE 23)⟩,⟨Xez,(zp false [3,6] [40] 1 0 (by decide)),Xez,Xez⟩,⟨(R XeA u87 87),(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),(R XeA u87 87),(R XeA u87 87)⟩⟩,⟨⟨XeB,(R (R (R (zp true [13,26] [32] 0 0 (by decide)) u27 27) u78 78) u91 91),XeB,XeB⟩,⟨(R u93 XaF 93),(zp true [14,19,31] [] 0 0 (by decide)),(R u93 XaF 93),(R u93 XaF 93)⟩,⟨XeC,(zp false [9,18] [40] 1 0 (by decide)),XeC,XeC⟩,⟨(R XeD u64 64),(R (R (R (zp false [15,20,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R XeD u64 64),(R XeD u64 64)⟩⟩,⟨⟨(R XeE u16 16),(R (R (zp true [26,61] [16] 1 0 (by decide)) u27 27) u91 91),(R XeE u16 16),(R XeE u16 16)⟩,⟨XeF,(zp true [19,35,55] [] 0 0 (by decide)),XeF,XeF⟩,⟨XeG,XuB,XeG,XeG⟩,⟨XeH,(R (zp false [18,23,54] [] 0 0 (by decide)) u88 88),XeH,XeH⟩⟩,⟨⟨XaG,(zp true [11,14,55] [] 0 0 (by decide)),XaG,XaG⟩,⟨(R u104 XeI 104),(R (R (zp true [26,38,59] [] 0 0 (by decide)) u27 27) u91 91),(R u104 XeI 104),(R u104 XeI 104)⟩,⟨Xnq,(zp false [54,57] [40] 1 0 (by decide)),Xnq,Xnq⟩,(zb 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xnr,(zb 29 0 (by decide)),Xnr,Xnr⟩,⟨XaH,(zp true [11,19,31] [] 0 0 (by decide)),XaH,XaH⟩,⟨Xns,(R (R (zp true [26,41,59] [] 0 0 (by decide)) u27 27) u91 91),Xns,Xns⟩,⟨XeJ,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),XeJ,XeJ⟩⟩,⟨⟨Xnt,XuC,Xnt,Xnt⟩,⟨(R u23 XaI 23),(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),(R u23 XaI 23),(R u23 XaI 23)⟩,⟨XeK,(zp false [3,17] [40] 1 0 (by decide)),XeK,XeK⟩,⟨XeL,(R (R (zp false [5,51,63] [] 0 0 (by decide)) u64 64) u128 128),XeL,XeL⟩⟩,⟨⟨XeM,(R (zp true [13,38] [32] 0 0 (by decide)) u78 78),XeM,XeM⟩,⟨(R u93 XaJ 93),(zp true [14,19,62] [] 0 0 (by decide)),(R u93 XaJ 93),(R u93 XaJ 93)⟩,⟨XeN,(zp false [9,29] [40] 1 0 (by decide)),XeN,XeN⟩,⟨(R XeO u64 64),(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),(R XeO u64 64),(R XeO u64 64)⟩⟩,⟨⟨XeP,(R (R (zp true [26,62] [32] 0 0 (by decide)) u27 27) u91 91),XeP,XeP⟩,⟨XeQ,(zp true [19,41,47] [] 0 0 (by decide)),XeQ,XeQ⟩,⟨XeR,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),XeR,XeR⟩,⟨XaK,XuD,XaK,XaK⟩⟩⟩,⟨⟨⟨Xnu,XuE,Xnu,Xnu⟩,⟨Xnv,(R (R XuF u27 27) u91 91),Xnv,Xnv⟩,⟨(R u104 XeS 104),(zp true [31,35,62] [] 0 0 (by decide)),(R u104 XeS 104),(R u104 XeS 104)⟩,⟨XeT,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),XeT,XeT⟩⟩,⟨⟨XeU,(zb 57 2 (by decide)),XeU,XeU⟩,⟨(R u90 Xnw 90),(R (R (R (zp true [13,26,59] [] 0 0 (by decide)) u27 27) u78 78) u91 91),(R u90 Xnw 90),(R u90 Xnw 90)⟩,⟨XeV,XuG,XeV,XeV⟩,⟨XeW,(R (zp false [6,23,51] [] 0 0 (by decide)) u88 88),XeW,XeW⟩⟩,⟨⟨(R u90 XeX 90),(zp true [14,62] [32] 0 1 (by decide)),(R u90 XeX 90),(R u90 XeX 90)⟩,⟨(R u90 Xnx 90),(R (R XuH u27 27) u91 91),(R u90 Xnx 90),(R u90 Xnx 90)⟩,⟨(R XeY u78 78),(R (zp false [15,29] [40] 0 0 (by decide)) u16 16),(R XeY u78 78),(R XeY u78 78)⟩,⟨XeZ,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),XeZ,XeZ⟩⟩,⟨⟨(R u72 Xny 72),(zp true [31,62] [16] 1 0 (by decide)),(R u72 Xny 72),(R u72 Xny 72)⟩,⟨Xfa,(R (R (R (zp true [21,26,41] [] 0 0 (by decide)) u22 22) u27 27) u91 91),Xfa,Xfa⟩,⟨Xnz,(zp false [24,57] [40] 1 0 (by decide)),Xnz,Xnz⟩,⟨XnA,(R (R (R XuI u64 64) u88 88) u128 128),XnA,XnA⟩⟩⟩,⟨⟨⟨Xfb,(zb 38 4 (by decide)),Xfb,Xfb⟩,⟨XnB,(zp true [11,37,47] [] 0 0 (by decide)),XnB,XnB⟩,⟨(R u104 (R u72 XnC 72) 104),(zp true [31,47,55] [] 0 0 (by decide)),(R u104 (R u72 XnC 72) 104),(R u104 (R u72 XnC 72) 104)⟩,⟨XnD,(R (zp false [3,23,54] [] 0 0 (by decide)) u88 88),XnD,XnD⟩⟩,⟨⟨(R u23 Xfc 23),XuJ,(R u23 Xfc 23),(R u23 Xfc 23)⟩,⟨(R u90 XnE 90),(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),(R u90 XnE 90),(R u90 XnE 90)⟩,⟨Xfd,(zp false [5,54] [40] 1 0 (by decide)),Xfd,Xfd⟩,⟨(R u90 Xfe 90),(R (R (R XuK u64 64) u88 88) u128 128),(R u90 Xfe 90),(R u90 Xfe 90)⟩⟩,⟨⟨XnF,(R (R (zp true [26,31] [16] 0 0 (by decide)) u27 27) u91 91),XnF,XnF⟩,⟨XaL,(zp true [14,47,59] [] 0 0 (by decide)),XaL,XaL⟩,⟨(R Xff u128 128),(R XuL u88 88),(R Xff u128 128),(R Xff u128 128)⟩,⟨(R Xfg u64 64),(R XuM u88 88),(R Xfg u64 64),(R Xfg u64 64)⟩⟩,⟨⟨XnG,(zp true [41,61] [32] 0 1 (by decide)),XnG,XnG⟩,⟨XnH,(R (zp true [21,55,59] [] 0 0 (by decide)) u22 22),XnH,XnH⟩,⟨XnI,(zp false [29,57] [40] 1 0 (by decide)),XnI,XnI⟩,⟨XnJ,(R (R (zp false [24,29,63] [] 0 0 (by decide)) u64 64) u128 128),XnJ,XnJ⟩⟩⟩,⟨⟨⟨Xfh,XuN,Xfh,Xfh⟩,⟨(R u23 XaM 23),XuO,(R u23 XaM 23),(R u23 XaM 23)⟩,⟨XnK,(zp true [41,47,62] [] 0 0 (by decide)),XnK,XnK⟩,⟨(R u23 Xfi 23),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),(R u23 Xfi 23),(R u23 Xfi 23)⟩⟩,⟨⟨(R u104 (R u72 XnL 72) 104),(R (R (zp true [11,26] [32] 0 1 (by decide)) u27 27) u91 91),(R u104 (R u72 XnL 72) 104),(R u104 (R u72 XnL 72) 104)⟩,⟨(R u90 XaN 90),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R u90 XaN 90),(R u90 XaN 90)⟩,⟨(R u45 Xfj 45),(zp false [6,30] [40] 1 0 (by decide)),(R u45 Xfj 45),(R u45 Xfj 45)⟩,⟨Xfk,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Xfk,Xfk⟩⟩,⟨⟨XnM,(R (R (zp true [26,47] [32] 0 0 (by decide)) u27 27) u91 91),XnM,XnM⟩,⟨(R (R Xfl u88 88) u128 128),(R (R XuP u27 27) u91 91),(R (R Xfl u88 88) u128 128),(R (R Xfl u88 88) u128 128)⟩,⟨XnN,(zp false [18,27] [40] 1 0 (by decide)),XnN,XnN⟩,⟨(R Xfm u64 64),(R (R (zp false [17,30,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xfm u64 64),(R Xfm u64 64)⟩⟩,⟨⟨(R (R Xfn u87 87) u91 91),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R (R Xfn u87 87) u91 91),(R (R Xfn u87 87) u91 91)⟩,⟨(R Xfo u40 40),(R (R (zp true [26,35,61] [] 0 0 (by decide)) u27 27) u91 91),(R Xfo u40 40),(R Xfo u40 40)⟩,⟨Xfp,(zp false [51,53] [40] 1 0 (by decide)),Xfp,Xfp⟩,⟨XnO,(zp false [33,51,57] [] 0 0 (by decide)),XnO,XnO⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Xfq 1),(zb 29 4 (by decide)),(R u1 Xfq 1),(R u1 Xfq 1)⟩,⟨XaO,(R (R (R (zp true [11,21,26] [] 0 0 (by decide)) u22 22) u27 27) u91 91),XaO,XaO⟩,⟨XnP,(R (R XuQ u27 27) u91 91),XnP,XnP⟩,⟨Xfr,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),Xfr,Xfr⟩⟩,⟨⟨Xfs,(zb 53 2 (by decide)),Xfs,Xfs⟩,⟨(R (R XaP u8 8) u22 22),(R (R (R (R (zp true [13,21,26] [] 0 0 (by decide)) u22 22) u27 27) u78 78) u91 91),(R (R XaP u8 8) u22 22),(R (R XaP u8 8) u22 22)⟩,⟨(R u43 XnQ 43),(zp false [3,20] [46] 0 1 (by decide)),(R u43 XnQ 43),(R u43 XnQ 43)⟩,⟨(R (R Xft u40 40) u64 64),(R XuR u16 16),(R (R Xft u40 40) u64 64),(R (R Xft u40 40) u64 64)⟩⟩,⟨⟨XnR,(R (zp true [13,61] [32] 0 0 (by decide)) u78 78),XnR,XnR⟩,⟨XnS,(R (zp true [14,21,47] [] 0 0 (by decide)) u22 22),XnS,XnS⟩,⟨Xfu,(zp false [9,53] [40] 1 0 (by decide)),Xfu,Xfu⟩,⟨XnT,(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),XnT,XnT⟩⟩,⟨⟨(R Xfv u16 16),(zp true [31,37] [16] 1 0 (by decide)),(R Xfv u16 16),(R Xfv u16 16)⟩,⟨XnU,(zp true [19,41,62] [] 0 0 (by decide)),XnU,XnU⟩,⟨Xfw,(R XuS u88 88),Xfw,Xfw⟩,⟨XnV,(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),XnV,XnV⟩⟩⟩,⟨⟨⟨Xfx,(zb 35 3 (by decide)),Xfx,Xfx⟩,⟨(R XaQ u88 88),(zp true [11,31,37] [] 0 0 (by decide)),(R XaQ u88 88),(R XaQ u88 88)⟩,⟨(R u104 XnW 104),(zp true [31,37,55] [] 0 0 (by decide)),(R u104 XnW 104),(R u104 XnW 104)⟩,⟨Xfy,(zp false [3,17,27] [] 0 0 (by decide)),Xfy,Xfy⟩⟩,⟨⟨XnX,XaR,XnX,XnX⟩,⟨(R u90 XnY 90),(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),(R u90 XnY 90),(R u90 XnY 90)⟩,⟨Xfz,XuT,Xfz,Xfz⟩,⟨XfA,(zp false [6,33,54] [] 0 0 (by decide)),XfA,XfA⟩⟩,⟨⟨XnZ,(zp true [19,35] [32] 0 1 (by decide)),XnZ,XnZ⟩,⟨XaS,(zp true [14,31,38] [] 0 0 (by decide)),XaS,XaS⟩,⟨(R u45 XfB 45),(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),(R u45 XfB 45),(R u45 XfB 45)⟩,⟨Xoa,(R (R (R (zp false [15,30,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xoa,Xoa⟩⟩,⟨⟨(R u72 Xob 72),(zp true [35,47] [32] 0 1 (by decide)),(R u72 Xob 72),(R u72 Xob 72)⟩,⟨(R XfC u40 40),(R (R (R (zp true [21,26,61] [] 0 0 (by decide)) u22 22) u27 27) u91 91),(R XfC u40 40),(R XfC u40 40)⟩,⟨XfD,(zp false [27,33] [40] 1 0 (by decide)),XfD,XfD⟩,⟨Xoc,(R (zp false [23,30,33] [] 0 0 (by decide)) u88 88),Xoc,Xoc⟩⟩⟩,⟨⟨⟨XfE,XuU,XfE,XfE⟩,⟨Xod,(zp true [11,38,62] [] 0 0 (by decide)),Xod,Xod⟩,⟨(R u45 XfF 45),(zp true [35,37,55] [] 0 0 (by decide)),(R u45 XfF 45),(R u45 XfF 45)⟩,⟨XfG,(R (R XuV u64 64) u128 128),XfG,XfG⟩⟩,⟨⟨(R u23 XfH 23),XuW,(R u23 XfH 23),(R u23 XfH 23)⟩,⟨XaT,(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),XaT,XaT⟩,⟨XfI,(zp false [6,9] [40] 1 0 (by decide)),XfI,XfI⟩,⟨(R u90 XfJ 90),(R (R (zp false [9,33,63] [] 0 0 (by decide)) u64 64) u128 128),(R u90 XfJ 90),(R u90 XfJ 90)⟩⟩,⟨⟨(R XfK u16 16),(R (R (zp true [26,35] [16] 1 0 (by decide)) u27 27) u91 91),(R XfK u16 16),(R XfK u16 16)⟩,⟨(R Xoe u64 64),(zp true [14,59,62] [] 0 0 (by decide)),(R Xoe u64 64),(R Xoe u64 64)⟩,⟨Xof,(zp false [17,33] [40] 1 0 (by decide)),Xof,Xof⟩,⟨Xog,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),Xog,Xog⟩⟩,⟨⟨(R (R Xoh u22 22) u26 26),(zp true [47,62] [32] 0 1 (by decide)),(R (R Xoh u22 22) u26 26),(R (R Xoh u22 22) u26 26)⟩,⟨Xoi,(R (R (zp true [26,31,41] [] 0 0 (by decide)) u27 27) u91 91),Xoi,Xoi⟩,⟨XfL,(zp false [30,53] [40] 1 0 (by decide)),XfL,XfL⟩,⟨XfM,(R (R XuX u64 64) u128 128),XfM,XfM⟩⟩⟩,⟨⟨⟨XfN,XaU,XfN,XfN⟩,⟨(R u23 XaV 23),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R u23 XaV 23),(R u23 XaV 23)⟩,⟨XfO,(zp true [47,55,61] [] 0 0 (by decide)),XfO,XfO⟩,⟨XfP,(R (R (R (zp false [5,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),XfP,XfP⟩⟩,⟨⟨(R u104 (R u72 Xoj 72) 104),(zp true [11,55] [32] 0 1 (by decide)),(R u104 (R u72 Xoj 72) 104),(R u104 (R u72 Xoj 72) 104)⟩,⟨(R Xok u91 91),(R (zp true [13,55,59] [] 0 0 (by decide)) u78 78),(R Xok u91 91),(R Xok u91 91)⟩,⟨XfQ,XuY,XfQ,XfQ⟩,⟨XfR,(R XuZ u16 16),XfR,XfR⟩⟩,⟨⟨XfS,(R (R (zp true [26,55] [32] 0 0 (by decide)) u27 27) u91 91),XfS,XfS⟩,⟨(R u113 Xol 113),(zp true [19,31,41] [] 0 0 (by decide)),(R u113 Xol 113),(R u113 Xol 113)⟩,⟨Xom,(zp false [18,51] [40] 1 0 (by decide)),Xom,Xom⟩,⟨(R XfT u128 128),(R (R (zp false [17,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R XfT u128 128),(R XfT u128 128)⟩⟩,⟨⟨(R (R XfU u87 87) u91 91),(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),(R (R XfU u87 87) u91 91),(R (R XfU u87 87) u91 91)⟩,⟨Xon,(R (R (zp true [26,37,55] [] 0 0 (by decide)) u27 27) u91 91),Xon,Xon⟩,⟨Xoo,(R (R (zp false [51,63] [40] 1 0 (by decide)) u64 64) u128 128),Xoo,Xoo⟩,⟨XfV,(R (R (zp false [51,53,63] [] 0 0 (by decide)) u64 64) u128 128),XfV,XfV⟩⟩⟩⟩,⟨⟨⟨⟨Xop,Xva,Xop,Xop⟩,⟨XaW,(R (zp true [11,21,59] [] 0 0 (by decide)) u22 22),XaW,XaW⟩,⟨(R XfW u40 40),(R (R Xvb u27 27) u91 91),(R XfW u40 40),(R XfW u40 40)⟩,⟨Xoq,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Xoq,Xoq⟩⟩,⟨⟨XfX,XaX,XfX,XfX⟩,⟨(R (R Xor u26 26) u27 27),(R (R (zp true [13,21,59] [] 0 0 (by decide)) u22 22) u78 78),(R (R Xor u26 26) u27 27),(R (R Xor u26 26) u27 27)⟩,⟨XfY,(zp false [3,27] [40] 1 0 (by decide)),XfY,XfY⟩,⟨(R u104 Xos 104),(R (R (R (zp false [6,15,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R u104 Xos 104),(R u104 Xos 104)⟩⟩,⟨⟨(R Xot u26 26),(zp true [14,19] [16] 1 0 (by decide)),(R Xot u26 26),(R Xot u26 26)⟩,⟨(R (R (R Xou u22 22) u26 26) u29 29),(R (R (zp true [14,26,31] [] 0 0 (by decide)) u27 27) u91 91),(R (R (R Xou u22 22) u26 26) u29 29),(R (R (R Xou u22 22) u26 26) u29 29)⟩,⟨Xov,(R (R (zp false [9,63] [40] 1 0 (by decide)) u64 64) u128 128),Xov,Xov⟩,⟨XfZ,(R Xvc u16 16),XfZ,XfZ⟩⟩,⟨⟨Xga,(zp true [31,41] [16] 1 0 (by decide)),Xga,Xga⟩,⟨Xgb,Xvd,Xgb,Xgb⟩,⟨Xow,(R (R (R (zp false [23,63] [40] 1 0 (by decide)) u64 64) u88 88) u128 128),Xow,Xow⟩,⟨Xgc,(R (R Xve u64 64) u128 128),Xgc,Xgc⟩⟩⟩,⟨⟨⟨Xgd,Xvf,Xgd,Xgd⟩,⟨(R XaY u88 88),(zp true [11,31,55] [] 0 0 (by decide)),(R XaY u88 88),(R XaY u88 88)⟩,⟨(R u104 (R u72 Xox 72) 104),(zp true [31,38,47] [] 0 0 (by decide)),(R u104 (R u72 Xox 72) 104),(R u104 (R u72 Xox 72) 104)⟩,⟨Xge,(zp false [3,17,57] [] 0 0 (by decide)),Xge,Xge⟩⟩,⟨⟨(R (R Xoy u8 8) u22 22),Xvg,(R (R Xoy u8 8) u22 22),(R (R Xoy u8 8) u22 22)⟩,⟨(R u90 XaZ 90),(R (zp true [13,31,55] [] 0 0 (by decide)) u78 78),(R u90 XaZ 90),(R u90 XaZ 90)⟩,⟨Xgf,Xvh,Xgf,Xgf⟩,⟨Xgg,(R (R (zp false [6,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xgg,Xgg⟩⟩,⟨⟨Xgh,(zp true [19,55] [16] 1 0 (by decide)),Xgh,Xgh⟩,⟨(R u23 Xba 23),(zp true [14,31,62] [] 0 0 (by decide)),(R u23 Xba 23),(R u23 Xba 23)⟩,⟨(R u109 Xgi 109),(R Xvi u16 16),(R u109 Xgi 109),(R u109 Xgi 109)⟩,⟨(R u109 (R u93 Xgj 93) 109),(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),(R u109 (R u93 Xgj 93) 109),(R u109 (R u93 Xgj 93) 109)⟩⟩,⟨⟨(R u49 Xoz 49),(zp true [37,41] [32] 0 1 (by decide)),(R u49 Xoz 49),(R u49 Xoz 49)⟩,⟨(R XoA u40 40),(R (zp true [21,37,41] [] 0 0 (by decide)) u22 22),(R XoA u40 40),(R XoA u40 40)⟩,⟨Xgk,(zp false [27,57] [40] 1 0 (by decide)),Xgk,Xgk⟩,⟨Xgl,(R (R (R Xvj u64 64) u88 88) u128 128),Xgl,Xgl⟩⟩⟩,⟨⟨⟨Xgm,(zb 42 0 (by decide)),Xgm,Xgm⟩,⟨(R XoB u88 88),(zp true [11,47,59] [] 0 0 (by decide)),(R XoB u88 88),(R XoB u88 88)⟩,⟨(R u109 Xgn 109),(zp true [38,41,47] [] 0 0 (by decide)),(R u109 Xgn 109),(R u109 Xgn 109)⟩,⟨(R u23 Xgo 23),(R (R (zp false [3,51,63] [] 0 0 (by decide)) u64 64) u128 128),(R u23 Xgo 23),(R u23 Xgo 23)⟩⟩,⟨⟨(R u72 XoC 72),Xvk,(R u72 XoC 72),(R u72 XoC 72)⟩,⟨Xbb,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),Xbb,Xbb⟩,⟨XoD,(zp false [6,18] [40] 1 0 (by decide)),XoD,XoD⟩,⟨(R u90 Xgp 90),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R u90 Xgp 90),(R u90 Xgp 90)⟩⟩,⟨⟨XoE,(R (R (zp true [26,37] [32] 0 1 (by decide)) u27 27) u91 91),XoE,XoE⟩,⟨(R (R Xbc u16 16) u64 64),(R (R (zp true [19,26,35] [] 0 0 (by decide)) u27 27) u91 91),(R (R Xbc u16 16) u64 64),(R (R Xbc u16 16) u64 64)⟩,⟨(R u49 Xgq 49),(zp false [17,54] [40] 1 0 (by decide)),(R u49 Xgq 49),(R u49 Xgq 49)⟩,⟨(R Xgr u128 128),(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),(R Xgr u128 128),(R Xgr u128 128)⟩⟩,⟨⟨(R u90 XoF 90),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R u90 XoF 90),(R u90 XoF 90)⟩,⟨Xgs,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u27 27) u91 91),Xgs,Xgs⟩,⟨XoG,(R (R (zp false [30,63] [40] 1 0 (by decide)) u64 64) u128 128),XoG,XoG⟩,⟨Xgt,(zp false [29,30,57] [] 0 0 (by decide)),Xgt,Xgt⟩⟩⟩,⟨⟨⟨(R XoH u8 8),(zb 48 3 (by decide)),(R XoH u8 8),(R XoH u8 8)⟩,⟨(R u23 XoI 23),(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),(R u23 XoI 23),(R u23 XoI 23)⟩,⟨Xgu,(zp true [55,59,61] [] 0 0 (by decide)),Xgu,Xgu⟩,⟨(R XoJ u87 87),(R (R (zp false [5,18,63] [] 0 0 (by decide)) u64 64) u128 128),(R XoJ u87 87),(R XoJ u87 87)⟩⟩,⟨⟨XoK,(R (zp true [13,19] [32] 0 0 (by decide)) u78 78),XoK,XoK⟩,⟨(R u93 XoL 93),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R u93 XoL 93),(R u93 XoL 93)⟩,⟨XoM,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),XoM,XoM⟩,⟨Xgv,(R (R (R Xvl u16 16) u64 64) u128 128),Xgv,Xgv⟩⟩,⟨⟨Xgw,(R (R (zp true [26,59] [32] 0 0 (by decide)) u27 27) u91 91),Xgw,Xgw⟩,⟨XoN,(zp true [19,31,62] [] 0 0 (by decide)),XoN,XoN⟩,⟨Xgx,(zp false [18,57] [40] 1 0 (by decide)),Xgx,Xgx⟩,⟨Xgy,(R Xvm u88 88),Xgy,Xgy⟩⟩,⟨⟨Xgz,(zp true [11,14,31] [] 0 0 (by decide)),Xgz,Xgz⟩,⟨XgA,(R (R (zp true [26,38,41] [] 0 0 (by decide)) u27 27) u91 91),XgA,XgA⟩,⟨XgB,Xvn,XgB,XgB⟩,⟨XgC,(R (R (zp false [54,57,63] [] 0 0 (by decide)) u64 64) u128 128),XgC,XgC⟩⟩⟩⟩,⟨⟨⟨⟨XoO,Xal,XoO,XoO⟩,⟨XoP,(R (R Xvo u27 27) u91 91),XoP,XoP⟩,⟨(R u104 XgD 104),(R (R Xvp u27 27) u91 91),(R u104 XgD 104),(R u104 XgD 104)⟩,⟨(R XoQ u22 22),(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),(R XoQ u22 22),(R XoQ u22 22)⟩⟩,⟨⟨XoR,Xvq,XoR,XoR⟩,⟨(R u90 XoS 90),(R (R (R (zp true [13,26,38] [] 0 0 (by decide)) u27 27) u78 78) u91 91),(R u90 XoS 90),(R u90 XoS 90)⟩,⟨XgE,(zp false [3,51] [46] 0 1 (by decide)),XgE,XgE⟩,⟨XoT,(zp false [6,20,29] [] 0 0 (by decide)),XoT,XoT⟩⟩,⟨⟨XoU,(R (R (zp true [14,26] [32] 0 1 (by decide)) u27 27) u91 91),XoU,XoU⟩,⟨(R u93 XoV 93),(R (R Xvr u27 27) u91 91),(R u93 XoV 93),(R u93 XoV 93)⟩,⟨XgF,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),XgF,XgF⟩,⟨XgG,(R Xvs u16 16),XgG,XgG⟩⟩,⟨⟨XgH,(zp true [31,55] [32] 0 1 (by decide)),XgH,XgH⟩,⟨XgI,(R (R (R (zp true [21,26,31] [] 0 0 (by decide)) u22 22) u27 27) u91 91),XgI,XgI⟩,⟨XgJ,(zp false [24,30] [40] 1 0 (by decide)),XgJ,XgJ⟩,⟨XoW,(R (R (R (zp false [23,24,63] [] 0 0 (by decide)) u64 64) u88 88) u128 128),XoW,XoW⟩⟩⟩,⟨⟨⟨XgK,Xvt,XgK,XgK⟩,⟨(R u93 Xbd 93),Xvu,(R u93 Xbd 93),(R u93 Xbd 93)⟩,⟨(R u104 XgL 104),(zp true [31,41,47] [] 0 0 (by decide)),(R u104 XgL 104),(R u104 XgL 104)⟩,⟨XoX,Xvv,XoX,XoX⟩⟩,⟨⟨(R u72 XoY 72),(zb 59 5 (by decide)),(R u72 XoY 72),(R u72 XoY 72)⟩,⟨(R u90 XoZ 90),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R u90 XoZ 90),(R u90 XoZ 90)⟩,⟨XgM,(zp false [5,29] [40] 1 0 (by decide)),XgM,XgM⟩,⟨XgN,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),XgN,XgN⟩⟩,⟨⟨XgO,(R (R (R (zp true [21,26] [32] 0 0 (by decide)) u22 22) u27 27) u91 91),XgO,XgO⟩,⟨(R u93 Xbe 93),(zp true [14,37,59] [] 0 0 (by decide)),(R u93 Xbe 93),(R u93 Xbe 93)⟩,⟨(R (R (R XgP u16 16) u40 40) u64 64),(R (R (R (zp false [15,63] [40] 1 0 (by decide)) u16 16) u64 64) u128 128),(R (R (R XgP u16 16) u40 40) u64 64),(R (R (R XgP u16 16) u40 40) u64 64)⟩,⟨Xpa,(R (R (R (zp false [15,53,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xpa,Xpa⟩⟩,⟨⟨(R u113 Xpb 113),(zp true [38,41] [16] 1 0 (by decide)),(R u113 Xpb 113),(R u113 Xpb 113)⟩,⟨(R u104 Xpc 104),(R (zp true [21,41,55] [] 0 0 (by decide)) u22 22),(R u104 Xpc 104),(R u104 Xpc 104)⟩,⟨XgQ,(zp false [29,33] [40] 1 0 (by decide)),XgQ,XgQ⟩,⟨XgR,(R (R (R (zp false [23,53,63] [] 0 0 (by decide)) u64 64) u88 88) u128 128),XgR,XgR⟩⟩⟩,⟨⟨⟨XgS,Xvw,XgS,XgS⟩,⟨(R u23 Xbf 23),(zp true [11,55,61] [] 0 0 (by decide)),(R u23 Xbf 23),(R u23 Xbf 23)⟩,⟨XgT,(zp true [38,47,61] [] 0 0 (by decide)),XgT,XgT⟩,⟨(R u23 Xpd 23),(zp false [5,6,18] [] 0 0 (by decide)),(R u23 Xpd 23),(R u23 Xpd 23)⟩⟩,⟨⟨(R u72 Xpe 72),(zb 62 5 (by decide)),(R u72 Xpe 72),(R u72 Xpe 72)⟩,⟨(R u90 Xbg 90),(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),(R u90 Xbg 90),(R u90 Xbg 90)⟩,⟨Xpf,(zp false [6,24] [40] 1 0 (by decide)),Xpf,Xpf⟩,⟨XgU,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),XgU,XgU⟩⟩,⟨⟨XgV,(R (R (zp true [26,41] [32] 0 0 (by decide)) u27 27) u91 91),XgV,XgV⟩,⟨(R (R XgW u88 88) u128 128),(R (R Xvx u27 27) u91 91),(R (R XgW u88 88) u128 128),(R (R XgW u88 88) u128 128)⟩,⟨Xpg,(R (R Xvy u64 64) u128 128),Xpg,Xpg⟩,⟨(R XgX u128 128),(zp false [17,27,30] [] 0 0 (by decide)),(R XgX u128 128),(R XgX u128 128)⟩⟩,⟨⟨Xph,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Xph,Xph⟩,⟨XgY,(R (R (zp true [26,35,41] [] 0 0 (by decide)) u27 27) u91 91),XgY,XgY⟩,⟨XgZ,Xvz,XgZ,XgZ⟩,⟨Xpi,(R (R XvA u64 64) u128 128),Xpi,Xpi⟩⟩⟩,⟨⟨⟨(R u72 Xpj 72),(zb 51 1 (by decide)),(R u72 Xpj 72),(R u72 Xpj 72)⟩,⟨(R u23 Xbh 23),(R (R (R (zp true [13,19,26] [] 0 0 (by decide)) u27 27) u78 78) u91 91),(R u23 Xbh 23),(R u23 Xbh 23)⟩,⟨Xpk,XvB,Xpk,Xpk⟩,⟨(R Xha u87 87),(R (R (R (zp false [5,23,63] [] 0 0 (by decide)) u64 64) u88 88) u128 128),(R Xha u87 87),(R Xha u87 87)⟩⟩,⟨⟨Xpl,(R (R (R (zp true [13,26] [32] 0 1 (by decide)) u27 27) u78 78) u91 91),Xpl,Xpl⟩,⟨(R u93 Xpm 93),(zp true [14,19,41] [] 0 0 (by decide)),(R u93 Xpm 93),(R u93 Xpm 93)⟩,⟨Xpn,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),Xpn,Xpn⟩,⟨(R Xpo u64 64),(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u88 88),(R Xpo u64 64),(R Xpo u64 64)⟩⟩,⟨⟨(R Xhb u16 16),(R (R (zp true [26,61] [32] 0 0 (by decide)) u27 27) u91 91),(R Xhb u16 16),(R Xhb u16 16)⟩,⟨Xpp,(zp true [19,35,62] [] 0 0 (by decide)),Xpp,Xpp⟩,⟨Xhc,(R (R (zp false [20,63] [40] 1 0 (by decide)) u64 64) u128 128),Xhc,Xhc⟩,⟨XaR,(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),XaR,XaR⟩⟩,⟨⟨Xbi,(zp true [11,14,59] [] 0 0 (by decide)),Xbi,Xbi⟩,⟨(R u104 Xpq 104),(R (R (zp true [26,38,61] [] 0 0 (by decide)) u27 27) u91 91),(R u104 Xpq 104),(R u104 Xpq 104)⟩,⟨Xpr,(R (R (zp false [54,63] [40] 1 0 (by decide)) u64 64) u128 128),Xpr,Xpr⟩,(zb 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xps,(zb 29 1 (by decide)),Xps,Xps⟩,⟨Xbj,XvC,Xbj,Xbj⟩,⟨Xpt,(R (R XvD u27 27) u91 91),Xpt,Xpt⟩,⟨Xhd,(zp false [3,5,33] [] 0 0 (by decide)),Xhd,Xhd⟩⟩,⟨⟨(R u72 Xpu 72),(zb 52 0 (by decide)),(R u72 Xpu 72),(R u72 Xpu 72)⟩,⟨(R u23 Xbk 23),(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),(R u23 Xbk 23),(R u23 Xbk 23)⟩,⟨Xhe,XvE,Xhe,Xhe⟩,⟨Xhf,(R (R (zp false [5,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xhf,Xhf⟩⟩,⟨⟨Xpv,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Xpv,Xpv⟩,⟨(R u93 Xbl 93),(R (R (R (zp true [14,21,26] [] 0 0 (by decide)) u22 22) u27 27) u91 91),(R u93 Xbl 93),(R u93 Xbl 93)⟩,⟨Xpw,(zp false [9,30] [40] 1 0 (by decide)),Xpw,Xpw⟩,⟨Xpx,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),Xpx,Xpx⟩⟩,⟨⟨(R Xhg u16 16),(R (R (zp true [26,62] [32] 0 1 (by decide)) u27 27) u91 91),(R Xhg u16 16),(R Xhg u16 16)⟩,⟨Xhh,(zp true [19,41,55] [] 0 0 (by decide)),Xhh,Xhh⟩,⟨Xhi,(R XvF u88 88),Xhi,Xhi⟩,⟨Xbm,(R (R XvG u64 64) u128 128),Xbm,Xbm⟩⟩⟩,⟨⟨⟨(R u65 Xhj 65),(zb 33 5 (by decide)),(R u65 Xhj 65),(R u65 Xhj 65)⟩,⟨Xpy,(R (R XvH u27 27) u91 91),Xpy,Xpy⟩,⟨(R u104 Xpz 104),(zp true [31,37,38] [] 0 0 (by decide)),(R u104 Xpz 104),(R u104 Xpz 104)⟩,⟨Xhk,(R (R (R XvI u16 16) u64 64) u128 128),Xhk,Xhk⟩⟩,⟨⟨Xhl,(zb 57 3 (by decide)),Xhl,Xhl⟩,⟨(R u90 Xbn 90),(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u27 27) u78 78) u91 91),(R u90 Xbn 90),(R u90 Xbn 90)⟩,⟨(R u107 Xhm 107),(zp false [3,57] [40] 1 0 (by decide)),(R u107 Xhm 107),(R u107 Xhm 107)⟩,⟨Xhn,(R (R (R (zp false [6,23,63] [] 0 0 (by decide)) u64 64) u88 88) u128 128),Xhn,Xhn⟩⟩,⟨⟨(R u90 Xho 90),(R (R (zp true [19,26] [16] 0 0 (by decide)) u27 27) u91 91),(R u90 Xho 90),(R u90 Xho 90)⟩,⟨(R u90 XpA 90),(R (R XvJ u27 27) u91 91),(R u90 XpA 90),(R u90 XpA 90)⟩,⟨(R u45 Xhp 45),(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),(R u45 Xhp 45),(R u45 Xhp 45)⟩,⟨(R XpB u29 29),(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),(R XpB u29 29),(R XpB u29 29)⟩⟩,⟨⟨(R u72 XpC 72),(zp true [31,62] [32] 0 1 (by decide)),(R u72 XpC 72),(R u72 XpC 72)⟩,⟨XpD,(R (R (R (zp true [21,26,47] [] 0 0 (by decide)) u22 22) u27 27) u91 91),XpD,XpD⟩,⟨Xhq,(R (R (zp false [24,63] [40] 1 0 (by decide)) u64 64) u128 128),Xhq,Xhq⟩,⟨XpE,(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),XpE,XpE⟩⟩⟩,⟨⟨⟨XpF,XvK,XpF,XpF⟩,⟨Xbo,(zp true [11,37,55] [] 0 0 (by decide)),Xbo,Xbo⟩,⟨(R u104 (R u72 XpG 72) 104),(zp true [31,47,61] [] 0 0 (by decide)),(R u104 (R u72 XpG 72) 104),(R u104 (R u72 XpG 72) 104)⟩,⟨XpH,(R (R (R XvL u64 64) u88 88) u128 128),XpH,XpH⟩⟩,⟨⟨XpI,XvM,XpI,XpI⟩,⟨(R u90 XpJ 90),(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),(R u90 XpJ 90),(R u90 XpJ 90)⟩,⟨Xhr,XvN,Xhr,Xhr⟩,⟨Xhs,(zp false [9,29,30] [] 0 0 (by decide)),Xhs,Xhs⟩⟩,⟨⟨XpK,(R (R (zp true [26,31] [16] 1 0 (by decide)) u27 27) u91 91),XpK,XpK⟩,⟨Xbp,(zp true [14,55,59] [] 0 0 (by decide)),Xbp,Xbp⟩,⟨XpL,(zp false [17,27] [40] 1 0 (by decide)),XpL,XpL⟩,⟨(R Xht u64 64),XvO,(R Xht u64 64),(R Xht u64 64)⟩⟩,⟨⟨(R (R Xhu u22 22) u26 26),(zp true [41,62] [32] 0 1 (by decide)),(R (R Xhu u22 22) u26 26),(R (R Xhu u22 22) u26 26)⟩,⟨XpM,(R (R (zp true [26,31,35] [] 0 0 (by decide)) u27 27) u91 91),XpM,XpM⟩,⟨Xhv,(R (R (zp false [29,63] [40] 1 0 (by decide)) u64 64) u128 128),Xhv,Xhv⟩,⟨Xhw,(R (R (zp false [24,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xhw,Xhw⟩⟩⟩,⟨⟨⟨Xhx,XvP,Xhx,Xhx⟩,⟨(R u23 Xbq 23),(R (R (R (zp true [13,14,26] [] 0 0 (by decide)) u27 27) u78 78) u91 91),(R u23 Xbq 23),(R u23 Xbq 23)⟩,⟨XpN,(zp true [41,55,61] [] 0 0 (by decide)),XpN,XpN⟩,⟨Xhy,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Xhy,Xhy⟩⟩,⟨⟨(R u104 (R u72 XpO 72) 104),(zp true [11,31] [32] 0 1 (by decide)),(R u104 (R u72 XpO 72) 104),(R u104 (R u72 XpO 72) 104)⟩,⟨XpP,(R (zp true [13,47,55] [] 0 0 (by decide)) u78 78),XpP,XpP⟩,⟨XpQ,XvQ,XpQ,XpQ⟩,⟨(R XpR u27 27),(R (R XvR u16 16) u88 88),(R XpR u27 27),(R XpR u27 27)⟩⟩,⟨⟨XpS,(R (R (zp true [26,47] [32] 0 1 (by decide)) u27 27) u91 91),XpS,XpS⟩,⟨(R u49 XpT 49),(zp true [19,31,35] [] 0 0 (by decide)),(R u49 XpT 49),(R u49 XpT 49)⟩,⟨XpU,(zp false [18,29] [40] 1 0 (by decide)),XpU,XpU⟩,⟨(R Xhz u64 64),(zp false [17,33,51] [] 0 0 (by decide)),(R Xhz u64 64),(R Xhz u64 64)⟩⟩,⟨⟨(R (R XhA u87 87) u91 91),(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),(R (R XhA u87 87) u91 91),(R (R XhA u87 87) u91 91)⟩,⟨(R XhB u40 40),(R (R (zp true [26,35,62] [] 0 0 (by decide)) u27 27) u91 91),(R XhB u40 40),(R XhB u40 40)⟩,⟨XhC,XvS,XhC,XhC⟩,⟨XpV,(zp false [33,53,54] [] 0 0 (by decide)),XpV,XpV⟩⟩⟩⟩,⟨⟨⟨⟨XhD,Xbm,XhD,XhD⟩,⟨Xbr,(R (zp true [11,21,37] [] 0 0 (by decide)) u22 22),Xbr,Xbr⟩,⟨(R XhE u40 40),(R (R XvT u27 27) u91 91),(R XhE u40 40),(R XhE u40 40)⟩,⟨XpW,(zp false [3,6,54] [] 0 0 (by decide)),XpW,XpW⟩⟩,⟨⟨(R u72 XpX 72),(zb 53 3 (by decide)),(R u72 XpX 72),(R u72 XpX 72)⟩,⟨XpY,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u22 22) u78 78),XpY,XpY⟩,⟨XhF,(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),XhF,XhF⟩,⟨(R (R XhG u40 40) u64 64),(R (R XvU u16 16) u88 88),(R (R XhG u40 40) u64 64),(R (R XhG u40 40) u64 64)⟩⟩,⟨⟨XhH,(R (zp true [13,61] [32] 0 1 (by decide)) u78 78),XhH,XhH⟩,⟨Xbs,(R (zp true [14,21,55] [] 0 0 (by decide)) u22 22),Xbs,Xbs⟩,⟨XhI,XvV,XhI,XhI⟩,⟨(R XhJ u128 128),(R (R (R (R XvW u16 16) u64 64) u88 88) u128 128),(R XhJ u128 128),(R XhJ u128 128)⟩⟩,⟨⟨XhK,(zp true [31,37] [32] 0 1 (by decide)),XhK,XhK⟩,⟨XhL,XvX,XhL,XhL⟩,⟨XpZ,(R (zp false [23,53] [40] 1 0 (by decide)) u88 88),XpZ,XpZ⟩,⟨Xqa,(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),Xqa,Xqa⟩⟩⟩,⟨⟨⟨XhM,(zb 35 4 (by decide)),XhM,XhM⟩,⟨(R Xbt u88 88),(zp true [11,31,38] [] 0 0 (by decide)),(R Xbt u88 88),(R Xbt u88 88)⟩,⟨(R u104 (R u72 Xqb 72) 104),(zp true [31,37,61] [] 0 0 (by decide)),(R u104 (R u72 Xqb 72) 104),(R u104 (R u72 Xqb 72) 104)⟩,⟨Xqc,(zp false [3,17,33] [] 0 0 (by decide)),Xqc,Xqc⟩⟩,⟨⟨XhN,(zb 58 3 (by decide)),XhN,XhN⟩,⟨(R u90 Xqd 90),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R u90 Xqd 90),(R u90 Xqd 90)⟩,⟨XhO,(zp false [5,9] [40] 1 0 (by decide)),XhO,XhO⟩,⟨Xqe,(R (R (zp false [6,33,63] [] 0 0 (by decide)) u64 64) u128 128),Xqe,Xqe⟩⟩,⟨⟨XhP,(zp true [19,41] [16] 1 0 (by decide)),XhP,XhP⟩,⟨(R u23 Xbu 23),(zp true [14,31,41] [] 0 0 (by decide)),(R u23 Xbu 23),(R u23 Xbu 23)⟩,⟨(R u109 XhQ 109),(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),(R u109 XhQ 109),(R u109 XhQ 109)⟩,⟨(R u109 (R u93 XhR 93) 109),(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),(R u109 (R u93 XhR 93) 109),(R u109 (R u93 XhR 93) 109)⟩⟩,⟨⟨XhS,(zp true [35,55] [32] 0 1 (by decide)),XhS,XhS⟩,⟨(R Xqf u40 40),(R (R (R (zp true [21,26,62] [] 0 0 (by decide)) u22 22) u27 27) u91 91),(R Xqf u40 40),(R Xqf u40 40)⟩,⟨XhT,(zp false [27,51] [40] 1 0 (by decide)),XhT,XhT⟩,⟨Xqg,(R (zp false [23,30,51] [] 0 0 (by decide)) u88 88),Xqg,Xqg⟩⟩⟩,⟨⟨⟨XhU,XvY,XhU,XhU⟩,⟨Xqh,(zp true [11,41,47] [] 0 0 (by decide)),Xqh,Xqh⟩,⟨(R u45 Xqi 45),(zp true [35,41,47] [] 0 0 (by decide)),(R u45 Xqi 45),(R u45 Xqi 45)⟩,⟨Xqj,(R (R (zp false [3,29,63] [] 0 0 (by decide)) u64 64) u128 128),Xqj,Xqj⟩⟩,⟨⟨(R Xqk u8 8),(zb 61 5 (by decide)),(R Xqk u8 8),(R Xqk u8 8)⟩,⟨Xbv,(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),Xbv,Xbv⟩,⟨XhV,(R XvZ u16 16),XhV,XhV⟩,⟨(R u90 XhW 90),(zp false [9,51,57] [] 0 0 (by decide)),(R u90 XhW 90),(R u90 XhW 90)⟩⟩,⟨⟨(R XhX u16 16),(R (R (zp true [26,35] [32] 0 1 (by decide)) u27 27) u91 91),(R XhX u16 16),(R XhX u16 16)⟩,⟨(R (R Xbw u16 16) u64 64),(R (R (R (zp true [19,21,26] [] 0 0 (by decide)) u22 22) u27 27) u91 91),(R (R Xbw u16 16) u64 64),(R (R Xbw u16 16) u64 64)⟩,⟨Xql,(zp false [17,51] [40] 1 0 (by decide)),Xql,Xql⟩,⟨Xqm,(R Xwa u88 88),Xqm,Xqm⟩⟩,⟨⟨(R u90 XhY 90),(zp true [55,61] [32] 0 1 (by decide)),(R u90 XhY 90),(R u90 XhY 90)⟩,⟨XhZ,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u27 27) u91 91),XhZ,XhZ⟩,⟨Xqn,(zp false [30,54] [40] 1 0 (by decide)),Xqn,Xqn⟩,⟨Xia,(R (R (zp false [27,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xia,Xia⟩⟩⟩,⟨⟨⟨Xqo,Xwb,Xqo,Xqo⟩,⟨(R u23 Xbx 23),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u23 Xbx 23),(R u23 Xbx 23)⟩,⟨Xib,(zp true [47,59,61] [] 0 0 (by decide)),Xib,Xib⟩,⟨Xic,(zp false [5,17,18] [] 0 0 (by decide)),Xic,Xic⟩⟩,⟨⟨(R u104 (R u72 Xqp 72) 104),(zp true [11,61] [16] 1 0 (by decide)),(R u104 (R u72 Xqp 72) 104),(R u104 (R u72 Xqp 72) 104)⟩,⟨(R u93 Xqq 93),(R (zp true [13,55,61] [] 0 0 (by decide)) u78 78),(R u93 Xqq 93),(R u93 Xqq 93)⟩,⟨Xid,(zp false [6,57] [40] 1 0 (by decide)),Xid,Xid⟩,⟨Xie,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),Xie,Xie⟩⟩,⟨⟨(R u109 (R u93 Xif 93) 109),(R (R (zp true [26,55] [32] 0 1 (by decide)) u27 27) u91 91),(R u109 (R u93 Xif 93) 109),(R u109 (R u93 Xif 93) 109)⟩,⟨(R u113 Xqr 113),(zp true [19,31,47] [] 0 0 (by decide)),(R u113 Xqr 113),(R u113 Xqr 113)⟩,⟨Xqs,Xwc,Xqs,Xqs⟩,⟨(R Xig u128 128),(R (R (zp false [17,53,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xig u128 128),(R Xig u128 128)⟩⟩,⟨⟨Xih,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Xih,Xih⟩,⟨(R Xqt u40 40),(R (R (zp true [26,37,59] [] 0 0 (by decide)) u27 27) u91 91),(R Xqt u40 40),(R Xqt u40 40)⟩,⟨Xii,(R (R Xwd u64 64) u128 128),Xii,Xii⟩,⟨Xqu,(R (R (zp false [51,54,63] [] 0 0 (by decide)) u64 64) u128 128),Xqu,Xqu⟩⟩⟩⟩,⟨⟨⟨⟨Xij,Xwe,Xij,Xij⟩,⟨Xby,(R (R (zp true [11,26,31] [] 0 0 (by decide)) u27 27) u91 91),Xby,Xby⟩,⟨Xqv,(R (R (zp true [26,55,62] [] 0 0 (by decide)) u27 27) u91 91),Xqv,Xqv⟩,⟨Xik,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),Xik,Xik⟩⟩,⟨⟨Xqw,(zb 55 0 (by decide)),Xqw,Xqw⟩,⟨(R (R Xqx u26 26) u29 29),(R (R (R (zp true [13,26,31] [] 0 0 (by decide)) u27 27) u78 78) u91 91),(R (R Xqx u26 26) u29 29),(R (R Xqx u26 26) u29 29)⟩,⟨Xil,(zp false [3,29] [40] 1 0 (by decide)),Xil,Xil⟩,⟨(R u104 Xqy 104),(zp false [6,17,54] [] 0 0 (by decide)),(R u104 Xqy 104),(R u104 Xqy 104)⟩⟩,⟨⟨(R Xqz u26 26),(R (R (zp true [14,26] [16] 0 0 (by decide)) u27 27) u91 91),(R Xqz u26 26),(R Xqz u26 26)⟩,⟨(R (R XqA u22 22) u26 26),(R (R (zp true [14,26,35] [] 0 0 (by decide)) u27 27) u91 91),(R (R XqA u22 22) u26 26),(R (R XqA u22 22) u26 26)⟩,⟨XqB,(R (R Xwf u64 64) u128 128),XqB,XqB⟩,⟨(R Xim u128 128),(R Xwg u16 16),(R Xim u128 128),(R Xim u128 128)⟩⟩,⟨⟨Xin,(zp true [31,41] [32] 0 1 (by decide)),Xin,Xin⟩,⟨XqC,(zp true [19,55,59] [] 0 0 (by decide)),XqC,XqC⟩,⟨Xio,(R (R (R Xwh u64 64) u88 88) u128 128),Xio,Xio⟩,⟨XqD,(R (R (zp false [20,51,63] [] 0 0 (by decide)) u64 64) u128 128),XqD,XqD⟩⟩⟩,⟨⟨⟨Xip,Xwi,Xip,Xip⟩,⟨XqE,(zp true [11,31,59] [] 0 0 (by decide)),XqE,XqE⟩,⟨(R u104 Xiq 104),(zp true [31,38,55] [] 0 0 (by decide)),(R u104 Xiq 104),(R u104 Xiq 104)⟩,⟨Xir,(R (R Xwj u64 64) u128 128),Xir,Xir⟩⟩,⟨⟨(R XqF u22 22),Xwk,(R XqF u22 22),(R XqF u22 22)⟩,⟨(R u90 Xbz 90),(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),(R u90 Xbz 90),(R u90 Xbz 90)⟩,⟨Xis,(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),Xis,Xis⟩,⟨(R Xit u26 26),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R Xit u26 26),(R Xit u26 26)⟩⟩,⟨⟨Xiu,(zp true [19,55] [32] 0 1 (by decide)),Xiu,Xiu⟩,⟨(R u93 XbA 93),(zp true [14,35,47] [] 0 0 (by decide)),(R u93 XbA 93),(R u93 XbA 93)⟩,⟨Xiv,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),Xiv,Xiv⟩,⟨(R u109 (R u93 Xiw 93) 109),(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),(R u109 (R u93 Xiw 93) 109),(R u109 (R u93 Xiw 93) 109)⟩⟩,⟨⟨(R u49 XqG 49),(zp true [37,47] [32] 0 1 (by decide)),(R u49 XqG 49),(R u49 XqG 49)⟩,⟨XqH,(R (zp true [21,37,47] [] 0 0 (by decide)) u22 22),XqH,XqH⟩,⟨Xix,(R (R Xwl u64 64) u128 128),Xix,Xix⟩,⟨Xiy,(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),Xiy,Xiy⟩⟩⟩,⟨⟨⟨Xiz,(zb 42 2 (by decide)),Xiz,Xiz⟩,⟨(R XqI u88 88),Xwm,(R XqI u88 88),(R XqI u88 88)⟩,⟨(R u109 XiA 109),(zp true [38,41,55] [] 0 0 (by decide)),(R u109 XiA 109),(R u109 XiA 109)⟩,⟨(R u23 XiB 23),(R (R (zp false [3,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R u23 XiB 23),(R u23 XiB 23)⟩⟩,⟨⟨(R u72 XqJ 72),Xwn,(R u72 XqJ 72),(R u72 XqJ 72)⟩,⟨(R (R XqK u26 26) u27 27),(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),(R (R XqK u26 26) u27 27),(R (R XqK u26 26) u27 27)⟩,⟨XiC,Xwo,XiC,XiC⟩,⟨(R u90 XiD 90),(R (R Xwp u16 16) u88 88),(R u90 XiD 90),(R u90 XiD 90)⟩⟩,⟨⟨XiE,(R (R (zp true [26,38] [32] 0 1 (by decide)) u27 27) u91 91),XiE,XiE⟩,⟨XqL,(R (R (zp true [19,26,37] [] 0 0 (by decide)) u27 27) u91 91),XqL,XqL⟩,⟨XiF,Xwq,XiF,XiF⟩,⟨(R XiG u128 128),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),(R XiG u128 128),(R XiG u128 128)⟩⟩,⟨⟨(R u90 XqM 90),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R u90 XqM 90),(R u90 XqM 90)⟩,⟨XqN,(R (R (zp true [26,31,62] [] 0 0 (by decide)) u27 27) u91 91),XqN,XqN⟩,⟨XiH,(R (R (zp false [30,63] [46] 0 1 (by decide)) u64 64) u128 128),XiH,XiH⟩,⟨XiI,(R (R Xwr u64 64) u128 128),XiI,XiI⟩⟩⟩,⟨⟨⟨(R XiJ u8 8),Xws,(R XiJ u8 8),(R XiJ u8 8)⟩,⟨(R u23 XqO 23),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R u23 XqO 23),(R u23 XqO 23)⟩,⟨XqP,(zp false [3,5] [40] 1 0 (by decide)),XqP,XqP⟩,⟨(R XiK u87 87),(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),(R XiK u87 87),(R XiK u87 87)⟩⟩,⟨⟨XqQ,(R (R (R (zp true [13,26] [16] 0 0 (by decide)) u27 27) u78 78) u91 91),XqQ,XqQ⟩,⟨(R u93 XbB 93),(R (zp true [13,61,62] [] 0 0 (by decide)) u78 78),(R u93 XbB 93),(R u93 XbB 93)⟩,⟨XqR,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),XqR,XqR⟩,⟨XqS,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u88 88),XqS,XqS⟩⟩,⟨⟨XqT,(R (R (zp true [26,59] [32] 0 1 (by decide)) u27 27) u91 91),XqT,XqT⟩,⟨XiL,(zp true [19,35,37] [] 0 0 (by decide)),XiL,XiL⟩,⟨XqU,(R (R (zp false [18,63] [40] 1 0 (by decide)) u64 64) u128 128),XqU,XqU⟩,⟨XqV,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),XqV,XqV⟩⟩,⟨⟨XbC,(zp true [11,14,35] [] 0 0 (by decide)),XbC,XbC⟩,⟨(R u104 XqW 104),(R (R (zp true [26,38,47] [] 0 0 (by decide)) u27 27) u91 91),(R u104 XqW 104),(R u104 XqW 104)⟩,⟨XiM,(R (R (zp false [53,63] [40] 1 0 (by decide)) u64 64) u128 128),XiM,XiM⟩,(zb 24 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨XiN,(zb 33 0 (by decide)),XiN,XiN⟩,⟨XqX,(R (R Xwt u27 27) u91 91),XqX,XqX⟩,⟨XiO,(zp true [31,35,37] [] 0 0 (by decide)),XiO,XiO⟩,⟨(R XiP u22 22),(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),(R XiP u22 22),(R XiP u22 22)⟩⟩,⟨⟨XiQ,Xwu,XiQ,XiQ⟩,⟨(R u90 XbD 90),(R (R (R (zp true [13,26,41] [] 0 0 (by decide)) u27 27) u78 78) u91 91),(R u90 XbD 90),(R u90 XbD 90)⟩,⟨XqY,(zp false [3,53] [40] 1 0 (by decide)),XqY,XqY⟩,⟨XqZ,(R (zp false [6,23,27] [] 0 0 (by decide)) u88 88),XqZ,XqZ⟩⟩,⟨⟨(R u90 XiR 90),(zp true [14,35] [32] 0 1 (by decide)),(R u90 XiR 90),(R u90 XiR 90)⟩,⟨(R u93 (R u90 XiS 90) 93),(R (R Xwv u27 27) u91 91),(R u93 (R u90 XiS 90) 93),(R u93 (R u90 XiS 90) 93)⟩,⟨XiT,(R (R Xww u16 16) u88 88),XiT,XiT⟩,⟨Xra,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),Xra,Xra⟩⟩,⟨⟨(R u72 Xrb 72),(zp true [31,59] [16] 1 0 (by decide)),(R u72 Xrb 72),(R u72 Xrb 72)⟩,⟨Xrc,(R (R (R (zp true [21,26,35] [] 0 0 (by decide)) u22 22) u27 27) u91 91),Xrc,Xrc⟩,⟨XiU,(zp false [24,33] [40] 1 0 (by decide)),XiU,XiU⟩,⟨XiV,(R (zp false [23,27,29] [] 0 0 (by decide)) u88 88),XiV,XiV⟩⟩⟩,⟨⟨⟨XiW,(zb 38 1 (by decide)),XiW,XiW⟩,⟨(R u93 Xrd 93),(zp true [11,35,55] [] 0 0 (by decide)),(R u93 Xrd 93),(R u93 Xrd 93)⟩,⟨(R u104 (R u72 Xre 72) 104),(zp true [31,41,55] [] 0 0 (by decide)),(R u104 (R u72 Xre 72) 104),(R u104 (R u72 Xre 72) 104)⟩,⟨XiX,(R (R Xwx u64 64) u128 128),XiX,XiX⟩⟩,⟨⟨(R u72 Xrf 72),XbE,(R u72 Xrf 72),(R u72 Xrf 72)⟩,⟨(R u90 XbF 90),(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),(R u90 XbF 90),(R u90 XbF 90)⟩,⟨XiY,(zp false [5,33] [40] 1 0 (by decide)),XiY,XiY⟩,⟨(R u90 XiZ 90),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),(R u90 XiZ 90),(R u90 XiZ 90)⟩⟩,⟨⟨Xja,(R (R (R (zp true [21,26] [32] 0 1 (by decide)) u22 22) u27 27) u91 91),Xja,Xja⟩,⟨(R (R XbG u87 87) u91 91),(zp true [14,41,47] [] 0 0 (by decide)),(R (R XbG u87 87) u91 91),(R (R XbG u87 87) u91 91)⟩,⟨(R (R (R Xjb u16 16) u40 40) u64 64),(R (R (R Xwy u16 16) u64 64) u128 128),(R (R (R Xjb u16 16) u40 40) u64 64),(R (R (R Xjb u16 16) u40 40) u64 64)⟩,⟨Xrg,(R (R (R (zp false [15,54,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),Xrg,Xrg⟩⟩,⟨⟨(R u113 Xrh 113),(zp true [41,47] [32] 0 1 (by decide)),(R u113 Xrh 113),(R u113 Xrh 113)⟩,⟨Xri,(R (zp true [21,41,59] [] 0 0 (by decide)) u22 22),Xri,Xri⟩,⟨Xjc,(zp false [29,51] [40] 1 0 (by decide)),Xjc,Xjc⟩,⟨Xjd,(R (zp false [23,54,57] [] 0 0 (by decide)) u88 88),Xjd,Xjd⟩⟩⟩,⟨⟨⟨Xje,(zb 44 4 (by decide)),Xje,Xje⟩,⟨(R u23 Xrj 23),(zp true [11,55,62] [] 0 0 (by decide)),(R u23 Xrj 23),(R u23 Xrj 23)⟩,⟨Xjf,(zp true [38,47,62] [] 0 0 (by decide)),Xjf,Xjf⟩,⟨Xrk,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),Xrk,Xrk⟩⟩,⟨⟨(R u72 Xrl 72),(R (R (zp true [11,26] [16] 0 0 (by decide)) u27 27) u91 91),(R u72 Xrl 72),(R u72 Xrl 72)⟩,⟨(R u90 XbH 90),(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),(R u90 XbH 90),(R u90 XbH 90)⟩,⟨Xjg,Xwz,Xjg,Xjg⟩,⟨Xjh,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),Xjh,Xjh⟩⟩,⟨⟨Xji,(R (R (zp true [26,41] [32] 0 1 (by decide)) u27 27) u91 91),Xji,Xji⟩,⟨(R Xrm u128 128),(R (R (zp true [19,26,55] [] 0 0 (by decide)) u27 27) u91 91),(R Xrm u128 128),(R Xrm u128 128)⟩,⟨Xrn,XwA,Xrn,Xrn⟩,⟨Xjj,XwB,Xjj,Xjj⟩⟩,⟨⟨Xro,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Xro,Xro⟩,⟨Xrp,(R (R (zp true [26,35,47] [] 0 0 (by decide)) u27 27) u91 91),Xrp,Xrp⟩,⟨Xjk,(zp false [33,54] [40] 1 0 (by decide)),Xjk,Xjk⟩,⟨Xjl,(R (R XwC u64 64) u128 128),Xjl,Xjl⟩⟩⟩,⟨⟨⟨(R u72 Xrq 72),(zb 51 2 (by decide)),(R u72 Xrq 72),(R u72 Xrq 72)⟩,⟨(R u23 XbI 23),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R u23 XbI 23),(R u23 XbI 23)⟩,⟨Xjm,(zp false [3,9] [40] 1 0 (by decide)),Xjm,Xjm⟩,⟨Xjn,(R (R (zp false [5,29,63] [] 0 0 (by decide)) u64 64) u128 128),Xjn,Xjn⟩⟩,⟨⟨Xjo,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Xjo,Xjo⟩,⟨(R u93 Xrr 93),XwD,(R u93 Xrr 93),(R u93 Xrr 93)⟩,⟨Xjp,(R XwE u88 88),Xjp,Xjp⟩,⟨(R Xjq u64 64),(R (R XwF u16 16) u88 88),(R Xjq u64 64),(R Xjq u64 64)⟩⟩,⟨⟨(R Xjr u16 16),(R (R (zp true [26,61] [32] 0 1 (by decide)) u27 27) u91 91),(R Xjr u16 16),(R Xjr u16 16)⟩,⟨Xrs,(zp true [19,37,41] [] 0 0 (by decide)),Xrs,Xrs⟩,⟨Xrt,(R (R (zp false [20,63] [46] 0 1 (by decide)) u64 64) u128 128),Xrt,Xrt⟩,⟨Xru,(R (R (R XwG u64 64) u88 88) u128 128),Xru,Xru⟩⟩,⟨⟨Xrv,(zp true [11,14,61] [] 0 0 (by decide)),Xrv,Xrv⟩,⟨(R u104 Xjs 104),(R (R (zp true [26,38,62] [] 0 0 (by decide)) u27 27) u91 91),(R u104 Xjs 104),(R u104 Xjs 104)⟩,⟨Xjt,(R (R XwH u64 64) u128 128),Xjt,Xjt⟩,(zb 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xju,XwI,Xju,Xju⟩,⟨XbJ,XwJ,XbJ,XbJ⟩,⟨Xrw,(R (R XwK u27 27) u91 91),Xrw,Xrw⟩,⟨Xjv,(R (R (zp false [3,5,63] [] 0 0 (by decide)) u64 64) u128 128),Xjv,Xjv⟩⟩,⟨⟨(R u72 Xrx 72),XwL,(R u72 Xrx 72),(R u72 Xrx 72)⟩,⟨(R u23 XbK 23),(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),(R u23 XbK 23),(R u23 XbK 23)⟩,⟨Xjw,(zp false [3,18] [40] 1 0 (by decide)),Xjw,Xjw⟩,⟨(R (R Xjx u40 40) u64 64),(R (zp false [6,9,23] [] 0 0 (by decide)) u88 88),(R (R Xjx u40 40) u64 64),(R (R Xjx u40 40) u64 64)⟩⟩,⟨⟨Xry,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Xry,Xry⟩,⟨(R u93 XbL 93),(R (zp true [14,21,31] [] 0 0 (by decide)) u22 22),(R u93 XbL 93),(R u93 XbL 93)⟩,⟨Xjy,(zp false [9,33] [40] 1 0 (by decide)),Xjy,Xjy⟩,⟨Xrz,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),Xrz,Xrz⟩⟩,⟨⟨(R Xjz u16 16),(zp true [31,35] [16] 1 0 (by decide)),(R Xjz u16 16),(R Xjz u16 16)⟩,⟨XjA,(zp true [19,41,59] [] 0 0 (by decide)),XjA,XjA⟩,⟨XjB,(R XwM u88 88),XjB,XjB⟩,⟨XaU,(zp false [18,54,57] [] 0 0 (by decide)),XaU,XaU⟩⟩⟩,⟨⟨⟨XrA,(zb 35 1 (by decide)),XrA,XrA⟩,⟨XrB,(R (R XwN u27 27) u91 91),XrB,XrB⟩,⟨(R u104 (R u72 XrC 72) 104),(zp true [31,37,41] [] 0 0 (by decide)),(R u104 (R u72 XrC 72) 104),(R u104 (R u72 XrC 72) 104)⟩,⟨XjC,XwO,XjC,XjC⟩⟩,⟨⟨XjD,(zb 57 4 (by decide)),XjD,XjD⟩,⟨(R u90 XrD 90),(R (R (R (zp true [13,26,62] [] 0 0 (by decide)) u27 27) u78 78) u91 91),(R u90 XrD 90),(R u90 XrD 90)⟩,⟨XrE,(R (R (zp false [3,63] [40] 1 0 (by decide)) u64 64) u128 128),XrE,XrE⟩,⟨XrF,(R (R XwP u64 64) u128 128),XrF,XrF⟩⟩,⟨⟨(R XjE u78 78),(R (R (zp true [19,26] [32] 0 0 (by decide)) u27 27) u91 91),(R XjE u78 78),(R XjE u78 78)⟩,⟨XrG,(zp true [14,31,35] [] 0 0 (by decide)),XrG,XrG⟩,⟨(R u45 XjF 45),(R XwQ u16 16),(R u45 XjF 45),(R u45 XjF 45)⟩,⟨XjG,(R (R (R XwR u16 16) u64 64) u128 128),XjG,XjG⟩⟩,⟨⟨XjH,(zp true [35,37] [32] 0 1 (by decide)),XjH,XjH⟩,⟨XrH,(R (R (R (zp true [21,26,55] [] 0 0 (by decide)) u22 22) u27 27) u91 91),XrH,XrH⟩,⟨XjI,(zp false [27,29] [40] 1 0 (by decide)),XjI,XjI⟩,⟨XrI,(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),XrI,XrI⟩⟩⟩,⟨⟨⟨XjJ,(zb 41 0 (by decide)),XjJ,XjJ⟩,⟨XrJ,(zp true [11,38,55] [] 0 0 (by decide)),XrJ,XrJ⟩,⟨(R u104 (R u72 XrK 72) 104),(zp true [31,55,62] [] 0 0 (by decide)),(R u104 (R u72 XrK 72) 104),(R u104 (R u72 XrK 72) 104)⟩,⟨XrL,(zp false [3,27,30] [] 0 0 (by decide)),XrL,XrL⟩⟩,⟨⟨(R u23 XjK 23),XwS,(R u23 XjK 23),(R u23 XjK 23)⟩,⟨(R u90 XbM 90),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R u90 XbM 90),(R u90 XbM 90)⟩,⟨XjL,(zp false [5,57] [40] 1 0 (by decide)),XjL,XjL⟩,⟨(R u90 XjM 90),(R (R (zp false [9,29,63] [] 0 0 (by decide)) u64 64) u128 128),(R u90 XjM 90),(R u90 XjM 90)⟩⟩,⟨⟨(R XjN u16 16),(R (R (zp true [26,31] [32] 0 0 (by decide)) u27 27) u91 91),(R XjN u16 16),(R XjN u16 16)⟩,⟨XbN,(zp true [14,55,61] [] 0 0 (by decide)),XbN,XbN⟩,⟨XrM,(zp false [17,29] [40] 1 0 (by decide)),XrM,XrM⟩,⟨(R XjO u64 64),XwT,(R XjO u64 64),(R XjO u64 64)⟩⟩,⟨⟨(R (R XjP u22 22) u26 26),(zp true [47,55] [32] 0 1 (by decide)),(R (R XjP u22 22) u26 26),(R (R XjP u22 22) u26 26)⟩,⟨XjQ,(R (R (zp true [26,31,37] [] 0 0 (by decide)) u27 27) u91 91),XjQ,XjQ⟩,⟨XrN,(R (R XwU u64 64) u128 128),XrN,XrN⟩,⟨XjR,(zp false [27,29,30] [] 0 0 (by decide)),XjR,XjR⟩⟩⟩,⟨⟨⟨XrO,XwV,XrO,XrO⟩,⟨(R u23 XbO 23),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R u23 XbO 23),(R u23 XbO 23)⟩,⟨XrP,(zp true [41,55,62] [] 0 0 (by decide)),XrP,XrP⟩,⟨XrQ,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),XrQ,XrQ⟩⟩,⟨⟨(R u72 XrR 72),(zp true [11,35] [32] 0 1 (by decide)),(R u72 XrR 72),(R u72 XrR 72)⟩,⟨XrS,(R (zp true [13,47,61] [] 0 0 (by decide)) u78 78),XrS,XrS⟩,⟨XjS,(zp false [6,33] [40] 1 0 (by decide)),XjS,XjS⟩,⟨XjT,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),XjT,XjT⟩⟩,⟨⟨XrT,(R (R (zp true [26,55] [16] 0 0 (by decide)) u27 27) u91 91),XrT,XrT⟩,⟨(R u49 XrU 49),(zp true [19,31,37] [] 0 0 (by decide)),(R u49 XrU 49),(R u49 XrU 49)⟩,⟨XjU,(zp false [18,30] [40] 1 0 (by decide)),XjU,XjU⟩,⟨(R XjV u64 64),(zp false [17,33,54] [] 0 0 (by decide)),(R XjV u64 64),(R XjV u64 64)⟩⟩,⟨⟨(R XjW u87 87),(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),(R XjW u87 87),(R XjW u87 87)⟩,⟨(R XrV u40 40),(R (R XwW u27 27) u91 91),(R XrV u40 40),(R XrV u40 40)⟩,⟨XjX,(zp false [51,54] [40] 1 0 (by decide)),XjX,XjX⟩,⟨XrW,(R (R (zp false [33,53,63] [] 0 0 (by decide)) u64 64) u128 128),XrW,XrW⟩⟩⟩⟩,⟨⟨⟨⟨XjY,XwX,XjY,XjY⟩,⟨XbP,(R (zp true [11,21,41] [] 0 0 (by decide)) u22 22),XbP,XbP⟩,⟨(R XrX u40 40),(R (R XwY u27 27) u91 91),(R XrX u40 40),(R XrX u40 40)⟩,⟨XjZ,(R (R (zp false [3,6,63] [] 0 0 (by decide)) u64 64) u128 128),XjZ,XjZ⟩⟩,⟨⟨(R u72 XrY 72),(zb 53 4 (by decide)),(R u72 XrY 72),(R u72 XrY 72)⟩,⟨(R (R (R XbQ u26 26) u27 27) u29 29),(R (R (zp true [13,21,41] [] 0 0 (by decide)) u22 22) u78 78),(R (R (R XbQ u26 26) u27 27) u29 29),(R (R (R XbQ u26 26) u27 27) u29 29)⟩,⟨XrZ,(R XwZ u88 88),XrZ,XrZ⟩,⟨(R (R Xsa u40 40) u64 64),(R Xxa u16 16),(R (R Xsa u40 40) u64 64),(R (R Xsa u40 40) u64 64)⟩⟩,⟨⟨Xsb,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),Xsb,Xsb⟩,⟨(R (R (R Xsc u22 22) u26 26) u29 29),(R (zp true [14,21,59] [] 0 0 (by decide)) u22 22),(R (R (R Xsc u22 22) u26 26) u29 29),(R (R (R Xsc u22 22) u26 26) u29 29)⟩,⟨Xsd,(zp false [9,54] [40] 1 0 (by decide)),Xsd,Xsd⟩,⟨(R Xka u128 128),(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),(R Xka u128 128),(R Xka u128 128)⟩⟩,⟨⟨Xse,(zp true [31,38] [16] 1 0 (by decide)),Xse,Xse⟩,⟨Xkb,Xxb,Xkb,Xkb⟩,⟨Xkc,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),Xkc,Xkc⟩,⟨Xsf,(R (R (R (zp false [20,23,63] [] 0 0 (by decide)) u64 64) u88 88) u128 128),Xsf,Xsf⟩⟩⟩,⟨⟨⟨Xsg,(zb 35 5 (by decide)),Xsg,Xsg⟩,⟨(R Xsh u88 88),(zp true [11,31,41] [] 0 0 (by decide)),(R Xsh u88 88),(R Xsh u88 88)⟩,⟨(R u104 Xkd 104),(zp true [31,37,62] [] 0 0 (by decide)),(R u104 Xkd 104),(R u104 Xkd 104)⟩,⟨Xke,Xxc,Xke,Xke⟩⟩,⟨⟨(R (R Xsi u8 8) u22 22),(zb 59 0 (by decide)),(R (R Xsi u8 8) u22 22),(R (R Xsi u8 8) u22 22)⟩,⟨(R u90 Xsj 90),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R u90 Xsj 90),(R u90 Xsj 90)⟩,⟨Xkf,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Xkf,Xkf⟩,⟨Xkg,(zp false [6,51,54] [] 0 0 (by decide)),Xkg,Xkg⟩⟩,⟨⟨Xkh,(zp true [19,47] [16] 1 0 (by decide)),Xkh,Xkh⟩,⟨(R u23 XbR 23),(zp true [14,31,47] [] 0 0 (by decide)),(R u23 XbR 23),(R u23 XbR 23)⟩,⟨(R u109 Xki 109),(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),(R u109 Xki 109),(R u109 Xki 109)⟩,⟨Xkj,(R (R (R Xxd u16 16) u64 64) u128 128),Xkj,Xkj⟩⟩,⟨⟨(R u72 Xsk 72),(zp true [35,61] [32] 0 1 (by decide)),(R u72 Xsk 72),(R u72 Xsk 72)⟩,⟨Xsl,(R (zp true [21,35,55] [] 0 0 (by decide)) u22 22),Xsl,Xsl⟩,⟨Xkk,(zp false [27,53] [40] 1 0 (by decide)),Xkk,Xkk⟩,⟨Xsm,(R (R (R (zp false [23,30,63] [] 0 0 (by decide)) u64 64) u88 88) u128 128),Xsm,Xsm⟩⟩⟩,⟨⟨⟨Xsn,Xxe,Xsn,Xsn⟩,⟨(R XbS u88 88),(zp true [11,41,59] [] 0 0 (by decide)),(R XbS u88 88),(R XbS u88 88)⟩,⟨(R u109 Xkl 109),(zp true [37,41,61] [] 0 0 (by decide)),(R u109 Xkl 109),(R u109 Xkl 109)⟩,⟨(R u23 Xso 23),(R (R (zp false [3,30,63] [] 0 0 (by decide)) u64 64) u128 128),(R u23 Xso 23),(R u23 Xso 23)⟩⟩,⟨⟨(R u72 Xsp 72),Xxf,(R u72 Xsp 72),(R u72 Xsp 72)⟩,⟨XbT,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),XbT,XbT⟩,⟨Xkm,(zp false [6,17] [40] 1 0 (by decide)),Xkm,Xkm⟩,⟨Xsq,(R (R (zp false [9,51,63] [] 0 0 (by decide)) u64 64) u128 128),Xsq,Xsq⟩⟩,⟨⟨(R Xkn u16 16),(R (R (zp true [26,37] [16] 0 0 (by decide)) u27 27) u91 91),(R Xkn u16 16),(R Xkn u16 16)⟩,⟨(R (R XbU u16 16) u64 64),(R (zp true [19,21,59] [] 0 0 (by decide)) u22 22),(R (R XbU u16 16) u64 64),(R (R XbU u16 16) u64 64)⟩,⟨Xsr,Xxg,Xsr,Xsr⟩,⟨Xss,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),Xss,Xss⟩⟩,⟨⟨Xst,(zp true [55,62] [32] 0 1 (by decide)),Xst,Xst⟩,⟨Xko,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u27 27) u91 91),Xko,Xko⟩,⟨Xkp,Xxh,Xkp,Xkp⟩,⟨Xkq,(R (R (zp false [27,53,63] [] 0 0 (by decide)) u64 64) u128 128),Xkq,Xkq⟩⟩⟩,⟨⟨⟨Xsu,Xxi,Xsu,Xsu⟩,⟨(R u23 Xsv 23),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u23 Xsv 23),(R u23 Xsv 23)⟩,⟨Xkr,(zp true [47,59,62] [] 0 0 (by decide)),Xkr,Xkr⟩,⟨Xks,(zp false [5,17,33] [] 0 0 (by decide)),Xks,Xks⟩⟩,⟨⟨(R (R u72 Xsw 72) u88 88),(zp true [11,61] [32] 0 1 (by decide)),(R (R u72 Xsw 72) u88 88),(R (R u72 Xsw 72) u88 88)⟩,⟨(R u93 Xsx 93),(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),(R u93 Xsx 93),(R u93 Xsx 93)⟩,⟨Xkt,(R (R (zp false [6,63] [40] 1 0 (by decide)) u64 64) u128 128),Xkt,Xkt⟩,⟨Xku,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),Xku,Xku⟩⟩,⟨⟨(R u109 (R u93 Xkv 93) 109),(R (R (zp true [26,59] [16] 0 0 (by decide)) u27 27) u91 91),(R u109 (R u93 Xkv 93) 109),(R u109 (R u93 Xkv 93) 109)⟩,⟨Xkw,(zp true [19,31,55] [] 0 0 (by decide)),Xkw,Xkw⟩,⟨(R u113 Xkx 113),(zp false [18,53] [40] 1 0 (by decide)),(R u113 Xkx 113),(R u113 Xkx 113)⟩,⟨(R Xky u128 128),(R (R (zp false [17,54,63] [] 0 0 (by decide)) u64 64) u128 128),(R Xky u128 128),(R Xky u128 128)⟩⟩,⟨⟨Xkz,(R (zp true [11,14,21] [] 0 0 (by decide)) u22 22),Xkz,Xkz⟩,⟨(R u104 XkA 104),(R (R (zp true [26,37,61] [] 0 0 (by decide)) u27 27) u91 91),(R u104 XkA 104),(R u104 XkA 104)⟩,⟨XkB,(zp false [53,54] [40] 1 0 (by decide)),XkB,XkB⟩,⟨XkC,(R (R (zp false [51,57,63] [] 0 0 (by decide)) u64 64) u128 128),XkC,XkC⟩⟩⟩⟩,⟨⟨⟨⟨XkD,Xxj,XkD,XkD⟩,⟨Xsy,(R (R (zp true [11,26,35] [] 0 0 (by decide)) u27 27) u91 91),Xsy,Xsy⟩,⟨(R u104 Xsz 104),(R (R Xxk u27 27) u91 91),(R u104 Xsz 104),(R u104 Xsz 104)⟩,⟨XsA,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),XsA,XsA⟩⟩,⟨⟨XsB,(zb 55 1 (by decide)),XsB,XsB⟩,⟨(R u93 (R u90 XbV 90) 93),(R (R (R (zp true [13,26,35] [] 0 0 (by decide)) u27 27) u78 78) u91 91),(R u93 (R u90 XbV 90) 93),(R u93 (R u90 XbV 90) 93)⟩,⟨XsC,(zp false [3,33] [40] 1 0 (by decide)),XsC,XsC⟩,⟨(R u104 XkE 104),(R (R (zp false [6,17,63] [] 0 0 (by decide)) u64 64) u128 128),(R u104 XkE 104),(R u104 XkE 104)⟩⟩,⟨⟨(R XsD u26 26),(R (R (zp true [14,26] [16] 1 0 (by decide)) u27 27) u91 91),(R XsD u26 26),(R XsD u26 26)⟩,⟨(R u93 (R u90 XsE 90) 93),(R (R Xxl u27 27) u91 91),(R u93 (R u90 XsE 90) 93),(R u93 (R u90 XsE 90) 93)⟩,⟨XkF,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),XkF,XkF⟩,⟨(R XkG u128 128),(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),(R XkG u128 128),(R XkG u128 128)⟩⟩,⟨⟨XkH,(zp true [31,47] [32] 0 1 (by decide)),XkH,XkH⟩,⟨XsF,(zp true [19,55,61] [] 0 0 (by decide)),XsF,XsF⟩,⟨XsG,(zp false [24,27] [40] 1 0 (by decide)),XsG,XsG⟩,⟨XsH,(zp false [20,54,57] [] 0 0 (by decide)),XsH,XsH⟩⟩⟩,⟨⟨⟨XsI,(zb 37 2 (by decide)),XsI,XsI⟩,⟨(R (R XsJ u22 22) u29 29),(zp true [11,31,62] [] 0 0 (by decide)),(R (R XsJ u22 22) u29 29),(R (R XsJ u22 22) u29 29)⟩,⟨(R u104 XsK 104),(zp true [31,38,61] [] 0 0 (by decide)),(R u104 XsK 104),(R u104 XsK 104)⟩,⟨XkI,(R Xxm u88 88),XkI,XkI⟩⟩,⟨⟨(R (R XsL u8 8) u22 22),(zb 59 3 (by decide)),(R (R XsL u8 8) u22 22),(R (R XsL u8 8) u22 22)⟩,⟨(R u90 XsM 90),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R u90 XsM 90),(R u90 XsM 90)⟩,⟨XkJ,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),XkJ,XkJ⟩,⟨(R XkK u26 26),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),(R XkK u26 26),(R XkK u26 26)⟩⟩,⟨⟨XkL,(zp true [19,61] [32] 0 0 (by decide)),XkL,XkL⟩,⟨(R u93 XbW 93),(zp true [14,35,61] [] 0 0 (by decide)),(R u93 XbW 93),(R u93 XbW 93)⟩,⟨(R (R XsN u40 40) u64 64),(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),(R (R XsN u40 40) u64 64),(R (R XsN u40 40) u64 64)⟩,⟨(R u109 (R u93 XkM 93) 109),(R (R (R (zp false [15,51,63] [] 0 0 (by decide)) u16 16) u64 64) u128 128),(R u109 (R u93 XkM 93) 109),(R u109 (R u93 XkM 93) 109)⟩⟩,⟨⟨(R u49 XsO 49),(zp true [37,61] [32] 0 1 (by decide)),(R u49 XsO 49),(R u49 XsO 49)⟩,⟨(R u104 XsP 104),(R (zp true [21,37,59] [] 0 0 (by decide)) u22 22),(R u104 XsP 104),(R u104 XsP 104)⟩,⟨XsQ,(R (R Xxn u64 64) u128 128),XsQ,XsQ⟩,⟨XsR,(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),XsR,XsR⟩⟩⟩,⟨⟨⟨XsS,(zb 42 5 (by decide)),XsS,XsS⟩,⟨XsT,(zp true [11,47,62] [] 0 0 (by decide)),XsT,XsT⟩,⟨XkN,(zp true [38,41,61] [] 0 0 (by decide)),XkN,XkN⟩,⟨XsU,(R (R (zp false [3,57,63] [] 0 0 (by decide)) u64 64) u128 128),XsU,XsU⟩⟩,⟨⟨(R u72 XsV 72),Xxo,(R u72 XsV 72),(R u72 XsV 72)⟩,⟨(R (R XsW u26 26) u27 27),(R (zp true [13,38,61] [] 0 0 (by decide)) u78 78),(R (R XsW u26 26) u27 27),(R (R XsW u26 26) u27 27)⟩,⟨XkO,Xxp,XkO,XkO⟩,⟨XkP,(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),XkP,XkP⟩⟩,⟨⟨XsX,(R (R (zp true [26,41] [16] 0 0 (by decide)) u27 27) u91 91),XsX,XsX⟩,⟨XbX,(R (R (zp true [19,26,38] [] 0 0 (by decide)) u27 27) u91 91),XbX,XbX⟩,⟨XsY,(zp false [17,57] [40] 1 0 (by decide)),XsY,XsY⟩,⟨(R XkQ u128 128),(R (R (R Xxq u64 64) u88 88) u128 128),(R XkQ u128 128),(R XkQ u128 128)⟩⟩,⟨⟨(R u90 XkR 90),(R (R (zp true [11,13,21] [] 0 0 (by decide)) u22 22) u78 78),(R u90 XkR 90),(R u90 XkR 90)⟩,⟨XkS,(R (R (zp true [26,35,37] [] 0 0 (by decide)) u27 27) u91 91),XkS,XkS⟩,⟨XkT,(zp false [33,51] [40] 1 0 (by decide)),XkT,XkT⟩,⟨XsZ,(R (R Xxr u64 64) u128 128),XsZ,XsZ⟩⟩⟩,⟨⟨⟨(R Xta u8 8),(zb 48 5 (by decide)),(R Xta u8 8),(R Xta u8 8)⟩,⟨(R u23 Xtb 23),(R (zp true [13,14,61] [] 0 0 (by decide)) u78 78),(R u23 Xtb 23),(R u23 Xtb 23)⟩,⟨XkU,Xxs,XkU,XkU⟩,⟨(R XkV u87 87),(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),(R XkV u87 87),(R XkV u87 87)⟩⟩,⟨⟨Xtc,(R (R (R (zp true [13,26] [16] 1 0 (by decide)) u27 27) u78 78) u91 91),Xtc,Xtc⟩,⟨(R u93 XbY 93),(R (R Xxt u27 27) u91 91),(R u93 XbY 93),(R u93 XbY 93)⟩,⟨XkW,(zp false [9,17] [40] 1 0 (by decide)),XkW,XkW⟩,⟨XkX,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),XkX,XkX⟩⟩,⟨⟨XkY,(R (R (zp true [26,61] [16] 0 0 (by decide)) u27 27) u91 91),XkY,XkY⟩,⟨Xtd,(zp true [19,35,38] [] 0 0 (by decide)),Xtd,Xtd⟩,⟨XkZ,(R (R Xxu u64 64) u128 128),XkZ,XkZ⟩,⟨XbE,(R Xxv u88 88),XbE,XbE⟩⟩,⟨⟨XbZ,(zp true [11,14,47] [] 0 0 (by decide)),XbZ,XbZ⟩,⟨(R u104 Xla 104),(R (R (zp true [26,38,55] [] 0 0 (by decide)) u27 27) u91 91),(R u104 Xla 104),(R u104 Xla 104)⟩,⟨Xte,(R (R Xxw u64 64) u128 128),Xte,Xte⟩,(zb 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xtf,(zb 33 2 (by decide)),Xtf,Xtf⟩,⟨Xtg,(R (R Xxx u27 27) u91 91),Xtg,Xtg⟩,⟨Xlb,(zp true [31,35,38] [] 0 0 (by decide)),Xlb,Xlb⟩,⟨(R Xth u22 22),(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),(R Xth u22 22),(R Xth u22 22)⟩⟩,⟨⟨Xti,(zb 55 4 (by decide)),Xti,Xti⟩,⟨(R u90 Xca 90),(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u27 27) u78 78) u91 91),(R u90 Xca 90),(R u90 Xca 90)⟩,⟨Xlc,Xxy,Xlc,Xlc⟩,⟨Xtj,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),Xtj,Xtj⟩⟩,⟨⟨(R u90 Xld 90),(zp true [14,37] [32] 0 1 (by decide)),(R u90 Xld 90),(R u90 Xld 90)⟩,⟨(R u93 (R u90 Xtk 90) 93),(R (R (zp true [14,26,55] [] 0 0 (by decide)) u27 27) u91 91),(R u93 (R u90 Xtk 90) 93),(R u93 (R u90 Xtk 90) 93)⟩,⟨Xle,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),Xle,Xle⟩,⟨Xtl,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Xtl,Xtl⟩⟩,⟨⟨Xlf,(zp true [31,61] [16] 1 0 (by decide)),Xlf,Xlf⟩,⟨Xtm,(R (R (R (zp true [21,26,37] [] 0 0 (by decide)) u22 22) u27 27) u91 91),Xtm,Xtm⟩,⟨Xtn,(zp false [24,51] [40] 1 0 (by decide)),Xtn,Xtn⟩,⟨Xto,(R (zp false [23,27,30] [] 0 0 (by decide)) u88 88),Xto,Xto⟩⟩⟩,⟨⟨⟨Xtp,Xxz,Xtp,Xtp⟩,⟨(R Xtq u87 87),(zp true [11,35,61] [] 0 0 (by decide)),(R Xtq u87 87),(R Xtq u87 87)⟩,⟨(R u104 (R u72 Xtr 72) 104),(zp true [31,41,61] [] 0 0 (by decide)),(R u104 (R u72 Xtr 72) 104),(R u104 (R u72 Xtr 72) 104)⟩,⟨Xlg,(R (zp false [3,23,27] [] 0 0 (by decide)) u88 88),Xlg,Xlg⟩⟩,⟨⟨(R Xts u78 78),(zb 60 1 (by decide)),(R Xts u78 78),(R Xts u78 78)⟩,⟨(R u90 Xcb 90),(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),(R u90 Xcb 90),(R u90 Xcb 90)⟩,⟨Xlh,(zp false [5,51] [40] 1 0 (by decide)),Xlh,Xlh⟩,⟨Xtt,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Xtt,Xtt⟩⟩,⟨⟨(R Xli u91 91),(R (zp true [21,47] [32] 0 1 (by decide)) u22 22),(R Xli u91 91),(R Xli u91 91)⟩,⟨Xcc,(zp true [14,41,55] [] 0 0 (by decide)),Xcc,Xcc⟩,⟨(R u104 Xtu 104),(zp false [17,18] [40] 1 0 (by decide)),(R u104 Xtu 104),(R u104 Xtu 104)⟩,⟨Xlj,(R (R (R XxA u16 16) u64 64) u128 128),Xlj,Xlj⟩⟩,⟨⟨(R u113 Xtv 113),(zp true [41,55] [32] 0 1 (by decide)),(R u113 Xtv 113),(R u113 Xtv 113)⟩,⟨Xlk,(R (zp true [21,41,62] [] 0 0 (by decide)) u22 22),Xlk,Xlk⟩,⟨Xtw,(zp false [29,53] [40] 1 0 (by decide)),Xtw,Xtw⟩,⟨Xll,(R (R (R (zp false [23,54,63] [] 0 0 (by decide)) u64 64) u88 88) u128 128),Xll,Xll⟩⟩⟩,⟨⟨⟨Xlm,XaK,Xlm,Xlm⟩,⟨(R u23 Xcd 23),(zp true [11,59,61] [] 0 0 (by decide)),(R u23 Xcd 23),(R u23 Xcd 23)⟩,⟨Xln,(zp true [41,47,55] [] 0 0 (by decide)),Xln,Xln⟩,⟨(R u23 Xlo 23),(zp false [5,6,54] [] 0 0 (by decide)),(R u23 Xlo 23),(R u23 Xlo 23)⟩⟩,⟨⟨(R u104 (R u72 Xtx 72) 104),(R (R (zp true [11,26] [16] 1 0 (by decide)) u27 27) u91 91),(R u104 (R u72 Xtx 72) 104),(R u104 (R u72 Xtx 72) 104)⟩,⟨(R u90 Xce 90),(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),(R u90 Xce 90),(R u90 Xce 90)⟩,⟨Xlp,(zp false [6,27] [40] 1 0 (by decide)),Xlp,Xlp⟩,⟨Xlq,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Xlq,Xlq⟩⟩,⟨⟨Xlr,(R (R (zp true [26,47] [16] 0 0 (by decide)) u27 27) u91 91),Xlr,Xlr⟩,⟨(R (R Xls u88 88) u128 128),(R (R XxB u27 27) u91 91),(R (R Xls u88 88) u128 128),(R (R Xls u88 88) u128 128)⟩,⟨Xlt,(R XxC u88 88),Xlt,Xlt⟩,⟨Xty,(R (R XxD u64 64) u128 128),Xty,Xty⟩⟩,⟨⟨(R Xlu u27 27),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R Xlu u27 27),(R Xlu u27 27)⟩,⟨Xlv,(R (R (zp true [26,35,55] [] 0 0 (by decide)) u27 27) u91 91),Xlv,Xlv⟩,⟨Xlw,(zp false [33,57] [40] 1 0 (by decide)),Xlw,Xlw⟩,⟨Xtz,(R (R (zp false [29,57,63] [] 0 0 (by decide)) u64 64) u128 128),Xtz,Xtz⟩⟩⟩,⟨⟨⟨(R u72 XtA 72),(zb 51 3 (by decide)),(R u72 XtA 72),(R u72 XtA 72)⟩,⟨(R u23 XtB 23),(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),(R u23 XtB 23),(R u23 XtB 23)⟩,⟨XtC,(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),XtC,XtC⟩,⟨Xlx,(R (R XxE u64 64) u128 128),Xlx,Xlx⟩⟩,⟨⟨XtD,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),XtD,XtD⟩,⟨(R u93 Xcf 93),(zp true [14,19,55] [] 0 0 (by decide)),(R u93 Xcf 93),(R u93 Xcf 93)⟩,⟨(R u109 Xly 109),(zp false [9,24] [40] 1 0 (by decide)),(R u109 Xly 109),(R u109 Xly 109)⟩,⟨Xlz,(R (R XxF u16 16) u88 88),Xlz,Xlz⟩⟩,⟨⟨(R XlA u16 16),(R (R (zp true [26,62] [16] 0 0 (by decide)) u27 27) u91 91),(R XlA u16 16),(R XlA u16 16)⟩,⟨XlB,(zp true [19,37,55] [] 0 0 (by decide)),XlB,XlB⟩,⟨XlC,(R (zp false [23,24] [40] 1 0 (by decide)) u88 88),XlC,XlC⟩,⟨XaX,(zp false [18,27,29] [] 0 0 (by decide)),XaX,XaX⟩⟩,⟨⟨Xcg,(zp true [11,14,62] [] 0 0 (by decide)),Xcg,Xcg⟩,⟨XlD,(R (R XxG u27 27) u91 91),XlD,XlD⟩,⟨XlE,(R (R (zp false [57,63] [40] 1 0 (by decide)) u64 64) u128 128),XlE,XlE⟩,(zb 27 1 (by decide))⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=branch1part1) (a:=branch1tab1) (depth:=6) (splice4 (n:=217) (p:=branch1part0) (a:=branch1tab0) (depth:=6) (init4 good) branch1check0) branch1check1) branch1part2 branch1check2)
  · have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
    have u17 := (R (R (R (R (zp true [7,26] [16] 0 0 (by decide)) u8 8) u27 27) u72 72) u91 91)
    have u81 := (R (R (R (R (zp true [7,26] [16] 1 0 (by decide)) u8 8) u27 27) u72 72) u91 91)
    have u33 := (R (R (R (R (zp true [7,26] [32] 0 0 (by decide)) u8 8) u27 27) u72 72) u91 91)
    have u97 := (R (R (R (R (zp true [7,26] [32] 0 1 (by decide)) u8 8) u27 27) u72 72) u91 91)
    have u14 := (R (R (R (R (R (zp true [7,13,26] [] 0 0 (by decide)) u8 8) u27 27) u72 72) u78 78) u91 91)
    have u86 := (R (R (R (R (R (zp true [7,21,26] [] 0 0 (by decide)) u8 8) u22 22) u27 27) u72 72) u91 91)
    have u94 := (R u93 (R u90 (R u86 XiS 86) 90) 93)
    have good : Claims4 f s12548 := ⟨⟨⟨⟨⟨Xju,(R (R (R XgW u88 88) u94 94) u128 128),(R u23 XiB 23),(R (R XuH u27 27) u91 91)⟩,⟨XeB,(R u104 Xkd 104),(R Xck u64 64),XuB⟩,⟨(R (R (zl 15 1 [14,13,11,7,31] (by decide)) u72 72) u78 78),(R u45 Xfj 45),XfV,(R (R (R Xxq u64 64) u88 88) u128 128)⟩,⟨(R u23 XbK 23),XgJ,(R (R (zp true [7,11,19] [] 0 0 (by decide)) u8 8) u72 72),(R u23 XbK 23)⟩⟩,⟨⟨Xcv,(R Xdw u97 97),Xhf,(R (R XwK u27 27) u91 91)⟩,⟨XdD,XgT,(R u109 (R u93 Xgj 93) 109),(R (R XwH u64 64) u128 128)⟩,⟨(R (R XjW u81 81) u87 87),(R u45 (R u14 (zu 45 0 [44,41,13] (by decide)) 14) 45),Xvf,(R (R XuX u64 64) u128 128)⟩,⟨(R (R u90 Xae 90) u94 94),XfL,(R (R (R (R (zp true [7,19,26] [] 0 0 (by decide)) u8 8) u27 27) u72 72) u91 91),(R (R u90 Xae 90) u94 94)⟩⟩,⟨⟨(zu 3 0 [1,11,19] (by decide)),Xdg,(R Xit u26 26),(R (R XtY u64 64) u128 128)⟩,⟨Xes,XhF,Xjj,(R (R XvU u16 16) u88 88)⟩,⟨XaO,(R u109 Xki 109),XvP,XaO⟩,⟨(R u93 XxH 93),XgB,(R (R (zp true [7,37,59] [] 0 0 (by decide)) u8 8) u72 72),(R u93 XxH 93)⟩⟩,⟨⟨XeU,(zu 37 1 [36,53,5] (by decide)),XgU,(R Xuu u16 16)⟩,⟨(R (R u14 XlA 14) u16 16),XgM,XdI,(R (R XtG u16 16) u88 88)⟩,⟨(R (R (R u86 XaB 86) u88 88) u94 94),Xgx,Xvg,(R (R (R u86 XaB 86) u88 88) u94 94)⟩,⟨(R u93 XbA 93),Xcp,XwJ,(R u93 XbA 93)⟩⟩⟩,⟨⟨⟨Xij,XdV,Xhy,(R (R Xum u27 27) u91 91)⟩,⟨(R u14 XcP 14),(R u104 XcZ 104),(R Xdv u128 128),(R (R (R Xwh u64 64) u88 88) u128 128)⟩,⟨(R (zl 15 1 [14,11,7,31,47] (by decide)) u72 72),Xid,XtT,(R Xxv u88 88)⟩,⟨(R u93 (R u90 XbV 90) 93),XfD,(R (R (zp true [7,11,38] [] 0 0 (by decide)) u8 8) u72 72),(R u93 (R u90 XbV 90) 93)⟩⟩,⟨⟨XhU,XgI,(R (R XhG u40 40) u64 64),(R (R Xvb u27 27) u91 91)⟩,⟨XgO,XfO,Xlj,(R XtX u88 88)⟩,⟨XdX,XkF,Xxz,(R (R (R XvA u64 64) u94 94) u128 128)⟩,⟨Xbv,XkT,(R (R (R (R (zp true [7,26,31] [] 0 0 (by decide)) u8 8) u27 27) u72 72) u91 91),Xbv⟩⟩,⟨⟨(zu 3 1 [2,19,35] (by decide)),Xgs,(R u90 Xcy 90),(R XvZ u16 16)⟩,⟨XcH,Xeb,(R XjV u64 64),(R (R (R XtO u16 16) u64 64) u128 128)⟩,⟨XaW,(R (R Xel u16 16) u64 64),Xwb,XaW⟩,⟨(R (R u93 Xab 93) u94 94),XlE,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u8 8) u72 72),(R (R u93 Xab 93) u94 94)⟩⟩,⟨⟨XhN,XlD,Xfk,(R Xvi u16 16)⟩,⟨(R Xjz u16 16),Xfd,Xjd,(R Xwg u16 16)⟩,⟨(R u23 XaM 23),XlC,XtN,(R u23 XaM 23)⟩,⟨(R (R XbG u87 87) u91 91),Xfy,(R (R XuF u27 27) u91 91),(R (R XbG u87 87) u91 91)⟩⟩⟩,⟨⟨⟨Xfx,Xcm,Xks,XtH⟩,⟨(R u90 XiR 90),(R u104 (R (zl 39 1 [37,35,47,55,7] (by decide)) u72 72) 104),Xef,Xxh⟩,⟨(R (R Xdf u17 17) u22 22),XeC,Xva,(R (R (R XvG u64 64) u94 94) u128 128)⟩,⟨(R u90 Xad 90),XdH,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Xad 90)⟩⟩,⟨⟨Xje,(R XfC u40 40),(zl 56 0 [57,58,60,40,24] (by decide)),Xuo⟩,⟨(R XjN u16 16),Xgu,(R XjO u64 64),Xvv⟩,⟨XaG,Xle,XuU,XaG⟩,⟨(R u90 XaC 90),Xlw,(R (R (R (R (zp true [7,26,41] [] 0 0 (by decide)) u8 8) u27 27) u72 72) u91 91),(R u90 XaC 90)⟩⟩,⟨⟨(R (zl 3 1 [2,1,7,11,19] (by decide)) u72 72),Xlv,Xdc,(R Xuz u88 88)⟩,⟨(R u109 (R u93 Xif 93) 109),(R u107 Xhm 107),(R XdW u128 128),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16)⟩,⟨(R Xbt u88 88),(R Xff u128 128),XwL,(R Xbt u88 88)⟩,⟨(R u93 Xak 93),Xjv,(R (R (zp true [7,55,61] [] 0 0 (by decide)) u8 8) u72 72),(R u93 Xak 93)⟩⟩,⟨⟨(R u23 XjK 23),(R XfW u40 40),Xie,Xxg⟩,⟨Xga,XfI,XfM,(R (R (R Xxd u16 16) u64 64) u128 128)⟩,⟨(R u23 XaV 23),XjB,Xub,(R u23 XaV 23)⟩,⟨Xbp,(R u86 Xir 86),Xwm,Xbp⟩⟩⟩,⟨⟨⟨Xip,(zu 33 1 [41,49,1] (by decide)),(R Xha u87 87),(R (R XwW u27 27) u91 91)⟩,⟨(R XjE u78 78),(R u109 Xgn 109),XjG,(R (R Xwd u64 64) u128 128)⟩,⟨(R u90 (R u86 Xev 86) 90),Xjy,Xal,(R (R (R XuI u64 64) u88 88) u128 128)⟩,⟨(R u90 XaZ 90),Xjc,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u8 8) u72 72),(R u90 XaZ 90)⟩⟩,⟨⟨bk65.2.1.1.2.2.1,Xlk,XfA,XtU⟩,⟨(R Xkn u16 16),XeK,(R (R XiG u94 94) u128 128),(R (R XuV u64 64) u128 128)⟩,⟨XaH,(R u45 XjF 45),Xvw,XaH⟩,⟨(R u90 Xah 90),XjX,(R (R (R (R (zp true [7,26,61] [] 0 0 (by decide)) u8 8) u27 27) u72 72) u91 91),(R u90 Xah 90)⟩⟩,⟨⟨(R (zl 3 1 [1,7,11,19,35] (by decide)) u72 72),(R u104 XkA 104),(R u90 Xgp 90),(R (R Xup u64 64) u128 128)⟩,⟨(R u14 XkY 14),Xkf,Xdy,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16)⟩,⟨(R u86 Xbo 86),Xlt,(zb 56 1 (by decide)),(R u86 Xbo 86)⟩,⟨(R u23 Xbu 23),Xdq,(R (R XtE u27 27) u91 91),(R u23 Xbu 23)⟩⟩,⟨⟨(R (R (zl 6 1 [7,4,2,22,38] (by decide)) u72 72) u87 87),(zu 38 1 [34,54,6] (by decide)),XkX,(R XxC u88 88)⟩,⟨Xlf,XkO,Xgt,XwT⟩,⟨(R u23 Xbh 23),Xdx,Xvk,(R u23 Xbh 23)⟩,⟨(R (R Xaw u16 16) u64 64),Xlg,(R (R Xxl u27 27) u91 91),(R (R Xaw u16 16) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Xfq 1) u17 17) u33 33),(R (R (R Xls u88 88) u94 94) u128 128),(R u23 Xep 23),(R (R XvJ u27 27) u91 91)⟩,⟨Xjo,(R u104 Xiq 104),(R XeO u64 64),(R (R XvF u88 88) u94 94)⟩,⟨(R (R (zl 15 1 [14,13,11,7,47] (by decide)) u72 72) u78 78),XjS,XkC,XwB⟩,⟨Xaj,XiU,(R (R (R (R (zp true [7,11,26] [] 0 0 (by decide)) u8 8) u27 27) u72 72) u91 91),Xaj⟩⟩,⟨⟨Xfb,Xgb,(R (R Xjx u40 40) u64 64),(R (R XuQ u27 27) u91 91)⟩,⟨Xgh,Xjf,(R u109 (R u93 Xiw 93) 109),(R (R XtF u64 64) u128 128)⟩,⟨(R (R (R XfU u81 81) u87 87) u91 91),Xdu,Xwi,(R (R (R Xwr u64 64) u94 94) u128 128)⟩,⟨(R (R u90 XbM 90) u94 94),Xkp,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u8 8) u72 72),(R (R u90 XbM 90) u94 94)⟩⟩,⟨⟨XdQ,(R XhZ u33 33),(R XkK u26 26),XuT⟩,⟨XgV,Xdr,(R XcJ u64 64),(R (R Xxa u16 16) u94 94)⟩,⟨Xbr,(R u109 XdE 109),XwV,Xbr⟩,⟨(R u93 XbY 93),XiM,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u8 8) u72 72),(R u93 XbY 93)⟩⟩,⟨⟨Xhl,(R u104 Xla 104),Xjh,(R (R Xww u16 16) u88 88)⟩,⟨(R (R u14 Xcl 14) u16 16),XiY,Xgl,(R (R XtV u16 16) u88 88)⟩,⟨(R u23 Xbf 23),XkZ,Xwk,(R u23 Xbf 23)⟩,⟨(R u93 XbW 93),(R u86 XeT 86),(R (R Xvo u27 27) u91 91),(R u93 XbW 93)⟩⟩⟩,⟨⟨⟨XkD,XiL,Xdk,(R (R Xvx u27 27) u91 91)⟩,⟨(R u14 XhH 14),(R u104 (R (zl 39 1 [38,37,35,47,7] (by decide)) u72 72) 104),XfZ,(R (R Xwl u64 64) u128 128)⟩,⟨(R (R (zl 15 1 [13,11,7,31,47] (by decide)) u72 72) u78 78),Xkt,Xbm,(R (R (R XwG u64 64) u88 88) u128 128)⟩,⟨(R u93 (R u90 Xay 90) 93),bk113.2.1.1.2.1,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u8 8) u72 72),(R u93 (R u90 Xay 90) 93)⟩⟩,⟨⟨Xgm,(R Xcu u97 97),Xds,(R (R Xxk u27 27) u91 91)⟩,⟨Xja,Xib,(R XcB u64 64),Xxc⟩,⟨Xgz,Xee,XtL,(R (R (R XwC u64 64) u94 94) u128 128)⟩,⟨XbT,Xex,(R (R (R (R (zp true [7,26,35] [] 0 0 (by decide)) u8 8) u27 27) u72 72) u91 91),XbT⟩⟩,⟨⟨Xfs,(R XkS u97 97),(R u90 Xfe 90),Xul⟩,⟨(R u45 (R u14 (zu 12 0 [13,14,44] (by decide)) 14) 45),XgE,(R XfT u128 128),(R (R (R XuK u64 64) u88 88) u128 128)⟩,⟨Xby,(R (R (R XgP u16 16) u40 40) u64 64),Xxi,Xby⟩,⟨(R (R u93 XaJ 93) u94 94),Xch,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u8 8) u72 72),(R (R u93 XaJ 93) u94 94)⟩⟩,⟨⟨(R (R XdB u8 8) u22 22),(zu 37 1 [45,53,5] (by decide)),XjT,(R (R (R Xwy u16 16) u64 64) u128 128)⟩,⟨(R XcQ u16 16),Xhr,Xll,(R (R Xvs u16 16) u94 94)⟩,⟨(R u23 Xbq 23),Xcn,XuJ,(R u23 Xbq 23)⟩,⟨Xcc,(R u86 Xke 86),(R (R XvH u27 27) u91 91),Xcc⟩⟩⟩,⟨⟨⟨XhM,XeQ,(R XiK u87 87),XvX⟩,⟨(R u90 Xld 90),(R u45 XfF 45),XgG,Xvz⟩,⟨(R u90 (R u86 XhY 86) 90),Xjp,Xwe,(R (R (zp false [20,27,63] [] 0 0 (by decide)) u64 64) u128 128)⟩,⟨(R u90 Xbn 90),Xgk,(R (R (zp true [7,11,62] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Xbn 90)⟩⟩,⟨⟨Xlm,(R u104 (zu 35 1 [34,39,51] (by decide)) 104),Xcq,Xxs⟩,⟨(R Xdd u16 16),XkU,(R Xde u64 64),(R (R Xwx u64 64) u128 128)⟩,⟨Xbi,Xcr,XvY,Xbi⟩,⟨(R u90 Xbg 90),XcL,(R (R (R (R (zp true [7,26,47] [] 0 0 (by decide)) u8 8) u27 27) u72 72) u91 91),(R u90 Xbg 90)⟩⟩,⟨⟨(R (zl 3 1 [2,1,7,11,35] (by decide)) u72 72),XcK,(R u90 XfJ 90),Xwz⟩,⟨(R u109 (R u93 Xkv 93) 109),XcV,Xgy,(R (R (R XtS u16 16) u64 64) u128 128)⟩,⟨(R XaY u88 88),(R u49 (R (R Xgq u17 17) u33 33) 49),XaX,(R XaY u88 88)⟩,⟨(R u14 Xbs 14),XcM,(R (R (zp true [7,55,62] [] 0 0 (by decide)) u8 8) u72 72),(R u14 Xbs 14)⟩⟩,⟨⟨Xda,(R u104 (zu 38 1 [39,34,54] (by decide)) 104),Xku,Xwq⟩,⟨Xin,XhV,Xia,(R (R (R XxA u16 16) u64 64) u128 128)⟩,⟨(R u23 Xbx 23),XcS,XuW,(R u23 Xbx 23)⟩,⟨XbN,XkI,XuO,XbN⟩⟩⟩,⟨⟨⟨Xej,(R XcR u97 97),Xjn,(R (R Xur u27 27) u91 91)⟩,⟨XcW,(R u109 XiA 109),(R u109 (R u93 XhR 93) 109),(zp false [53,54] [46] 0 1 (by decide))⟩,⟨(R (R Xlu u17 17) u27 27),(R u45 (R u14 (zu 45 0 [44,47,13] (by decide)) 14) 45),XuE,(R (R (R Xvj u64 64) u88 88) u128 128)⟩,⟨(R u90 Xbz 90),XcD,(R (R (zp true [7,14,59] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Xbz 90)⟩⟩,⟨⟨Xhx,(R u104 (zu 35 1 [39,43,51] (by decide)) 104),Xkg,(R XwZ u88 88)⟩,⟨(zu 11 1 [10,9,3] (by decide)),Xhe,(R (R XkQ u94 94) u128 128),(R (R Xuj u64 64) u128 128)⟩,⟨Xbj,(R u45 XcX 45),XaK,Xbj⟩,⟨(R u90 XaN 90),Xdo,(R (R (R (R (zp true [7,26,62] [] 0 0 (by decide)) u8 8) u27 27) u72 72) u91 91),(R u90 XaN 90)⟩⟩,⟨⟨Xea,(R u104 XdY 104),(R u90 XiD 90),(R XwE u88 88)⟩,⟨(R (R u14 XeE 14) u16 16),Xgf,Xgc,(R (R (R Xvl u16 16) u64 64) u128 128)⟩,⟨(R u86 Xan 86),XcI,XtI,(R u86 Xan 86)⟩,⟨(R u23 XbR 23),Xik,(zp true [11,19,35] [] 0 0 (by decide)),(R u23 XbR 23)⟩⟩,⟨⟨(R (R (zl 6 1 [7,4,14,22,38] (by decide)) u72 72) u87 87),Xlb,(R XeD u64 64),Xuf⟩,⟨Xct,Xjg,XiI,(R (R Xuc u64 64) u128 128)⟩,⟨(R u23 XbI 23),Xio,Xwn,(R u23 XbI 23)⟩,⟨(R (R Xbc u16 16) u64 64),XfG,(R (R Xvr u27 27) u91 91),(R (R Xbc u16 16) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨XhD,(R (R (R Xfl u88 88) u94 94) u128 128),(R u23 Xlo 23),(zp true [14,41,61] [] 0 0 (by decide))⟩,⟨Xcj,(R u104 XgL 104),(R XhJ u128 128),(R XwM u88 88)⟩,⟨(R XdG u78 78),Xdl,XgC,(R (R XxD u64 64) u128 128)⟩,⟨(R (R XaP u8 8) u22 22),Xhq,(R (R (zp true [7,11,35] [] 0 0 (by decide)) u8 8) u72 72),(R (R XaP u8 8) u22 22)⟩⟩,⟨⟨XjJ,Xeg,(R XcO u64 64),(R (R XvT u27 27) u91 91)⟩,⟨Xiu,Xln,(R u109 (R u93 XkM 93) 109),(R (R (R XvI u16 16) u64 64) u128 128)⟩,⟨Xih,(R u45 (R u14 (zu 45 0 [44,37,13] (by decide)) 14) 45),Xuv,(R (R (R Xxr u64 64) u94 94) u128 128)⟩,⟨(R (R u90 Xao 90) u94 94),XdO,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u8 8) u72 72),(R (R u90 Xao 90) u94 94)⟩⟩,⟨⟨(R XiJ u8 8),Xko,XgN,Xvh⟩,⟨Xji,XfY,(R Xfm u64 64),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16)⟩,⟨XbP,(R u109 Xgi 109),Xue,XbP⟩,⟨(R u93 XaF 93),bk49.2.2.1.2.2.1,(R (R (zp true [7,38,59] [] 0 0 (by decide)) u8 8) u72 72),(R u93 XaF 93)⟩⟩,⟨⟨XjD,(R u104 XeI 104),Xlq,(R (R XwQ u16 16) u94 94)⟩,⟨XeP,Xlh,Xiy,(R (R (R (R XvW u16 16) u64 64) u88 88) u128 128)⟩,⟨(R u23 Xcd 23),XeG,Xuw,(R u23 Xcd 23)⟩,⟨XaA,Xhk,(R (R Xwt u27 27) u91 91),XaA⟩⟩⟩,⟨⟨⟨XiN,(R XeF u33 33),XfP,(R (R XxB u27 27) u91 91)⟩,⟨(R u14 Xdt 14),(R u104 (R (zl 39 1 [38,37,47,55,7] (by decide)) u72 72) 104),(R Xim u128 128),(R (R Xxn u64 64) u128 128)⟩,⟨(R (R (R Xhu u17 17) u22 22) u26 26),XdS,XwX,XuD⟩,⟨(R u90 XbD 90),XhT,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u8 8) u72 72),(R u90 XbD 90)⟩⟩,⟨⟨Xiz,Xfa,(R u104 XkE 104),(R (R Xut u27 27) u91 91)⟩,⟨(R Xli u91 91),Xkr,(R Xfg u64 64),(R (R Xwj u64 64) u128 128)⟩,⟨XbC,XgF,XvK,XbC⟩,⟨Xav,XgZ,(R (R (R (R (zp true [7,26,37] [] 0 0 (by decide)) u8 8) u27 27) u72 72) u91 91),Xav⟩⟩,⟨⟨(zu 3 1 [1,19,35] (by decide)),Xew,Xhs,Xwo⟩,⟨Xdn,Xlc,(R Xig u128 128),(R (R (zp false [9,30,63] [] 0 0 (by decide)) u64 64) u128 128)⟩,⟨Xac,(R (R (R Xjb u16 16) u40 40) u64 64),Xws,Xac⟩,⟨(R (R u93 Xbl 93) u94 94),XeJ,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u8 8) u72 72),(R (R u93 Xbl 93) u94 94)⟩⟩,⟨⟨(R (R (zl 5 1 [4,7,1,13,37] (by decide)) u72 72) u78 78),(R XhE u40 40),Xdm,XtP⟩,⟨(R Xfv u16 16),XjL,Xhw,(R (R (R (R XwR u16 16) u64 64) u94 94) u128 128)⟩,⟨(R u23 XbO 23),XeR,XvM,(R u23 XbO 23)⟩,⟨Xaf,XdA,(R (R XwN u27 27) u91 91),Xaf⟩⟩⟩,⟨⟨⟨Xdz,Xhh,(R XkV u87 87),Xxb⟩,⟨(R u90 XeX 90),(R u45 bk43.1.2.1.2.1.1 45),Xcs,XvS⟩,⟨(R u86 XdM 86),(R u109 Xly 109),Xxj,(R (R (R Xve u64 64) u94 94) u128 128)⟩,⟨(R u90 Xam 90),Xix,(R (R (zp true [7,14,19] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Xam 90)⟩⟩,⟨⟨XcE,(R u104 (zu 35 1 [34,39,3] (by decide)) 104),XeW,XvB⟩,⟨(R XfK u16 16),Xez,(R XdL u128 128),(R XtM u88 88)⟩,⟨Xcg,(R XeY u78 78),Xxe,Xcg⟩,⟨(R u90 XbH 90),Xfp,(R (R (R (R (zp true [7,26,55] [] 0 0 (by decide)) u8 8) u27 27) u72 72) u91 91),(R u90 XbH 90)⟩⟩,⟨⟨(R (zl 3 1 [2,1,7,19,35] (by decide)) u72 72),(R Xfo u40 40),(R u90 XhW 90),XvQ⟩,⟨(R u109 (R u93 XdU 93) 109),Xfz,XeH,(R (R XvR u16 16) u88 88)⟩,⟨(R u93 (R u86 Xaz 86) 93),XiF,Xvq,(R u93 (R u86 Xaz 86) 93)⟩,⟨(R (R (R Xar u22 22) u26 26) u29 29),Xfr,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R Xar u22 22) u26 26) u29 29)⟩⟩,⟨⟨(R u23 XfH 23),(R u104 XgD 104),(R XdT u91 91),(R (R Xvy u64 64) u128 128)⟩,⟨XkH,Xkm,Xkq,(R XuM u88 88)⟩,⟨(R u23 Xax 23),Xfw,Xxf,(R u23 Xax 23)⟩,⟨(R (R Xbw u16 16) u64 64),(R u86 Xek 86),(R (R Xxt u27 27) u91 91),(R (R Xbw u16 16) u64 64)⟩⟩⟩,⟨⟨⟨XgK,(R XhL u97 97),Xlx,(R (R XxG u27 27) u91 91)⟩,⟨XhP,XkN,Xkj,Xvn⟩,⟨(R (R (R Xfn u81 81) u87 87) u91 91),Xfu,XtW,(R (R (R XtQ u64 64) u88 88) u128 128)⟩,⟨(R u90 XbF 90),Xhv,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u8 8) u72 72),(R u90 XbF 90)⟩⟩,⟨⟨Xdi,(R u104 XcC 104),XdC,Xxy⟩,⟨(zu 11 1 [9,15,3] (by decide)),Xjw,(R Xeu u94 94),(R (R XxE u64 64) u128 128)⟩,⟨XbJ,(R u45 XfB 45),XtR,XbJ⟩,⟨(R u93 XbB 93),Xii,(R (R (zp true [7,35,37] [] 0 0 (by decide)) u8 8) u72 72),(R u93 XbB 93)⟩⟩,⟨⟨XiQ,(R u104 (zu 37 1 [36,39,5] (by decide)) 104),XkP,XvV⟩,⟨(R (R u14 Xhb 14) u16 16),Xis,Xei,(R (R XwF u16 16) u88 88)⟩,⟨(R (R (R u86 XbS 86) u88 88) u94 94),XjU,XaR,(R (R (R u86 XbS 86) u88 88) u94 94)⟩,⟨Xat,XdZ,(zp true [11,19,37] [] 0 0 (by decide)),Xat⟩⟩,⟨⟨(R (R (zl 6 1 [7,2,14,22,38] (by decide)) u72 72) u87 87),(R u104 XeS 104),(R Xjq u64 64),Xwc⟩,⟨XjH,Xlp,Xey,(R Xwa u88 88)⟩,⟨(R u23 XaI 23),Xeh,Xxo,(R u23 XaI 23)⟩,⟨XbX,XdJ,(R (R Xwv u27 27) u91 91),XbX⟩⟩⟩⟩,⟨⟨⟨⟨XjY,Xkw,(R u23 Xfi 23),(zp true [14,61,62] [] 0 0 (by decide))⟩,⟨XeM,(R u104 Xcw 104),(R Xka u128 128),(R XuS u88 88)⟩,⟨(R (R (zl 15 1 [14,13,7,31,47] (by decide)) u72 72) u78 78),XfQ,XwI,(R Xvm u88 88)⟩,⟨(R (R (R (R XbQ u17 17) u26 26) u27 27) u29 29),XjI,(R (R (zp true [7,11,37] [] 0 0 (by decide)) u8 8) u72 72),(R (R (R (R XbQ u17 17) u26 26) u27 27) u29 29)⟩⟩,⟨⟨XfE,bk107.1.1.2.2.1.2,(R (R Xft u40 40) u64 64),(R (R XwY u27 27) u91 91)⟩,⟨XkL,Xdj,Xem,XwO⟩,⟨Xkz,(R u45 (R u14 (zu 45 0 [44,61,13] (by decide)) 14) 45),Xvt,(R (R (R XuA u64 64) u94 94) u128 128)⟩,⟨XaT,XiH,(R (R (zp true [7,19,62] [] 0 0 (by decide)) u8 8) u72 72),XaT⟩⟩,⟨⟨Xci,XdN,(R u90 XiZ 90),XvN⟩,⟨Xlr,Xil,(R Xhz u64 64),(R (R (R XwP u64 64) u94 94) u128 128)⟩,⟨Xaq,Xiv,XaU,Xaq⟩,⟨(R (R u93 Xcf 93) u94 94),Xjt,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u8 8) u72 72),(R (R u93 Xcf 93) u94 94)⟩⟩,⟨⟨XcU,(R u104 Xjs 104),XcG,(R XtZ u16 16)⟩,⟨(R Xhg u16 16),Xcx,XgR,(R (R Xvc u16 16) u94 94)⟩,⟨(R u23 Xag 23),Xhc,XbE,(R u23 Xag 23)⟩,⟨(R u93 Xbe 93),(R u86 XjC 86),(R (R Xxx u27 27) u91 91),(R u93 Xbe 93)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Xhj 65) u81 81) u97 97),XlB,Xic,(R (R XuP u27 27) u91 91)⟩,⟨(R u90 Xed 90),(R u104 (R (zl 39 1 [38,35,47,55,7] (by decide)) u72 72) 104),(R XkG u128 128),(R (R (R XwU u64 64) u94 94) u128 128)⟩,⟨(R (R (R XjP u17 17) u22 22) u26 26),XkW,Xug,(R (R (zp false [18,27,63] [] 0 0 (by decide)) u64 64) u128 128)⟩,⟨(R u90 Xca 90),Xkk,(R (R (zp true [7,11,59] [] 0 0 (by decide)) u8 8) u72 72),(R u90 Xca 90)⟩⟩,⟨⟨XgS,XcY,(R (R Xec u88 88) u128 128),(R (R Xvp u27 27) u91 91)⟩,⟨Xcz,XdR,(R Xht u64 64),(R Xxm u88 88)⟩,⟨XbZ,XiT,Xua,XbZ⟩,⟨Xbb,Xjk,(R (R (R (R (zp true [7,26,38] [] 0 0 (by decide)) u8 8) u27 27) u72 72) u91 91),Xbb⟩⟩,⟨⟨XfX,XgY,(R u90 XjM 90),Xxp⟩,⟨XfS,XeV,(R Xky u128 128),(R (R Xwp u16 16) u88 88)⟩,⟨(R XaQ u88 88),(R u104 XcA 104),XuC,(R XaQ u88 88)⟩,⟨(R (R u93 XbL 93) u94 94),Xhd,(R (R (zp true [7,55,59] [] 0 0 (by decide)) u8 8) u72 72),(R (R u93 XbL 93) u94 94)⟩⟩,⟨⟨(R u23 Xfc 23),(R Xdp u40 40),XfR,(R XuL u88 88)⟩,⟨XhK,Xdb,XjR,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16)⟩,⟨(R u23 Xap 23),Xhi,XwS,(R u23 Xap 23)⟩,⟨XaL,(R u86 Xge 86),Xvu,XaL⟩⟩⟩,⟨⟨⟨Xgd,XjA,(R XeA u87 87),Xvd⟩,⟨(R u90 Xho 90),(R u109 Xkl 109),XeZ,(zp false [51,54] [46] 0 1 (by decide))⟩,⟨(R u90 (R u86 XkR 86) 90),XeN,Xus,(R XtK u88 88)⟩,⟨(R u90 Xas 90),XgQ,(R (R (R (R (zp true [7,14,26] [] 0 0 (by decide)) u8 8) u27 27) u72 72) u91 91),(R u90 Xas 90)⟩⟩,⟨⟨Xfh,(R u104 Xen 104),Xhn,XvE⟩,⟨(R XhX u16 16),Xjm,(R (R Xgr u94 94) u128 128),(R (R (R XvL u64 64) u88 88) u128 128)⟩,⟨Xaa,(R u45 Xhp 45),Xux,Xaa⟩,⟨(R u90 Xce 90),XhC,(R (R (R (R (zp true [7,26,59] [] 0 0 (by decide)) u8 8) u27 27) u72 72) u91 91),(R u90 Xce 90)⟩⟩,⟨⟨(R (zl 3 1 [2,7,11,19,35] (by decide)) u72 72),(R XhB u40 40),(R u90 XdK 90),XuY⟩,⟨(R u14 Xgw 14),XhO,Xco,(R (R XuZ u16 16) u94 94)⟩,⟨(R u93 (R u86 Xbd 86) 93),Xet,Xwu,(R u93 (R u86 Xbd 86) 93)⟩,⟨XaS,XjZ,(R (R Xuq u27 27) u91 91),XaS⟩⟩,⟨⟨(zu 6 1 [2,14,38] (by decide)),XiO,Xgv,XwA⟩,⟨XgH,XiC,XdP,XvO⟩,⟨(R u23 XaE 23),Xkc,Xuk,(R u23 XaE 23)⟩,⟨(R (R XbU u16 16) u64 64),(R u86 XiX 86),XwD,(R (R XbU u16 16) u64 64)⟩⟩⟩,⟨⟨⟨XiW,(R Xkb u97 97),XeL,(R (R XvD u27 27) u91 91)⟩,⟨Xkh,Xeo,XdF,(R (R Xxw u64 64) u128 128)⟩,⟨(R (R (R XhA u81 81) u87 87) u91 91),XhI,Xuh,(R (R (R Xud u64 64) u94 94) u128 128)⟩,⟨(R (R u90 Xcb 90) u94 94),Xdh,(R (R (zp true [7,14,62] [] 0 0 (by decide)) u8 8) u72 72),(R (R u90 Xcb 90) u94 94)⟩⟩,⟨⟨XfN,XjQ,Xgg,XuG⟩,⟨XiE,XcN,(R (R XgX u94 94) u128 128),(R XuR u16 16)⟩,⟨Xai,(R u109 XhQ 109),XuN,Xai⟩,⟨(R u93 XxI 93),XkB,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u8 8) u72 72),(R u93 XxI 93)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,XgA,Xer,(R (R Xwf u64 64) u128 128)⟩,⟨(R (R u14 Xjr 14) u16 16),XkJ,XiV,(R (R (R XxF u16 16) u88 88) u94 94)⟩,⟨(R (R (R u86 Xau 86) u88 88) u94 94),(R u113 (R (R Xkx u81 81) u97 97) 113),Xui,(R (R (R u86 Xau 86) u88 88) u94 94)⟩,⟨(R u23 Xba 23),(R XiP u22 22),XvC,(R u23 Xba 23)⟩⟩,⟨⟨(R Xeq u87 87),(R u104 XcT 104),Xlz,(R (R Xxu u64 64) u128 128)⟩,⟨XhS,XcF,Xjl,(R Xun u88 88)⟩,⟨(R u23 Xbk 23),(zl 49 1 [51,53,57,33,17] (by decide)),Xuy,(R u23 Xbk 23)⟩,⟨(R (R XaD u88 88) u94 94),(R u23 Xgo 23),(R (R XtJ u27 27) u91 91),(R (R XaD u88 88) u94 94)⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (init4 good) p12548 ok12548)
