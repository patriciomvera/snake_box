import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s36780 : Store4 := (node (node (node (node (node (node (lf 17314365450) (lf 3473719) (lf 9076707901557701165092) (lf 17314365450)) (node (lf 97318121808009) (lf 8043708236831480463376) (lf 97318121808009) (lf 97318121808009)) (node (lf 1044953874766045380) (lf 9372062999808240975958) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1908841) (lf 9224281838754483224584) (lf 1908841) (lf 1908841))) (node (node (lf 112710479126669) (lf 3342697) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686381) (lf 7379508363183486566428) (lf 16174686381) (lf 16174686381)) (node (lf 14027448525) (lf 88521021964302) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867093) (lf 882783596853755918) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1243039680132481045) (lf 837756396002107422) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 16711622809) (lf 8855401018067335692328) (lf 16711622809) (lf 16711622809)) (node (lf 122060287959250) (lf 115459526705234) (lf 122060287959250) (lf 122060287959250)) (node (lf 69827243499579) (lf 127550328324116) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319071) (lf 1117010363385823267) (lf 1319071) (lf 1319071)) (node (lf 499745) (lf 8855337977568157040698) (lf 499745) (lf 499745)) (node (lf 1826911) (lf 1157560360539963508) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 1098986069003108374) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3260741) (lf 9224254833649393369126) (lf 11208302727)) (node (lf 1523886) (lf 9150287705672744402968) (lf 1523886) (lf 1523886)) (node (lf 12175328519692063703115) (lf 725157614459142152) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 9150634525732254580904) (lf 945832893064839180) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 25840603766799) (lf 3211639) (lf 25840603766799) (lf 25840603766799)) (node (lf 133053122248850) (lf 7379481342685233922078) (lf 133053122248850) (lf 133053122248850)) (node (lf 120410953392339) (lf 10804707348) (lf 120410953392339) (lf 120410953392339)) (node (lf 9298276040563618382004) (lf 747682210068611086) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 101165808427144) (lf 954857684640038947) (lf 101165808427144) (lf 101165808427144)) (node (lf 2056379) (lf 7600869301964008489006) (lf 2056379) (lf 2056379)) (node (lf 16711885013) (lf 882795697723179044) (lf 16711885013) (lf 16711885013)) (node (lf 2072701) (lf 945846087204503572) (lf 2072701) (lf 2072701))) (node (node (lf 125906229469349) (lf 6198790635077291409424) (lf 125906229469349) (lf 125906229469349)) (node (lf 2105529) (lf 9372080998813587701818) (lf 2105529) (lf 2105529)) (node (lf 14966972575) (lf 7231763262812585050120) (lf 14966972575) (lf 14966972575)) (node (lf 3211543) (lf 1044925283839049764) (lf 3211543) (lf 3211543)))) (node (node (node (lf 84122371432581) (lf 3293515) (lf 9224317900536851087428) (lf 84122371432581)) (node (lf 97318390243469) (lf 7895963151853741735960) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980293) (lf 1157552656710696968) (lf 13758980293) (lf 13758980293)) (node (lf 138554572898476) (lf 1098962980869931020) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 113811198697607) (lf 3391869) (lf 113811198697607) (lf 113811198697607)) (node (lf 1499191) (lf 9372062969021915398174) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 127554154201108) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310323383) (lf 7453232281387094294542) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 981886983952621714) (lf 954863182198259747) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12685107357) (lf 8855401021365870575662) (lf 12685107357) (lf 12685107357)) (node (lf 122610245066955) (lf 1157552658723962918) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445881521099733975230) (lf 945866977925742612) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 96218610196615) (lf 6346391609265000529936) (lf 96218610196615) (lf 96218610196615)) (node (lf 112713432342661) (lf 9372081006510169096264) (lf 112713432342661) (lf 112713432342661)) (node (lf 1810641) (lf 747672307484508168) (lf 1810641) (lf 1810641)) (node (lf 3522847) (lf 1126007669317910596) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006739467) (lf 3375457) (lf 1006739467) (lf 1006739467)) (node (lf 3288719405) (lf 7822338305145354944536) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300559) (lf 747686058225090572) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584161841) (lf 9002893890470824935436) (lf 7584161841) (lf 7584161841))) (node (node (lf 82209907429036952849055752) (lf 878287699444989976) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639543) (lf 9150404808059149271080) (lf 8120639543) (lf 8120639543)) (node (lf 1098999269653364932) (lf 141301337702422) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775456441) (lf 9224281842053018107918) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 34636696838159) (lf 1144026463994478627) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341871) (lf 9372062981116543303732) (lf 8523341871) (lf 8523341871)) (node (lf 6241869853) (lf 1157552661139882058) (lf 6241869853) (lf 6241869853)) (node (lf 3227907) (lf 135250265948182) (lf 3227907) (lf 3227907))) (node (node (lf 57727112241161) (lf 7379481334988652527632) (lf 57727112241161) (lf 57727112241161)) (node (lf 21878194254) (lf 9371927887421373104206) (lf 21878194254) (lf 21878194254)) (node (lf 1990851) (lf 9224110701968642834440) (lf 1990851) (lf 1990851)) (node (lf 3506473) (lf 7231871364596804927524) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 9076743930354720194596) (lf 1204359)) (node (lf 128104447385737) (lf 9371900831738748370960) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044953874766045320) (lf 9372026973210245202010) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 66527500509225) (lf 9224470989938833129480) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112711552835717) (lf 3309935) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550856885) (lf 7527172387765978988572) (lf 12550856885) (lf 12550856885)) (node (lf 14027432137) (lf 1157515273717448718) (lf 14027432137) (lf 14027432137)) (node (lf 1675407239156768852) (lf 1098956382188765198) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 47832447000599) (lf 954870333990141982) (lf 47832447000599) (lf 47832447000599)) (node (lf 1414197357364871227) (lf 8855419032465845207080) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 135254830145746) (lf 134151224377460) (lf 135254830145746) (lf 135254830145746)) (node (lf 13946297033705294348346) (lf 90170288537620) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 303139) (lf 1117012562409111587) (lf 303139) (lf 303139)) (node (lf 96718788214909369626001440) (lf 8043708259921224646714) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054863) (lf 630578715964833800) (lf 6376054863) (lf 6376054863)) (node (lf 3244303) (lf 1107996566926999574) (lf 3244303) (lf 3244303)))) (node (node (node (lf 22541666230281) (lf 3211591) (lf 9224281855247157641254) (lf 22541666230281)) (node (lf 1351112876781576204) (lf 6641539518842936737816) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 120410416455883) (lf 88519813021704) (lf 120410416455883) (lf 120410416455883)) (node (lf 876619) (lf 747674506507763724) (lf 876619) (lf 876619))) (node (node (lf 43432789794827) (lf 3375481) (lf 43432789794827) (lf 43432789794827)) (node (lf 64324987297813) (lf 9371756724247253647390) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929206034056162730178) (lf 90170758299668) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2023543) (lf 1044919785475604494) (lf 2023543) (lf 2023543))) (node (node (lf 87421711769747) (lf 927837185984806947) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094124085) (lf 9150404811357684154414) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 1157552658589745188) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658288700) (lf 1125990074983677972) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 810742502202318980) (lf 7526956208386795044880) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 9445588753034933305504) (lf 9298086864632337252424) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 761937) (lf 9002650693891923230728) (lf 761937) (lf 761937)) (node (lf 3408153) (lf 882796796765044774) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110511187370117) (lf 3490125) (lf 9224480030123436720196) (lf 110511187370117)) (node (lf 11611185293) (lf 7379481339386699038744) (lf 11611185293) (lf 11611185293)) (node (lf 13758980237) (lf 1157560353292206088) (lf 13758980237) (lf 13758980237)) (node (lf 8523751503) (lf 7453223273088327909388) (lf 8523751503) (lf 8523751503))) (node (node (lf 927837190414786694) (lf 3506557) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 12416639143) (lf 7600842277067709333544) (lf 12416639143) (lf 12416639143)) (node (lf 102762974726248130400632852) (lf 135247849332756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9372063017957968363702) (lf 9076545759876487626766) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10478020867438799912972) (lf 1135007169977434147) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 16980091061) (lf 9372026949020989390894) (lf 16980091061) (lf 16980091061)) (node (lf 138003407855819) (lf 1157562554328760358) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056895) (lf 1108000964973576212) (lf 1056895) (lf 1056895))) (node (node (lf 127005875364007) (lf 7600770206279531741200) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377247941) (lf 9150539935839179931724) (lf 125908377247941) (lf 125908377247941)) (node (lf 2105561) (lf 747682209665957896) (lf 2105561) (lf 2105561)) (node (lf 3260709) (lf 1107996569343279178) (lf 3260709) (lf 3260709)))) (node (node (node (lf 15944059559947) (lf 3490145) (lf 15944059559947) (lf 15944059559947)) (node (lf 3288703017) (lf 9372062965723380514840) (lf 3288703017) (lf 3288703017)) (node (lf 114363102478478) (lf 945844441829752844) (lf 114363102478478) (lf 114363102478478)) (node (lf 1153054011328954544) (lf 9002920912068589207564) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 97316510998665) (lf 954846689523687448) (lf 97316510998665) (lf 97316510998665)) (node (lf 3825541145) (lf 9150422822457658785832) (lf 3825541145) (lf 3825541145)) (node (lf 48934106587159) (lf 135250735710230) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445854497302812229816) (lf 9224317870850037137422) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86441664369572614550765582) (lf 981897974504865827) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819325087) (lf 9371846809433940754486) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 1044950569250865185) (lf 6241755165) (lf 6241755165)) (node (lf 3293443) (lf 909817289648668694) (lf 3293443) (lf 3293443))) (node (node (lf 89464347826477860678582308) (lf 7896026197850478526480) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7047028805) (lf 9372081009808703979598) (lf 7047028805) (lf 7047028805)) (node (lf 15638241477) (lf 8560036922513145774088) (lf 15638241477) (lf 15638241477)) (node (lf 3440941) (lf 9002758795676143108132) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 9463472261) (lf 3440961) (lf 9224416962136467374116) (lf 9463472261)) (node (lf 8560118009301034123428) (lf 5829873772398985314328) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 58829174317131) (lf 9372063014101892137072) (lf 58829174317131) (lf 58829174317131)) (node (lf 1621361843598065704) (lf 6051171644292049518604) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 918828891648401540) (lf 3457393) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16308986037) (lf 8855392004271011168284) (lf 16308986037) (lf 16308986037)) (node (lf 14027399313) (lf 1157536164438687758) (lf 14027399313) (lf 14027399313)) (node (lf 136905641320661) (lf 747675606019391502) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1252047979033116695) (lf 1144001175226703902) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 16845873339) (lf 9372026945722454507560) (lf 16845873339) (lf 16845873339)) (node (lf 8120901705) (lf 135250266038390) (lf 8120901705) (lf 8120901705)) (node (lf 139105067229371) (lf 115459056353300) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 10773132750418941878306) (lf 1144046255204073507) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1564833) (lf 8855401027962940342330) (lf 1564833) (lf 1564833)) (node (lf 14967070935) (lf 7453115184498247565320) (lf 14967070935) (lf 14967070935)) (node (lf 3457297) (lf 1108000964973576214) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1188989886728896521) (lf 3342663) (lf 9224416963235979001894) (lf 1188989886728896521)) (node (lf 11879686285) (lf 8043492068447412797464) (lf 11879686285) (lf 11879686285)) (node (lf 119860593516738) (lf 747686057956655112) (lf 119860593516738) (lf 119860593516738)) (node (lf 16174915757) (lf 1098955282677153804) (lf 16174915757) (lf 16174915757))) (node (node (lf 87420906365063) (lf 3473785) (lf 87420906365063) (lf 87420906365063)) (node (lf 12416622757) (lf 7822338308443889827870) (lf 12416622757) (lf 12416622757)) (node (lf 8929206034056095482002) (lf 107756703195156) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 69826975031351) (lf 6125057700878335901710) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 120407060603027) (lf 1080959575597105187) (lf 120407060603027) (lf 120407060603027)) (node (lf 4094074925) (lf 9150485876150976970798) (lf 4094074925) (lf 4094074925)) (node (lf 67626072694859) (lf 1125990077601628196) (lf 67626072694859) (lf 67626072694859)) (node (lf 16980549853) (lf 1098969576328445972) (lf 16980549853) (lf 16980549853))) (node (node (lf 1026919682631049348) (lf 8043465042451602014224) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1613893) (lf 9150548940839411433544) (lf 1613893) (lf 1613893)) (node (lf 663585) (lf 84671522308104) (lf 663585) (lf 663585)) (node (lf 3522841) (lf 1098969578879221798) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110512261177481) (lf 3277139) (lf 9224416983027188301898) (lf 110512261177481)) (node (lf 11142112670088899641358) (lf 7379535382582227583000) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 13758931085) (lf 88520081440780) (lf 13758931085) (lf 13758931085)) (node (lf 8523702319) (lf 7748380185467472363532) (lf 8523702319) (lf 8523702319))) (node (node (lf 9346855575561) (lf 702640709056036880) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577454263) (lf 9150368779262130241576) (lf 16577454263) (lf 16577454263)) (node (lf 121510330785989) (lf 17248239638) (lf 121510330785989) (lf 121510330785989)) (node (lf 9372058511608756486326) (lf 8560172033800502018062) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 85837127663781805736230924) (lf 981886979388424227) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228341815) (lf 9371765743541136310324) (lf 4228341815) (lf 4228341815)) (node (lf 9224371956933029675210) (lf 1157552660737228868) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105599) (lf 1126035154961088532) (lf 2105599) (lf 2105599))) (node (node (lf 1035923583082487942) (lf 9150296708473952649232) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7822338331541218279556) (lf 9372081008709192351820) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9445732885817342951584) (lf 1044919785072951304) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3211559) (lf 1108000967389790290) (lf 3211559) (lf 3211559)))) (node (node (node (lf 42334217674763) (lf 3195235) (lf 42334217674763) (lf 42334217674763)) (node (lf 7583703081) (lf 7895918118056491204636) (lf 7583703081) (lf 7583703081)) (node (lf 5436465225) (lf 1157552656979132428) (lf 5436465225) (lf 5436465225)) (node (lf 2007283) (lf 9002956940865608237068) (lf 2007283) (lf 2007283))) (node (node (lf 7674638256168252833928) (lf 1143997876691820568) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639145) (lf 8855337967672552390696) (lf 12416639145) (lf 12416639145)) (node (lf 5839151127) (lf 90170289299492) (lf 5839151127) (lf 5839151127)) (node (lf 69827377979499) (lf 9076897040647423164430) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 999903581619609754) (lf 963886874261880867) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 17114325175) (lf 9371900852629469298742) (lf 17114325175) (lf 17114325175)) (node (lf 16980353243) (lf 1157559258746617938) (lf 16980353243) (lf 16980353243)) (node (lf 3416479) (lf 1125990074983677974) (lf 3416479) (lf 3416479))) (node (node (lf 97318121824421) (lf 7600959357463881646096) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259970569) (lf 9372081013107238862932) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876133) (lf 7453367386077380771848) (lf 1876133) (lf 1876133)) (node (lf 3408175) (lf 7748515306650433257508) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 13221601413) (lf 3547567) (lf 7453367402570055188518) (lf 13221601413)) (node (lf 12483674284) (lf 6641530511643681980440) (lf 12483674284) (lf 12483674284)) (node (lf 58829040082955) (lf 10805788801) (lf 58829040082955) (lf 58829040082955)) (node (lf 132506789159081) (lf 9002650696090946486284) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1171471) (lf 3277173) (lf 1171471) (lf 1171471)) (node (lf 16308953235) (lf 7379454321087469649950) (lf 16308953235) (lf 16308953235)) (node (lf 1522266157846528083) (lf 1157552657113350158) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104664330421) (lf 1098956382188781582) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 84628054252200188107210772) (lf 963862685005709347) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16845889723) (lf 7822230229749414133804) (lf 16845889723) (lf 16845889723)) (node (lf 14564384969) (lf 747687700647411745) (lf 14564384969) (lf 14564384969)) (node (lf 1144052860663513274) (lf 137449289236500) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 99517413531813) (lf 1144052852273938467) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548449) (lf 9298140900131284402234) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 639585915219591176) (lf 14967038159) (lf 14967038159)) (node (lf 3195157) (lf 747687708432056356) (lf 3195157) (lf 3195157)))) (node (node (node (lf 110510650499207) (lf 3457353) (lf 7748542345840383574084) (lf 110510650499207)) (node (lf 1417381) (lf 9371657641756916432920) (lf 1417381) (lf 1417381)) (node (lf 12249052440094493409292) (lf 1157536164036034568) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16980222125) (lf 882790198755753996) (lf 16980222125) (lf 16980222125))) (node (node (lf 113810124972175) (lf 3219847) (lf 113810124972175) (lf 113810124972175)) (node (lf 16443154597) (lf 7896161313535881281566) (lf 16443154597) (lf 16443154597)) (node (lf 51132995625029) (lf 115454224113684) (lf 51132995625029) (lf 51132995625029)) (node (lf 1684415537855774774) (lf 9002749776382260445198) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 837756402579759250) (lf 981883680853491747) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8389107757) (lf 8855364992568851546158) (lf 8389107757) (lf 8389107757)) (node (lf 138003542139091) (lf 1157536166049300518) (lf 138003542139091) (lf 138003542139091)) (node (lf 8523833439) (lf 945863679390810132) (lf 8523833439) (lf 8523833439))) (node (node (lf 1324083581899038754) (lf 5829873768000938803216) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 178126521434181) (lf 9371927884122838220872) (lf 178126521434181) (lf 178126521434181)) (node (lf 1827025) (lf 1044909887320129544) (lf 1827025) (lf 1827025)) (node (lf 3473693) (lf 945863684222763076) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7379454313395251101828) (lf 3359067) (lf 9224480037820018114642) (lf 7379454313395251101828)) (node (lf 11745419407) (lf 7896107267041817853976) (lf 11745419407) (lf 11745419407)) (node (lf 5302214671) (lf 88521021947916) (lf 5302214671) (lf 5302214671)) (node (lf 1648386740367212590) (lf 9224119711366920847372) (lf 1648386740367212590) (lf 1648386740367212590))) (node (node (lf 82208726765350394861289480) (lf 927820693310300176) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1515577) (lf 7822230227550390878248) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406084) (lf 141298384551958) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 113643749955258445950812216) (lf 7748542316153569624078) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 990895282853224602) (lf 981894675969933347) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4228309039) (lf 9371909858729212428340) (lf 4228309039) (lf 4228309039)) (node (lf 9224362949183415074970) (lf 1157560357318737988) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162371) (lf 111061009776662) (lf 3162371) (lf 3162371))) (node (node (lf 26940786663461) (lf 7895963147455695224848) (lf 26940786663461) (lf 26940786663461)) (node (lf 5839118409) (lf 9298122896727891165262) (lf 5839118409) (lf 5839118409)) (node (lf 1990885) (lf 6125057697579801018376) (lf 1990885) (lf 1990885)) (node (lf 3326247) (lf 1126027460527210600) (lf 3326247) (lf 3326247)))) (node (node (node (lf 42334217805837) (lf 3342691) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702673) (lf 8043537106642709839900) (lf 11879702673) (lf 11879702673)) (node (lf 5436448785) (lf 88520215658510) (lf 5436448785) (lf 5436448785)) (node (lf 16846315731) (lf 9076897039547911536652) (lf 16846315731) (lf 16846315731))) (node (node (lf 29139004497941) (lf 981870486713819164) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622745) (lf 8855364989270316662824) (lf 12416622745) (lf 12416622745)) (node (lf 7986667543) (lf 111061009776673) (lf 7986667543) (lf 7986667543)) (node (lf 68727732002875) (lf 90162369576980) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 270367) (lf 1144030862041055267) (lf 270367) (lf 270367)) (node (lf 516145) (lf 9150666024534118629430) (lf 516145) (lf 516145)) (node (lf 14832803997) (lf 1099005863232700520) (lf 14832803997) (lf 14832803997)) (node (lf 3547567) (lf 1107976775717404694) (lf 3547567) (lf 3547567))) (node (node (lf 128104984289447) (lf 9298059812248247402512) (lf 128104984289447) (lf 128104984289447)) (node (lf 128107668906181) (lf 9371927891819419615318) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 7748542312855034740744) (lf 16577798375) (lf 16577798375)) (node (lf 3391797) (lf 9224254832549881741348) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 1106053) (lf 3359035) (lf 9224281854147646013476) (lf 1106053)) (node (lf 128104984289445) (lf 8855364976076177129488) (lf 128104984289445) (lf 128104984289445)) (node (lf 972891882211803272) (lf 9372081014206750490710) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 66528037642313) (lf 9002956938666584981512) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552868493) (lf 3211631) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879653521) (lf 7379517370382741323804) (lf 11879653521) (lf 11879653521)) (node (lf 14027448521) (lf 141297580097550) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867061) (lf 909805195020632078) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1243039680132513813) (lf 900806791724818462) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1531963) (lf 9150548923247225389096) (lf 1531963) (lf 1531963)) (node (lf 1108007568621101266) (lf 141301338292306) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 67627146502203) (lf 134148203397140) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1319069) (lf 1144031961552699427) (lf 1319069) (lf 1319069)) (node (lf 466993) (lf 9150485882748046737466) (lf 466993) (lf 466993)) (node (lf 6376087639) (lf 1126034055449444385) (lf 6376087639) (lf 6376087639)) (node (lf 3326217) (lf 1107993268392067094) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208351879) (lf 3293509) (lf 7748542329347709157414) (lf 11208351879)) (node (lf 1417261) (lf 9371648634557661675544) (lf 1417261) (lf 1417261)) (node (lf 12175328513094859710474) (lf 1157503178686709768) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 9150666052579047833768) (lf 1044912086343385100) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 43432789811215) (lf 3252619) (lf 43432789811215) (lf 43432789811215)) (node (lf 133053390684306) (lf 9371729702649489375262) (lf 133053390684306) (lf 133053390684306)) (node (lf 118211795902611) (lf 17247158292) (lf 118211795902611) (lf 118211795902611)) (node (lf 9150688575524852891828) (lf 882790198889971726) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 118759605141657) (lf 963864884028997667) (lf 118759605141657) (lf 118759605141657)) (node (lf 16845856923) (lf 9371756733043346669614) (lf 16845856923) (lf 16845856923)) (node (lf 14564368537) (lf 1157536165915082788) (lf 14564368537) (lf 14564368537)) (node (lf 68727732084829) (lf 1044925280483049492) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 99517413499013) (lf 6346364587667236257808) (lf 99517413499013) (lf 99517413499013)) (node (lf 1450145) (lf 9371864833728054919240) (lf 1450145) (lf 1450145)) (node (lf 17114587295) (lf 7453124191697502322696) (lf 17114587295) (lf 17114587295)) (node (lf 3277079) (lf 1098968479367594020) (lf 3277079) (lf 3277079)))) (node (node (node (lf 92918464454789) (lf 3342667) (lf 9003056050843736145988) (lf 92918464454789)) (node (lf 11879686309) (lf 6641602569237720039448) (lf 11879686309) (lf 11879686309)) (node (lf 112713566560397) (lf 1098966828892192776) (lf 112713566560397) (lf 112713566560397)) (node (lf 138553767592108) (lf 1107970180124688396) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 113811198828687) (lf 3416479) (lf 113811198828687) (lf 113811198828687)) (node (lf 65424633159703) (lf 9372080983420424912926) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610181) (lf 141302814277652) (lf 64327403610181) (lf 64327403610181)) (node (lf 140204310192311) (lf 7748380186566983991310) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1286173) (lf 963870381587218467) (lf 1286173) (lf 1286173)) (node (lf 16980091067) (lf 9150548926545760272430) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356819) (lf 1157559255793827878) (lf 138003676356819) (lf 138003676356819)) (node (lf 1153061709118423230) (lf 1107996566926999572) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 127005875314855) (lf 6641539514444890226704) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377215173) (lf 8043708269816829296716) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105565) (lf 945830694041600008) (lf 2105565) (lf 2105565)) (node (lf 3178789) (lf 945866982757646410) (lf 3178789) (lf 3178789)))) (node (node (node (lf 5033271307) (lf 3408225) (lf 5033271307) (lf 5033271307)) (node (lf 3288719401) (lf 7896161310237346398232) (lf 3288719401) (lf 3288719401)) (node (lf 122609439694991) (lf 882794047046451212) (lf 122609439694991) (lf 122609439694991)) (node (lf 13577380161131920359472) (lf 9076680866765797359628) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 79724190736521) (lf 711652306357305368) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639465) (lf 9371765736944066543656) (lf 3825639465) (lf 3825639465)) (node (lf 1098999269854716100) (lf 127554154201110) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 136905641107641) (lf 8560235084195285319694) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 52228882882575) (lf 954876376337989667) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341855) (lf 9372080995515052818484) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 1098989367538040865) (lf 6241820749) (lf 6241820749)) (node (lf 3252619) (lf 137449289236502) (lf 3252619) (lf 3252619))) (node (node (lf 26940786647049) (lf 7379508356586416799760) (lf 26940786647049) (lf 26940786647049)) (node (lf 1646665) (lf 9150666037728258162766) (lf 1646665) (lf 1646665)) (node (lf 133056343867586) (lf 7231871349203642138632) (lf 133056343867586) (lf 133056343867586)) (node (lf 3522857) (lf 7453232293481722200100) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 9224317882944665042980) (lf 1597575)) (node (lf 128104984289417) (lf 9372026932528314974224) (lf 128104984289417) (lf 128104984289417)) (node (lf 8560262142083443753096) (lf 9372063002007264231514) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621361844068098120) (lf 9224479997138087886856) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 112711552966797) (lf 3342703) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282405011) (lf 7896107269240841109532) (lf 12282405011) (lf 12282405011)) (node (lf 16174948557) (lf 747675612126429198) (lf 16174948557) (lf 16174948557)) (node (lf 1675407239156768820) (lf 1107963581577723918) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 47832447049751) (lf 963857187447529502) (lf 47832447049751) (lf 47832447049751)) (node (lf 1414197357364871227) (lf 9150566937645734903848) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 5973401685) (lf 141303619993716) (lf 5973401685) (lf 5973401685)) (node (lf 13946306040904549089338) (lf 91269800181780) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 319523) (lf 1135026961187029027) (lf 319523) (lf 319523)) (node (lf 1564861) (lf 9298086856935755857978) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 630578716099051528) (lf 6376054815) (lf 6376054815)) (node (lf 3375377) (lf 1126010965704917014) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40133852274697) (lf 3227975) (lf 9002956955159259398182) (lf 40133852274697)) (node (lf 1351112876580175884) (lf 6862900447727854010392) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 981897982156300482) (lf 141296371154952) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 8255266891) (lf 882782497342144524) (lf 8255266891) (lf 8255266891))) (node (node (lf 43433863536651) (lf 3408249) (lf 43433863536651) (lf 43433863536651)) (node (lf 11363464596172608667668) (lf 7896026205547059920926) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8043744303020015894674) (lf 141298250317844) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69827109511255) (lf 1098962981004148750) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 102815008792731) (lf 954870335063883822) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094124077) (lf 9371765740242601426990) (lf 4094124077) (lf 4094124077)) (node (lf 9150562459341049888920) (lf 1157559255659610148) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 14020102025499227422780) (lf 882796790993436692) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 1026919682631073957) (lf 7600743184681767469072) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1614019) (lf 9371873840927309676616) (lf 1614019) (lf 1614019)) (node (lf 761889) (lf 9076437670186895654920) (lf 761889) (lf 761889)) (node (lf 3424537) (lf 909818394529316902) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110512261111941) (lf 3162451) (lf 9076743951245441122378) (lf 110512261111941)) (node (lf 1433647) (lf 7379508360984463310872) (lf 1433647) (lf 1433647)) (node (lf 14027432133) (lf 1157562552315494408) (lf 14027432133) (lf 14027432133)) (node (lf 8523751471) (lf 7748371178268217606156) (lf 8523751471) (lf 8523751471))) (node (node (lf 927837191354318991) (lf 3383707) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16577405111) (lf 7895990182247599030312) (lf 16577405111) (lf 16577405111)) (node (lf 102762974726248130400518164) (lf 141303753916436) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9372063017957968232630) (lf 9224119712466432475150) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10478164982626875768844) (lf 1144014369366392867) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12684992669) (lf 9372062977818008420398) (lf 12684992669) (lf 12684992669)) (node (lf 120410684874907) (lf 945863679390810145) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056893) (lf 1126015363751493652) (lf 1056893) (lf 1056893))) (node (node (lf 127005875298439) (lf 7822131135164449013776) (lf 127005875298439) (lf 127005875298439)) (node (lf 117111747289221) (lf 9371900864724097204300) (lf 117111747289221) (lf 117111747289221)) (node (lf 1777825) (lf 882790198487318536) (lf 1777825) (lf 1777825)) (node (lf 3309861) (lf 1126010967852793930) (lf 3309861) (lf 3309861)))) (node (node (node (lf 42332338626571) (lf 3514795) (lf 42332338626571) (lf 42332338626571)) (node (lf 3288702993) (lf 9372080980121890029592) (lf 3288702993) (lf 3288702993)) (node (lf 122059751022734) (lf 945832896219463692) (lf 122059751022734) (lf 122059751022734)) (node (lf 16577896691) (lf 9076707888363561631756) (lf 16577896691) (lf 16577896691))) (node (node (lf 6493974569610265067656) (lf 963853888912646168) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8120639529) (lf 7600959370658021179432) (lf 8120639529) (lf 8120639529)) (node (lf 6376054867) (lf 141303753916438) (lf 6376054867) (lf 6376054867)) (node (lf 9445854497302006923448) (lf 9003056021156922195982) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 122606218076303) (lf 981897981551394894) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325179) (lf 7896134305132256542774) (lf 17114325179) (lf 17114325179)) (node (lf 8389369885) (lf 1044950573076250706) (lf 8389369885) (lf 8389369885)) (node (lf 3318163) (lf 945846087204503574) (lf 3318163) (lf 3318163))) (node (node (lf 89464347790445215167578120) (lf 9371765723749927010320) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 4899512329) (lf 9371909876321398472788) (lf 4899512329) (lf 4899512329)) (node (lf 15638241445) (lf 9002758780282980319240) (lf 15638241445) (lf 15638241445)) (node (lf 3457325) (lf 9076545771971115532324) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 11074084997) (lf 3473729) (lf 9076897052742051069988) (lf 11074084997)) (node (lf 8560118009301034123400) (lf 6198808653873847435288) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 43435877294091) (lf 9372081028500401651824) (lf 43435877294091) (lf 43435877294091)) (node (lf 132506789404841) (lf 6124958620587021942796) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 918828892453732493) (lf 3482023) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16308936851) (lf 9371900838335818137628) (lf 16308936851) (lf 16308936851)) (node (lf 16174948497) (lf 945844441963970574) (lf 16174948497) (lf 16174948497)) (node (lf 134706483601589) (lf 882783596853772302) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1253401) (lf 927833887449874467) (lf 1253401) (lf 1253401)) (node (lf 12685107355) (lf 9372062974519473537064) (lf 12685107355) (lf 12685107355)) (node (lf 5973286937) (lf 141303754211446) (lf 5973286937) (lf 5973286937)) (node (lf 139105067032763) (lf 127553684439060) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1315075283132653602) (lf 1144046259834699888) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 2105535) (lf 9150548933142830039098) (lf 2105535) (lf 2105535)) (node (lf 14967070927) (lf 7748263089678137262088) (lf 14967070927) (lf 14967070927)) (node (lf 3490065) (lf 1126015363751493654) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1188989886728962057) (lf 3375433) (lf 9076897053841562697766) (lf 1188989886728962057)) (node (lf 1450157) (lf 8855148807692109463576) (lf 1450157) (lf 1450157)) (node (lf 1679437) (lf 1157516372826439688) (lf 1679437) (lf 1679437)) (node (lf 16980418765) (lf 1107962482066112524) (lf 16980418765) (lf 16980418765))) (node (node (lf 96216999387271) (lf 3506553) (lf 96216999387271) (lf 96216999387271)) (node (lf 16443187381) (lf 7896134291938117009438) (lf 16443187381) (lf 16443187381)) (node (lf 1744981) (lf 107762944606228) (lf 1744981) (lf 1744981)) (node (lf 1684415537923154006) (lf 7231862345302922264590) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 120409073885339) (lf 1144009971319816227) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094074909) (lf 9371846805035894243374) (lf 4094074909) (lf 4094074909)) (node (lf 12765696389844770185298) (lf 1157562554194542628) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 9445872513900345000124) (lf 1107976775717404692) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1368103) (lf 8855121781696298680336) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 9298122893429356281928) (lf 46734412161093) (lf 46734412161093)) (node (lf 106390194915959185433296928) (lf 747672307484491784) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375389) (lf 1107976778133979174) (lf 3375389) (lf 3375389)))) (node (node (node (lf 110512261243017) (lf 3293523) (lf 9224471026222716846154) (lf 110512261243017)) (node (lf 11879702695) (lf 7527172385566955733016) (lf 11879702695) (lf 11879702695)) (node (lf 8117504253868195217548) (lf 141296639574028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7181295663) (lf 8560036924712169029644) (lf 7181295663) (lf 7181295663))) (node (node (lf 26939175854093) (lf 711647908310794256) (lf 26939175854093) (lf 26939175854093)) (node (lf 16577388711) (lf 9297942731852075089960) (lf 16577388711) (lf 16577388711)) (node (lf 134704470319301) (lf 90170758299670) (lf 134704470319301) (lf 134704470319301)) (node (lf 2039929) (lf 9002893891570336563214) (lf 2039929) (lf 2039929))) (node (node (lf 121506572230797) (lf 1080966172666970147) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228341807) (lf 9371864822732938641460) (lf 4228341807) (lf 4228341807)) (node (lf 8191345281055680184474) (lf 1098986069003108385) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105597) (lf 90170288537622) (lf 2105597) (lf 2105597))) (node (node (lf 1035927981128999046) (lf 9371657637358869921808) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8412634141899923931268) (lf 8043744299713359953998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876579) (lf 1098962980601495560) (lf 876579) (lf 876579)) (node (lf 3227943) (lf 1126015365899305042) (lf 3227943) (lf 3227943)))) (node (node (node (lf 24740957921293) (lf 3228003) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703057) (lf 9371657643955939688476) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 1098955282677243916) (lf 5436465169) (lf 5436465169)) (node (lf 16846348531) (lf 9076743917160580661260) (lf 16846348531) (lf 16846348531))) (node (node (lf 1269907) (lf 711654505380560924) (lf 1269907) (lf 1269907)) (node (lf 12416639129) (lf 9150485872852442087464) (lf 12416639129) (lf 12416639129)) (node (lf 65426781003799) (lf 91270270894118) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979483) (lf 9224470993237368012814) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 8191210140627843104910) (lf 981901273039798307) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819226783) (lf 8855401025763917086774) (lf 12819226783) (lf 12819226783)) (node (lf 14832853149) (lf 1108000967859552338) (lf 14832853149) (lf 14832853149)) (node (lf 3449251) (lf 882796790993436694) (lf 3449251) (lf 3449251))) (node (node (lf 101716168335525) (lf 7822320286348798918672) (lf 101716168335525) (lf 101716168335525)) (node (lf 99135754527527676485861384) (lf 8855419057754612645974) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 7748515291257270468616) (lf 16443547845) (lf 16443547845)) (node (lf 3440943) (lf 8560172045895129923620) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 13221798021) (lf 3178821) (lf 7748515307749944885286) (lf 13221798021)) (node (lf 12483674284) (lf 7379400274593406222360) (lf 12483674284) (lf 12483674284)) (node (lf 50033081278475) (lf 630578716837249032) (lf 50033081278475) (lf 50033081278475)) (node (lf 9150666052579048063176) (lf 84671790743564) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 17043571204107) (lf 3309941) (lf 17043571204107) (lf 17043571204107)) (node (lf 16308986003) (lf 7600815249972386922526) (lf 16308986003) (lf 16308986003)) (node (lf 185823237144659) (lf 1157559254183215118) (lf 185823237144659) (lf 185823237144659)) (node (lf 134705544077493) (lf 1107963581577740302) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 84628054252200188107210760) (lf 981877083783626787) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819325083) (lf 8043708252224643252268) (lf 12819325083) (lf 12819325083)) (node (lf 16711885015) (lf 747687708901818404) (lf 16711885015) (lf 16711885015)) (node (lf 1144052860663316666) (lf 747687700647411732) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 95119098552453) (lf 1144052856904466556) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105533) (lf 9371927876426256826426) (lf 2105533) (lf 2105533)) (node (lf 17114587351) (lf 639585915353808904) (lf 17114587351) (lf 17114587351)) (node (lf 3277077) (lf 882795697253416996) (lf 3277077) (lf 3277077)))) (node (node (node (lf 92919001325703) (lf 3539273) (lf 9224281871739832057924) (lf 92919001325703)) (node (lf 12684992653) (lf 6641584554839210524696) (lf 12684992653) (lf 12684992653)) (node (lf 114912724082885) (lf 945844441561317384) (lf 114912724082885) (lf 114912724082885)) (node (lf 138554573095116) (lf 909811796520026124) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 113811198713999) (lf 3244411) (lf 113811198713999) (lf 113811198713999)) (node (lf 134702591025317) (lf 9371900839435329765406) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327672045651) (lf 115459526115348) (lf 64327672045651) (lf 64327672045651)) (node (lf 140204444672231) (lf 9076536752677232869390) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 981871590655615122) (lf 1116991671687872547) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8389107741) (lf 9150512897748741242926) (lf 8389107741) (lf 8389107741)) (node (lf 121510733439131) (lf 945847192018108454) (lf 121510733439131) (lf 121510733439131)) (node (lf 8523833407) (lf 1044942872669356052) (lf 8523833407) (lf 8523833407))) (node (node (lf 1324087979945549858) (lf 6346382602065745772560) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 178126521466949) (lf 9298239987019668127816) (lf 178126521466949) (lf 178126521466949)) (node (lf 2105567) (lf 1107960283042840584) (lf 2105567) (lf 2105567)) (node (lf 3490077) (lf 1044942876025094212) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7379454317793297612932) (lf 3391835) (lf 9076897090125446414440) (lf 7379454317793297612932)) (node (lf 12819226767) (lf 9150485864056349065240) (lf 12819226767) (lf 12819226767)) (node (lf 5302214671) (lf 141297580081164) (lf 5302214671) (lf 5302214671)) (node (lf 1648379043382935598) (lf 7453367388276404027404) (lf 1648379043382935598) (lf 1648379043382935598))) (node (node (lf 82209907356971112272592904) (lf 954842291477176336) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825655861) (lf 7379517376979811090472) (lf 3825655861) (lf 3825655861)) (node (lf 990910679573217476) (lf 107762944606230) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 113643749955258445145505848) (lf 8560199055398266290190) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8117414157133615939724) (lf 981894683016511560) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228309023) (lf 8855419039062914973748) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956382669815962) (lf 1157562556342026308) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3187075) (lf 115459056353302) (lf 3187075) (lf 3187075))) (node (node (lf 31338833174565) (lf 8043537100045640073232) (lf 31338833174565) (lf 31338833174565)) (node (lf 179226167328840) (lf 9371909873022863589454) (lf 179226167328840) (lf 179226167328840)) (node (lf 1876163) (lf 7453223270889304653832) (lf 1876163) (lf 1876163)) (node (lf 3375401) (lf 1108019659087462516) (lf 3375401) (lf 3375401)))) (node (node (node (lf 9887797121270329483274) (lf 3178857) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 16174686383) (lf 6641602571436743295004) (lf 16174686383) (lf 16174686383)) (node (lf 7583965257) (lf 141296773791758) (lf 7583965257) (lf 7583965257)) (node (lf 2056435) (lf 84671924961294) (lf 2056435) (lf 2056435))) (node (node (lf 46731190542357) (lf 1134992876326117404) (lf 46731190542357) (lf 46731190542357)) (node (lf 16711622837) (lf 9150512894450206359592) (lf 16711622837) (lf 16711622837)) (node (lf 135804250415315) (lf 111061480194122) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727731871803) (lf 91262015422484) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270365) (lf 981902372551442467) (lf 270365) (lf 270365)) (node (lf 516129) (lf 9372026953419035902006) (lf 516129) (lf 516129)) (node (lf 16980353229) (lf 1157559260223012968) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 1125991174495322134) (lf 3383707) (lf 3383707))) (node (node (lf 101716168335497) (lf 9371846788543219826704) (lf 101716168335497) (lf 101716168335497)) (node (lf 119310502109321) (lf 9150666042126304673878) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257831) (lf 8560199052099731406856) (lf 15638257831) (lf 15638257831)) (node (lf 3359031) (lf 7748542328248197529636) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 1204357) (lf 3391803) (lf 8560235096289913225252) (lf 1204357)) (node (lf 101716168319113) (lf 9150512881256066826256) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044949476249731208) (lf 9150666044325327929434) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66528037642281) (lf 9076743914961557405704) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 95118293049477) (lf 3244399) (lf 95118293049477) (lf 95118293049477)) (node (lf 16174686377) (lf 7896026204447548293148) (lf 16174686377) (lf 16174686377)) (node (lf 16174948559) (lf 738668406630522894) (lf 16174948559) (lf 16174948559)) (node (lf 66528305913909) (lf 945833992576466958) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 30238650343447) (lf 927828389891694622) (lf 30238650343447) (lf 30238650343447)) (node (lf 172627486801979) (lf 9298122875837170237480) (lf 172627486801979) (lf 172627486801979)) (node (lf 135254427492562) (lf 127554154610792) (lf 135254427492562) (lf 135254427492562)) (node (lf 13946306041455445885018) (lf 135247849242644) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1319065) (lf 1144031966183538774) (lf 1319065) (lf 1319065)) (node (lf 466977) (lf 7822338323837052616762) (lf 466977) (lf 466977)) (node (lf 6376087631) (lf 1157562559563251828) (lf 6376087631) (lf 6376087631)) (node (lf 3195149) (lf 1126007667169984534) (lf 3195149) (lf 3195149)))) (node (node (node (lf 91268995678343) (lf 3342661) (lf 9002920926362240368678) (lf 91268995678343)) (node (lf 11068316686594672459788) (lf 6198817661073102192664) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12175328519691929477130) (lf 88519813005320) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 9150666052578913616040) (lf 1098955282677137420) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 43433863553039) (lf 3277175) (lf 43433863553039) (lf 43433863553039)) (node (lf 133053390700690) (lf 7379508364282998194206) (lf 133053390700690) (lf 133053390700690)) (node (lf 120410819158163) (lf 10805788692) (lf 120410819158163) (lf 120410819158163)) (node (lf 9298262528114529304756) (lf 909811796654243854) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 972878685320454280) (lf 981879282806915107) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16845856923) (lf 7600878309163263246382) (lf 16845856923) (lf 16845856923)) (node (lf 16711885001) (lf 945846092506480676) (lf 16711885001) (lf 16711885001)) (node (lf 68727732084797) (lf 1098968476816801812) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 125906229502117) (lf 6641512492847125954576) (lf 125906229502117) (lf 125906229502117)) (node (lf 2105521) (lf 8855365006862502707272) (lf 2105521) (lf 2105521)) (node (lf 778329) (lf 7748272096877392019464) (lf 778329) (lf 778329)) (node (lf 3293463) (lf 1107975678622351396) (lf 3293463) (lf 3293463)))) (node (node (node (lf 110510650499205) (lf 3391821) (lf 9076897070334237114436) (lf 110510650499205)) (node (lf 103915460010125) (lf 7379472332187444281368) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832738507) (lf 1157559253780561928) (lf 14832738507) (lf 14832738507)) (node (lf 8523751531) (lf 1125984578634203148) (lf 8523751531) (lf 8523751531))) (node (node (lf 783713206245908614) (lf 3441021) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11437260579666835849238) (lf 7379472340983537303592) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 51132995510293) (lf 134148203487252) (lf 51132995510293) (lf 51132995510293)) (node (lf 135805189939383) (lf 8560036925811680657422) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 51129237020685) (lf 981884780365135907) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685058221) (lf 9371909855430677545006) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066907) (lf 1107976778603741222) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153061708849987774) (lf 1126010965704917012) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 127004935774343) (lf 7379409277394614468624) (lf 127004935774343) (lf 127004935774343)) (node (lf 117111478853765) (lf 8043735291414593568844) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810593) (lf 1107960283042856968) (lf 1810593) (lf 1810593)) (node (lf 3195173) (lf 1044946174559977546) (lf 3195173) (lf 3195173)))) (node (node (node (lf 5033287691) (lf 3440993) (lf 5033287691) (lf 5033287691)) (node (lf 3288719377) (lf 9371909843336049639448) (lf 3288719377) (lf 3288719377)) (node (lf 122059751022794) (lf 1157532865769537548) (lf 122059751022794) (lf 122059751022794)) (node (lf 16175145169) (lf 9224254819355742208012) (lf 16175145169) (lf 16175145169))) (node (node (lf 97316511015049) (lf 878288798956634136) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825639449) (lf 7379535391378320605224) (lf 3825639449) (lf 3825639449)) (node (lf 1761367) (lf 141302814277654) (lf 1761367) (lf 1761367)) (node (lf 136904835801273) (lf 9002956941965119864846) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10551960982613844549654) (lf 963883575726948387) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 12819325111) (lf 8855337975369133785142) (lf 12819325111) (lf 12819325111)) (node (lf 6241820701) (lf 1157560357721391178) (lf 6241820701) (lf 6241820701)) (node (lf 3260675) (lf 747687700647411734) (lf 3260675) (lf 3260675))) (node (node (lf 57727112224777) (lf 9371756716550672252944) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436416069) (lf 9372026966613175435342) (lf 5436416069) (lf 5436416069)) (node (lf 1908965) (lf 7453232278088559411208) (lf 1908965) (lf 1908965)) (node (lf 3375405) (lf 7748380198661611896868) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597587) (lf 3375425) (lf 9003056033251550101540) (lf 1597587)) (node (lf 128105521160329) (lf 9372062961325334003728) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663051) (lf 9372081016405773746266) (lf 1663051) (lf 1663051)) (node (lf 1621361844068098088) (lf 639588114242846732) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 774704907479523460) (lf 3408241) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16308953269) (lf 7822338307344378200092) (lf 16308953269) (lf 16308953269)) (node (lf 14027432081) (lf 882794047180668942) (lf 14027432081) (lf 14027432081)) (node (lf 1675405039931916340) (lf 1125977980355641358) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1252047977422454807) (lf 981871586225446942) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1548475) (lf 9150666016837537234984) (lf 1548475) (lf 1548475)) (node (lf 8120901719) (lf 135250265948193) (lf 8120901719) (lf 8120901719)) (node (lf 140204713140467) (lf 107762474844180) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1351717) (lf 1144034160575987747) (lf 1351717) (lf 1351717)) (node (lf 1564857) (lf 9371873833230728282170) (lf 1564857) (lf 1564857)) (node (lf 6375989279) (lf 693631317555904520) (lf 6375989279) (lf 6375989279)) (node (lf 3408145) (lf 1044950569250865174) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40134926016521) (lf 3260743) (lf 9076743931454231822374) (lf 40134926016521)) (node (lf 11068316686594672459788) (lf 7379409281792660979736) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 113263389532354) (lf 88521021915144) (lf 113263389532354) (lf 113263389532354)) (node (lf 16980517069) (lf 945832893064855564) (lf 16980517069) (lf 16980517069))) (node (node (lf 43433863667727) (lf 3424633) (lf 43433863667727) (lf 43433863667727)) (node (lf 11363716799950966136868) (lf 7600959365160463040542) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8929188018558074372242) (lf 91270269943828) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69827109511223) (lf 1107970180258906126) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 120407194837147) (lf 963865983540641827) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094124061) (lf 7600959373956556062766) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 1107975679092113444) (lf 1794139) (lf 1794139)) (node (lf 14020102025498824769596) (lf 909818389160312852) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1026915284316102788) (lf 7822104113566684741648) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1663171) (lf 8043744296414825070664) (lf 1663171) (lf 1663171)) (node (lf 729169) (lf 9224011622776840503304) (lf 729169) (lf 729169)) (node (lf 3473689) (lf 945847191548346406) (lf 3473689) (lf 3473689)))) (node (node (node (lf 92919001391241) (lf 3195219) (lf 9224317903835385970762) (lf 92919001391241)) (node (lf 3288719399) (lf 7379517368183718068248) (lf 3288719399) (lf 3288719399)) (node (lf 114912724033677) (lf 725157614727577612) (lf 114912724033677) (lf 114912724033677)) (node (lf 7583948847) (lf 9224110704167666089996) (lf 7583948847) (lf 7583948847))) (node (node (lf 927837191354310790) (lf 119859854393379) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 135802102669479) (lf 8043564134837543878696) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530437) (lf 137449758998548) (lf 119311307530437) (lf 119311307530437)) (node (lf 9150697582724241866934) (lf 7453367389375915655182) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10478164998020239958036) (lf 1144021519950659638) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 16980091053) (lf 9372080992216517935150) (lf 16980091053) (lf 16980091053)) (node (lf 138003407855771) (lf 1044942872669356065) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056889) (lf 1099005860212703252) (lf 1056889) (lf 1056889))) (node (node (lf 819750800968704134) (lf 7895918111459421437968) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 125907840311429) (lf 9372026965513663807564) (lf 125907840311429) (lf 125907840311429)) (node (lf 2105553) (lf 909811796251590664) (lf 2105553) (lf 2105553)) (node (lf 3326245) (lf 1044950572606488658) (lf 3326245) (lf 3326245)))) (node (node (node (lf 24740957888523) (lf 3539297) (lf 24740957888523) (lf 24740957888523)) (node (lf 7583703085) (lf 7379409283991684235292) (lf 7583703085) (lf 7583703085)) (node (lf 122059683872910) (lf 1157540562351046668) (lf 122059683872910) (lf 122059683872910)) (node (lf 16846332147) (lf 9224281840953506480140) (lf 16846332147) (lf 16846332147))) (node (node (lf 7674638256168252850316) (lf 981868287690563608) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639513) (lf 7896107275837910876200) (lf 8120639513) (lf 8120639513)) (node (lf 52232641470487) (lf 141304022384662) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854496202495295672) (lf 9076842997451894620174) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 855771900802187406) (lf 1080977167783411747) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12819292335) (lf 9150512902146787754038) (lf 12819292335) (lf 12819292335)) (node (lf 14832853205) (lf 1157552661676752978) (lf 14832853205) (lf 14832853205)) (node (lf 3326211) (lf 1098968476816801814) (lf 3326211) (lf 3326211))) (node (node (lf 89464347826477860678582280) (lf 7379535378184181071888) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7047094345) (lf 9372026969911710318676) (lf 7047094345) (lf 7047094345)) (node (lf 2007269) (lf 9076545756577952743432) (lf 2007269) (lf 2007269)) (node (lf 3506477) (lf 9224119724561060380708) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 13221568645) (lf 3506497) (lf 9224471005331995918372) (lf 13221568645)) (node (lf 8560118009301034107016) (lf 6346382606463792283672) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 58829979623499) (lf 9372081032898448162936) (lf 58829979623499) (lf 58829979623499)) (node (lf 128108608430249) (lf 7748272099076415275020) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 918828892453707908) (lf 3539313) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12550856851) (lf 9372026939125384740892) (lf 12550856851) (lf 12550856851)) (node (lf 1728595) (lf 1157540562485264398) (lf 1728595) (lf 1728595)) (node (lf 136905641205941) (lf 909805195020648462) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13745439023113) (lf 954855485616750627) (lf 13745439023113) (lf 13745439023113)) (node (lf 16845873339) (lf 9372080988917983051816) (lf 16845873339) (lf 16845873339)) (node (lf 8120901657) (lf 137449759260794) (lf 8120901657) (lf 8120901657)) (node (lf 140204578660539) (lf 134150754304020) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1315079681179164706) (lf 1135043453861691427) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1548473) (lf 9298122885732774887482) (lf 1548473) (lf 1548473)) (node (lf 17114587355) (lf 9002641686692668473352) (lf 17114587355) (lf 17114587355)) (node (lf 3522833) (lf 1108013059601661974) (lf 3522833) (lf 3522833)))) (node (node (node (lf 84122371432583) (lf 3408201) (lf 9224471006431507546150) (lf 84122371432583)) (node (lf 12684992677) (lf 9150296712871999160344) (lf 12684992677) (lf 12684992677)) (node (lf 42336231399437) (lf 882794046778015752) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980418733) (lf 738675010679635980) (lf 16980418733) (lf 16980418733))) (node (node (lf 113809185431687) (lf 3187075) (lf 113809185431687) (lf 113809185431687)) (node (lf 12685058213) (lf 8855364983772758523934) (lf 12685058213) (lf 12685058213)) (node (lf 48933972369477) (lf 141300398063636) (lf 48933972369477) (lf 48933972369477)) (node (lf 1684415537923153974) (lf 7453223274187839537166) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 102815008776339) (lf 954862082686615587) (lf 102815008776339) (lf 102815008776339)) (node (lf 8389107765) (lf 7896134300734210031662) (lf 8389107765) (lf 8389107765)) (node (lf 12765696389844770185290) (lf 882796797234806822) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 2089087) (lf 1125991174495322132) (lf 2089087) (lf 2089087))) (node (node (lf 30239724216359) (lf 9150269686876188377104) (lf 30239724216359) (lf 30239724216359)) (node (lf 1459212463857270853) (lf 9371909869724328706120) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827037) (lf 882780298318872584) (lf 1827037) (lf 1827037)) (node (lf 3391773) (lf 1125991176643493926) (lf 3391773) (lf 3391773)))) (node (node (node (lf 6198790635083801870468) (lf 3342675) (lf 9224480033421971603530) (lf 6198790635083801870468)) (node (lf 11879702671) (lf 7600959361861928157208) (lf 11879702671) (lf 11879702671)) (node (lf 1695823) (lf 88520081457164) (lf 1695823) (lf 1695823)) (node (lf 8523472943) (lf 9002758782482003574796) (lf 8523472943) (lf 8523472943))) (node (node (lf 44531361898509) (lf 878288798419763216) (lf 44531361898509) (lf 44531361898509)) (node (lf 135802505322663) (lf 9371729708147047514152) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704738771141) (lf 141298250317846) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440393833) (lf 9076680867865308987406) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 846764701413228684) (lf 1144016568389681187) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4228341791) (lf 9150539922645040398388) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956933029675162) (lf 1157559257807093828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105593) (lf 91269800181782) (lf 2105593) (lf 2105593))) (node (node (lf 1035927981531652230) (lf 6641584550441164013584) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8412670170696942895236) (lf 8855401038958056620110) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 23757406242) (lf 1107970179856252936) (lf 23757406242) (lf 23757406242)) (node (lf 3260711) (lf 1099005862762938472) (lf 3260711) (lf 3260711)))) (node (node (node (lf 42333143965709) (lf 3260771) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702701) (lf 6641584557038233780252) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 1098966829160628236) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 9076842996352382992396) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 878288799225069596) (lf 14161240211) (lf 14161240211)) (node (lf 16711622839) (lf 9371846801737359360040) (lf 16711622839) (lf 16711622839)) (node (lf 6376054807) (lf 141298385502246) (lf 6376054807) (lf 6376054807)) (node (lf 69827377979451) (lf 9224480000436622770190) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 999903581619609742) (lf 1117009263874179107) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 17114325167) (lf 9150548930943806783542) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 1157560358258262098) (lf 14832804045) (lf 14832804045)) (node (lf 3482023) (lf 909818389160312854) (lf 3482023) (lf 3482023))) (node (node (lf 92919941079177) (lf 7896107262643771342864) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035269) (lf 9150566962934502342742) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 9002893888271801679880) (lf 16443547813) (lf 16443547813)) (node (lf 3457327) (lf 9002893903664964468772) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 882795696314450053) (lf 3195205) (lf 9002893904764476096550) (lf 882795696314450053)) (node (lf 1425580) (lf 7600761203478323494936) (lf 1425580) (lf 1425580)) (node (lf 58829174300683) (lf 725156514947497992) (lf 58829174300683) (lf 58829174300683)) (node (lf 9150666052579048063144) (lf 747674506507747340) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 25839664226315) (lf 3342709) (lf 25839664226315) (lf 25839664226315)) (node (lf 102266796671122) (lf 9371702681051725103134) (lf 102266796671122) (lf 102266796671122)) (node (lf 185823505580115) (lf 1157560353694859278) (lf 185823505580115) (lf 185823505580115)) (node (lf 9298276040563618513108) (lf 1125977980355657742) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 84628054252200188107194376) (lf 1144006672784883747) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16845889723) (lf 9372026947921477763116) (lf 16845889723) (lf 16845889723)) (node (lf 14564384921) (lf 747687706754334756) (lf 14564384921) (lf 14564384921)) (node (lf 1135045111048782010) (lf 882795691481792532) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 125905692598437) (lf 5756068777307456864272) (lf 125905692598437) (lf 125905692598437)) (node (lf 1515697) (lf 9150666026733141884986) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 6051171642093026263048) (lf 14967038111) (lf 14967038111)) (node (lf 3293461) (lf 909817295017689124) (lf 3293461) (lf 3293461)))) (node (node (node (lf 110511187370119) (lf 3195211) (lf 9002956971651933814852) (lf 110511187370119)) (node (lf 1548461) (lf 7379454317788934766616) (lf 1548461) (lf 1548461)) (node (lf 14027432139) (lf 1157540562082611208) (lf 14027432139) (lf 14027432139)) (node (lf 138554573095084) (lf 945840593539055628) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 96217938911367) (lf 3277179) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460773) (lf 9371909846634584522782) (lf 134702859460773) (lf 134702859460773)) (node (lf 64327135158341) (lf 141301337702420) (lf 64327135158341) (lf 64327135158341)) (node (lf 135805995245751) (lf 9224110705267177717774) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 981886983952629915) (lf 1135006070465789987) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107381) (lf 9298086850338686091310) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139083) (lf 1157540564095877158) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153061709118619870) (lf 1107993268392067092) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1324087980348203042) (lf 7379400270195359711248) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 117111747322053) (lf 9372026963314640552008) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826977) (lf 1125974681820758024) (lf 1826977) (lf 1826977)) (node (lf 3359007) (lf 1098986071553638468) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7379454317793767399558) (lf 3539291) (lf 9224480056511715786868) (lf 7379454317793767399558)) (node (lf 855780697969049742) (lf 9298059816646293913624) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 778319) (lf 738678858970333196) (lf 778319) (lf 778319)) (node (lf 1648386739964330030) (lf 7748515293456293724172) (lf 1648386739964330030) (lf 1648386739964330030))) (node (node (lf 82209907429036952849072140) (lf 981863889644052496) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655849) (lf 7896026211044618059816) (lf 3825655849) (lf 3825655849)) (node (lf 1098999269854716114) (lf 141300800765974) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 113643749955257345633878072) (lf 9002920913168100835342) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 990895282853224588) (lf 954875284275494988) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 8523341879) (lf 9371927873127721943092) (lf 8523341879) (lf 8523341879)) (node (lf 6241869901) (lf 945866983227408458) (lf 6241869901) (lf 6241869901)) (node (lf 3195139) (lf 127553684439062) (lf 3195139) (lf 3195139))) (node (node (lf 22542605918217) (lf 9371702673355143708688) (lf 22542605918217) (lf 22542605918217)) (node (lf 21878128712) (lf 8855419053356566134862) (lf 21878128712) (lf 21878128712)) (node (lf 1990887) (lf 7748371176069194350600) (lf 1990887) (lf 1990887)) (node (lf 3424553) (lf 1126034057596977268) (lf 3424553) (lf 3424553)))) (node (node (node (lf 95117487743109) (lf 3211625) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879686313) (lf 7822194192156302082076) (lf 11879686313) (lf 11879686313)) (node (lf 5436416017) (lf 88520215674894) (lf 5436416017) (lf 5436416017)) (node (lf 1990867) (lf 738668406630416398) (lf 1990867) (lf 1990867))) (node (node (lf 46732801155093) (lf 774706000279396382) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416524441) (lf 9298086847040151207976) (lf 12416524441) (lf 12416524441)) (node (lf 135804653068499) (lf 111061010227274) (lf 135804653068499) (lf 135804653068499)) (node (lf 69827243630683) (lf 111055640641556) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 270361) (lf 981902379597906006) (lf 270361) (lf 270361)) (node (lf 1056831) (lf 9372062982216054931510) (lf 1056831) (lf 1056831)) (node (lf 14832738461) (lf 1157560359734657128) (lf 14832738461) (lf 14832738461)) (node (lf 3178761) (lf 909834881834975254) (lf 3178761) (lf 3178761))) (node (node (lf 128105521160359) (lf 7822338300747308433424) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595131529) (lf 9372026971011221946454) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577781927) (lf 9002920909869565952008) (lf 16577781927) (lf 16577781927)) (node (lf 3408183) (lf 8560199067492894195748) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 1597573) (lf 3473723) (lf 9002956954059747770404) (lf 1597573)) (node (lf 128105521160357) (lf 8855391997673941401616) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044953874296242312) (lf 9298239996915272777818) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 62129453998121) (lf 9224317867551502254088) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112710479093893) (lf 3285391) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686353) (lf 9371765730346996776988) (lf 16174686353) (lf 16174686353)) (node (lf 14027448465) (lf 738678859104550926) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 1044913185855012878) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 47830836387863) (lf 954849988058570782) (lf 47830836387863) (lf 47830836387863)) (node (lf 1414197357364871227) (lf 9371909852132142661672) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 135254830153943) (lf 141302814687336) (lf 135254830153943) (lf 135254830153943)) (node (lf 13946306041455445884986) (lf 137447140933652) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1319057) (lf 1080983764853276707) (lf 1319057) (lf 1319057)) (node (lf 401441) (lf 7896134307331279798330) (lf 401441) (lf 401441)) (node (lf 6376087583) (lf 1157562559697469558) (lf 6376087583) (lf 6376087583)) (node (lf 3244301) (lf 945866977925742614) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3162439) (lf 9076707902657212792870) (lf 1122313)) (node (lf 1351112876781576228) (lf 6346391613663047041048) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 12175328519692063694858) (lf 141296371138568) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1007723) (lf 1107962482066096140) (lf 1007723) (lf 1007723))) (node (node (lf 25840603750411) (lf 3309943) (lf 25840603750411) (lf 25840603750411)) (node (lf 1482805) (lf 7822230222052832739358) (lf 1482805) (lf 1482805)) (node (lf 133605092909203) (lf 17248239636) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298276040562678857908) (lf 945840593673273358) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 972878685320454280) (lf 1144008871808172067) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548349) (lf 7896026214343152943150) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 1044925284308811812) (lf 14564270233) (lf 14564270233)) (node (lf 68727329235005) (lf 1107975676205760532) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 125905692565637) (lf 7379382255796850196496) (lf 125905692565637) (lf 125905692565637)) (node (lf 2105505) (lf 9150512912042392404040) (lf 2105505) (lf 2105505)) (node (lf 778321) (lf 8559928836122088685576) (lf 778321) (lf 778321)) (node (lf 3326231) (lf 1125990077131866148) (lf 3326231) (lf 3326231)))) (node (node (node (lf 92919001325701) (lf 3457357) (lf 9224471022924181962820) (lf 92919001325701)) (node (lf 12684992677) (lf 7822194189957278826520) (lf 12684992677) (lf 12684992677)) (node (lf 121509793849485) (lf 1107974028146950152) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584178255) (lf 6125057699778824273932) (lf 7584178255) (lf 7584178255))) (node (node (lf 927828394321764486) (lf 3473789) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11437512784544570728486) (lf 7379481348182792060968) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 64327135043605) (lf 141303619682324) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372063017957968363734) (lf 9002758783581515202574) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 51131384569877) (lf 1116992771199516707) (lf 51131384569877) (lf 51131384569877)) (node (lf 12685058205) (lf 9150666020136072118318) (lf 12685058205) (lf 12685058205)) (node (lf 122610245001371) (lf 1157560355305472038) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105473) (lf 1044950569250865172) (lf 2105473) (lf 2105473))) (node (node (lf 100617059360903) (lf 7526983229984559317008) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907571875973) (lf 8855392030659290234956) (lf 125907571875973) (lf 125907571875973)) (node (lf 1777873) (lf 738675010411200520) (lf 1777873) (lf 1777873)) (node (lf 3227941) (lf 1098989370088521802) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1155085) (lf 3473761) (lf 1155085) (lf 1155085)) (node (lf 7583703087) (lf 9372026936926361485336) (lf 7583703087) (lf 7583703087)) (node (lf 999913480378728590) (lf 945832893064945676) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 16175145137) (lf 8560199054298754662412) (lf 16175145137) (lf 16175145137))) (node (node (lf 114908697059465) (lf 927825091356811288) (lf 114908697059465) (lf 114908697059465)) (node (lf 8120639541) (lf 8855274917277769089064) (lf 8120639541) (lf 8120639541)) (node (lf 5973401683) (lf 141303619682326) (lf 5973401683) (lf 5973401683)) (node (lf 9445854497302812360888) (lf 9076743918260092289038) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10551960982613844549646) (lf 963883583041880142) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 12819325103) (lf 9150485880549023481910) (lf 12819325103) (lf 12819325103)) (node (lf 8389369933) (lf 1157562556744679498) (lf 8389369933) (lf 8389369933)) (node (lf 3285391) (lf 882795691481792534) (lf 3285391) (lf 3285391))) (node (node (lf 89462576903014139050622984) (lf 7379517363785671557136) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 5973286981) (lf 9372062995410194464846) (lf 5973286981) (lf 5973286981)) (node (lf 16443580645) (lf 7748380183268449107976) (lf 16443580645) (lf 16443580645)) (node (lf 3391789) (lf 8560036937906308562980) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 106662426886276) (lf 3408193) (lf 9076843009546522525732) (lf 106662426886276)) (node (lf 6789194545579406164104) (lf 9372080975723843518480) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 50033081294923) (lf 9298276037806919712880) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621357445551554600) (lf 693632417335984140) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 918820095555379332) (lf 3441009) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12550840467) (lf 8043708243428550230044) (lf 12550840467) (lf 12550840467)) (node (lf 16174948553) (lf 1157532865903755278) (lf 16174948553) (lf 16174948553)) (node (lf 1675407238955171892) (lf 738668406630432782) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1252047979033067543) (lf 1134993975837745182) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685107355) (lf 9298239969427482083368) (lf 12685107355) (lf 12685107355)) (node (lf 8120901717) (lf 135250736005238) (lf 8120901717) (lf 8120901717)) (node (lf 140204713140443) (lf 111061009776660) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 29140078370853) (lf 1135039055815114787) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564849) (lf 8043744288718243676218) (lf 1564849) (lf 1564849)) (node (lf 8523603999) (lf 7231754255613330292744) (lf 8523603999) (lf 8523603999)) (node (lf 3440913) (lf 1098993765584617494) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40134926082057) (lf 3293511) (lf 9224317884044176670758) (lf 40134926082057)) (node (lf 11879686309) (lf 7526983234382605828120) (lf 11879686309) (lf 11879686309)) (node (lf 119860459299010) (lf 738678858701897736) (lf 119860459299010) (lf 119860459299010)) (node (lf 16980517037) (lf 1044912086343401484) (lf 16980517037) (lf 16980517037))) (node (node (lf 9961448981879765196810) (lf 3449251) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 93091568025198314593222676) (lf 8043681222930297585694) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8929206032956583854226) (lf 141298384551956) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528440148023) (lf 1125984578768420878) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 102814874558611) (lf 981880382318559267) (lf 102814874558611) (lf 102814874558611)) (node (lf 8389107771) (lf 8855337970971087274030) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278219) (lf 1157560355171254308) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599029) (lf 945847186716147732) (lf 16980599029) (lf 16980599029))) (node (node (lf 1026919682362613892) (lf 7895891089861657165840) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1728707) (lf 8855401035659521736776) (lf 1728707) (lf 1728707)) (node (lf 729121) (lf 74768267247624) (lf 729121) (lf 729121)) (node (lf 3490073) (lf 1044926383350677542) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110511187435657) (lf 3227987) (lf 9003056054142271029322) (lf 110511187435657)) (node (lf 3154436111) (lf 9371765728147973521432) (lf 3154436111) (lf 3154436111)) (node (lf 121509793800333) (lf 1157503178955145228) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523702351) (lf 7231871351402665394188) (lf 8523702351) (lf 8523702351))) (node (node (lf 1187857) (lf 684626310546522128) (lf 1187857) (lf 1187857)) (node (lf 12819292327) (lf 8855220874082240544808) (lf 12819292327) (lf 12819292327)) (node (lf 134704738771155) (lf 10805788694) (lf 134704738771155) (lf 134704738771155)) (node (lf 9372063017957162926262) (lf 7748515294555805351950) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10478164998020239958028) (lf 954865381221548067) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16980091037) (lf 7822239241346715402292) (lf 16980091037) (lf 16980091037)) (node (lf 138003407790235) (lf 1044942876494856260) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056881) (lf 1126034055449444372) (lf 1056881) (lf 1056881))) (node (node (lf 1035927981531660455) (lf 8043492064049366286352) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 8412670172896167502018) (lf 9372062994310682837068) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1712289) (lf 945840593270620168) (lf 1712289) (lf 1712289)) (node (lf 3162407) (lf 1098993768135032914) (lf 3162407) (lf 3162407)))) (node (node (node (lf 42333143932939) (lf 3162467) (lf 42333143932939) (lf 42333143932939)) (node (lf 3288670225) (lf 7822131141761518780444) (lf 3288670225) (lf 3288670225)) (node (lf 5436465229) (lf 1044923633632083980) (lf 5436465229) (lf 5436465229)) (node (lf 16443662547) (lf 8560235083095773691916) (lf 16443662547) (lf 16443662547))) (node (node (lf 7674638256168252850312) (lf 1134990677302861848) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639157) (lf 8043681228427855724584) (lf 12416639157) (lf 12416639157)) (node (lf 7986667603) (lf 90170759266340) (lf 7986667603) (lf 7986667603)) (node (lf 2056315) (lf 9224416950041839468558) (lf 2056315) (lf 2056315))) (node (node (lf 999887088878043278) (lf 1144027563506122787) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 12819292319) (lf 7896161326730020814902) (lf 12819292319) (lf 12819292319)) (node (lf 14832853197) (lf 1098993765584617505) (lf 14832853197) (lf 14832853197)) (node (lf 3350935) (lf 1107975676205760534) (lf 3350935) (lf 3350935))) (node (node (lf 89464347826477860678565896) (lf 7527172381168909221904) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 7047028745) (lf 9372062998708729348180) (lf 7047028745) (lf 7047028745)) (node (lf 1876165) (lf 9224119709167897591816) (lf 1876165) (lf 1876165)) (node (lf 3359023) (lf 7453367401470543560740) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 11074117765) (lf 3522881) (lf 9224480012531250675748) (lf 11074117765)) (node (lf 12550791341) (lf 6420169582758764707864) (lf 12550791341) (lf 12550791341)) (node (lf 50032947060747) (lf 10805583892) (lf 50032947060747) (lf 50032947060747)) (node (lf 136904835899561) (lf 8559928838321111941132) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7527046286980976582788) (lf 3178869) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16308986039) (lf 9372080982320913285148) (lf 16308986039) (lf 16308986039)) (node (lf 50033618231379) (lf 1044923633766301710) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641074869) (lf 945833992576483342) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 31337759301641) (lf 954870334661230632) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564859) (lf 9371729710346070769708) (lf 1564859) (lf 1564859)) (node (lf 14564384981) (lf 141304022646906) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663513306) (lf 135250265948180) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1315079681447600162) (lf 1144050653250650147) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1548465) (lf 9371909862027747311674) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 9224002615577585745928) (lf 14967070879) (lf 14967070879)) (node (lf 3178773) (lf 1126035154961088534) (lf 3178773) (lf 3178773)))) (node (node (node (lf 92918464454791) (lf 3424585) (lf 9224480013630762303526) (lf 92918464454791)) (node (lf 11611185293) (lf 9297870665461944008728) (lf 11611185293) (lf 11611185293)) (node (lf 12249052440094493458444) (lf 1157532865501102088) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15369609389) (lf 747682209934393356) (lf 15369609389) (lf 15369609389))) (node (node (lf 96217938927759) (lf 3195259) (lf 96217938927759) (lf 96217938927759)) (node (lf 16443220149) (lf 9150512888952648220702) (lf 16443220149) (lf 16443220149)) (node (lf 64327403610195) (lf 111061479538708) (lf 64327403610195) (lf 64327403610195)) (node (lf 1684412239320891446) (lf 7748371179367729233934) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 120409073901723) (lf 963869282075574307) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094009373) (lf 8043708253324154880046) (lf 4094009373) (lf 4094009373)) (node (lf 121510733439179) (lf 1157532867514368038) (lf 121510733439179) (lf 121510733439179)) (node (lf 8523833463) (lf 909834881834975252) (lf 8523833463) (lf 8523833463))) (node (node (lf 10846928735012546469922) (lf 9297843639466133225488) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 178125984563269) (lf 8855419050058031251528) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827033) (lf 945830694041583624) (lf 1827033) (lf 1827033)) (node (lf 3440925) (lf 909834887203733572) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7379382255801213173892) (lf 3424597) (lf 9003056058540317540434) (lf 7379382255801213173892)) (node (lf 12819226791) (lf 7822320290746845429784) (lf 12819226791) (lf 12819226791)) (node (lf 647243) (lf 141296639590412) (lf 647243) (lf 647243)) (node (lf 1648386740367212622) (lf 9076545758776975998988) (lf 1648386740367212622) (lf 1648386740367212622))) (node (node (lf 44531361882121) (lf 783705503086960656) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974287311014) (lf 7379508369780556333096) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134705007206597) (lf 91270269943830) (lf 134705007206597) (lf 134705007206597)) (node (lf 113643749955258445950943288) (lf 9224254820455253835790) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 990879889489084556) (lf 927851487487967304) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8523341883) (lf 9371900851529957670964) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956933029609626) (lf 1107993271278157892) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105585) (lf 107762474844182) (lf 2105585) (lf 2105585))) (node (node (lf 1384489) (lf 7379454313390888255504) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 9150548944137946316878) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 1125984578365767688) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 1108013062017695848) (lf 3309863) (lf 3309863)))) (node (node (node (lf 42334217707533) (lf 3309923) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702697) (lf 7379454319987958022172) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 1107974028415385612) (lf 7583965261) (lf 7583965261)) (node (lf 2023667) (lf 9224416948942327840780) (lf 2023667) (lf 2023667))) (node (node (lf 1728659) (lf 954848888546943004) (lf 1728659) (lf 1728659)) (node (lf 12416622761) (lf 7896134297435675148328) (lf 12416622761) (lf 12416622761)) (node (lf 65427317907479) (lf 107762945310788) (lf 65427317907479) (lf 65427317907479)) (node (lf 68727732002907) (lf 10334945300) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1318945) (lf 1135023662652096547) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 9371909859828724056118) (lf 17114325151) (lf 17114325151)) (node (lf 16980353237) (lf 1157562557281550418) (lf 16980353237) (lf 16980353237)) (node (lf 3514795) (lf 945847186716147734) (lf 3514795) (lf 3514795))) (node (node (lf 128104447402149) (lf 9150485859658302554128) (lf 128104447402149) (lf 128104447402149)) (node (lf 114912455598217) (lf 9298140915524447191126) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 9076680864566774104072) (lf 15369543845) (lf 15369543845)) (node (lf 3506479) (lf 9076680879959936892964) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 9597689991) (lf 3227973) (lf 9076680881059448520742) (lf 9597689991)) (node (lf 1523884) (lf 7895909108658213191704) (lf 1523884) (lf 1523884)) (node (lf 58829979607051) (lf 1157502079175065608) (lf 58829979607051) (lf 58829979607051)) (node (lf 8855486620552901755048) (lf 882782497342128140) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 43431850270731) (lf 3162487) (lf 43431850270731) (lf 43431850270731)) (node (lf 133053390700724) (lf 9371720695450234617886) (lf 133053390700724) (lf 133053390700724)) (node (lf 185823505596499) (lf 1157562552718147598) (lf 185823505596499) (lf 185823505596499)) (node (lf 9298276040563618513076) (lf 738675010813853710) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 119309428007049) (lf 927836086473162787) (lf 119309428007049) (lf 119309428007049)) (node (lf 1532059) (lf 9372080991117006307372) (lf 1532059) (lf 1532059)) (node (lf 14564368585) (lf 1157516374705487908) (lf 14564368585) (lf 14564368585)) (node (lf 1144052310303523002) (lf 909817289648668692) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 99517145063557) (lf 5829855753602429288464) (lf 99517145063557) (lf 99517145063557)) (node (lf 1515681) (lf 9372026955618059157562) (lf 1515681) (lf 1515681)) (node (lf 17114587343) (lf 6124958618387998687240) (lf 17114587343) (lf 17114587343)) (node (lf 3326229) (lf 945846092036718628) (lf 3326229) (lf 3326229)))) (node (node (node (lf 110512261111943) (lf 3244363) (lf 9076743947946906239044) (lf 110512261111943)) (node (lf 1417357) (lf 7600815246673852039192) (lf 1417357) (lf 1417357)) (node (lf 121509793849541) (lf 1044923633363648520) (lf 121509793849541) (lf 121509793849541)) (node (lf 131956697825452) (lf 1044919785341386764) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 113810124955783) (lf 3375485) (lf 113810124955783) (lf 113810124955783)) (node (lf 1098981675520925860) (lf 9372026940224896368670) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 46734814781461) (lf 127550328414228) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204310323415) (lf 7231871352502177021966) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 981886983818403986) (lf 1144013269854748707) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12685107373) (lf 9371873826633658515502) (lf 12685107373) (lf 12685107373)) (node (lf 121510733373595) (lf 1044926383820439590) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153061709118619838) (lf 1126007667169984532) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 100617059377319) (lf 6198817656675055681552) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840344261) (lf 9372062992111659581512) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810649) (lf 84671522324488) (lf 1810649) (lf 1810649)) (node (lf 3490079) (lf 1107993270808395844) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7379454317793767399556) (lf 3318163) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1450033) (lf 9371846792941266337816) (lf 1450033) (lf 1450033)) (node (lf 647183) (lf 1157515273583230988) (lf 647183) (lf 647183)) (node (lf 1974385) (lf 8560172032700990390284) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849072136) (lf 1143993478645309456) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655833) (lf 8855256902879259574312) (lf 3825655833) (lf 3825655833)) (node (lf 1098997070630109380) (lf 115459526115350) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 136905775554793) (lf 9076707889463073259534) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1302559) (lf 981896874993221667) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 9372026952319524274228) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 1157540566511796298) (lf 8389369947) (lf 8389369947)) (node (lf 3219847) (lf 134150754304022) (lf 3219847) (lf 3219847))) (node (node (lf 57727112241189) (lf 9371720687753653223440) (lf 57727112241189) (lf 57727112241189)) (node (lf 21878194248) (lf 9298140911126400680014) (lf 21878194248) (lf 21878194248)) (node (lf 1892547) (lf 9076536749378697986056) (lf 1892547) (lf 1892547)) (node (lf 3457321) (lf 1126035157108605046) (lf 3457321) (lf 3457321)))) (node (node (node (lf 95118293082253) (lf 3309929) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686289) (lf 7379481341585722294300) (lf 11879686289) (lf 11879686289)) (node (lf 7583965201) (lf 141296773808142) (lf 7583965201) (lf 7583965201)) (node (lf 2007157) (lf 747675606019375118) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 783713199668355102) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622825) (lf 8043744278822639026216) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568621101266) (lf 141300801421386) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 69827243630651) (lf 115454224023572) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 270353) (lf 1080981565829988387) (lf 270353) (lf 270353)) (node (lf 499761) (lf 9372080996614564446262) (lf 499761) (lf 499761)) (node (lf 16980353181) (lf 1157562558757945448) (lf 16980353181) (lf 16980353181)) (node (lf 3211529) (lf 945863679390810134) (lf 3211529) (lf 3211529))) (node (node (lf 128104447402121) (lf 7896134284241535614992) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906121) (lf 9298276023513268551766) (lf 128107668906121) (lf 128107668906121)) (node (lf 135255501365414) (lf 9076707886164538376200) (lf 135255501365414) (lf 135255501365414)) (node (lf 3424567) (lf 9002920925262728740900) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p36780 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x217c411424d8ea235c43ab87530c7a0e841cd824d22de2d423b3c7cd21e20eea3afc1bb0c4e1f443ea875f0ece22dc452870b0d7214b427284b0849b1d443aa8b7d16d214443ab8b7b08f61d4c31d863d1a162dfc3a383a507261a0c19a82e71af61b7430d85fb115622b46a187710ee62304447872d0cc615ac1268273150e2cac4f5808b04ba02cc84b4d718ea225346b8861522af19f42f14d718ea225343ab87530c76455c685875516fa2dfc6bd868316a203dc6b851578eaa1d4c2e685c90cde1a742f183bd0c2a1002685c7510eaa2df43ab8b7b0ea617342e486010c062da468591570bda19bc31d869d077a10028abcd0b0ea21d5c5bd875516fa180c5b4860515c618044a683a1073619f407b82a11ae217c415f4d718eae1d4c1d283a10c7a066410a803f22d1342e3a8875716f61d545be860316d21d4c8b68d710c7a18ec8b88451077a1d4c3a88b7f0eaa2df45b8868122ae342a8b8c7510eae2dec3aa8b7d0c0a2b8c1d0839b22e245be0cc82be9ae345b43a8875516fa1d4c5bf85c90b8617bc26c8b710d0235c48b78d548f631de43d851718ea21d545be875316fe2d443418d710b92170c26c8d5516e245be25f8cc6a2db1d443ab8b7b0eaa2df43018b690c0217342e484010eae1d4c2f6863b0ea22dec3aa8b7d0c062da41de916b8ce21a728b4c04b001d459e66586d5198545961db91638baa206c8b0c8b510dd457e3ab875322bb17c431e4d0b8ea20e6c2e183a702ba2a1c6638d0b0b92456c52780fb16e2137418f867d0549456e2e483a70742048a84bc751129a170c1d383a10736455c685800f198e05745439097057e45528acc15d150d455e0798d0aa2ab0c7c14e50978ea217241d383a1212e004c5b8812701f6293a8a9c67b064603cc152515180ca108a8a7c1df1621422e2fa88518ce2422a3b2c00110a2221c3b2514d864604e28a5c5cd0b920064008840aa2931f3c3bec8b50ef9451e85381bca1d71f6487583dea28b03d400751438552065a8a0c7570ea618ea2c1c27d0332083a286c74d0a1a160c2d95133891244ca89fc5bb08d544f61c985bb02e544ee097800ea273060c0ac513783060d041b283a8a2430db40df9120a26b19b42f15133877a100a898c51f09b944a61d584830b2632ac89485d10852147c1eb4c6598c631941d4512f877a15d42294cab8ada15bc1eb4ca9995632a41d4512d8852119a407c80f071144ae151867d0ce21372894c48308cd449e25584ad0cf2155a892c20f042a17ec0ea512387560f52880c19904291b3e36591010d9219d428046cb8d961774367512185ae447e33b82a2a23b1de4436511b8ee622b288cc7130aad445e0c1857d0116056a434c77710d216ca116c567045a10e43f6884990d621223d0c8b90f41445646187f8a22714943754d338bd20f5262fca370d0628d262ecc5f18ba0ea2698cd311a660ea2888c185220a17241d4510f8ce6178a886c5fb0bc5442e2f285e2a2130d1413e83a882430614090416d830205b2656ccad195e0ea286bd0d70f41441e0c28527024944160c28124a20706041b4816ca203177c2fe8025001d43fe86b87d08f131f4c451878889db0eb421844e989da13a42d950fd9196200a87dc3210441213e42790f9914622ea5cdc23701192e6633b85e295d319dc3664ae7a14e06e2572c8710ba91c0e3ea86ff910e1e8a37ec5c30b7603dc07985548df317341d383a5010603b2378c7530ea21bc437c86ff0e06303237bc7570eaa2ba4572860315cd1bc63a987510de22e6c37b8ba08de31bf43788b98a1cf439c1ee50f790be20ba3b7c7d9093e1dbc42a50f5803e031a879d0930f9d43863ab875521c143c63b78824a1df1dbc3ec50ed8fb20f84875c76f106143a63af882907c1439e417885f0fad43963b28000a1c700540074b798eae1d54303860916f14386303860917f5437e27790dd87c2436e24f90d99052435e45c884c907f228c41f50cd8ea61d44866867b0e2d43561dd90d390361d6c3acc7590001434626e8b70a19b1d4c3a890cd0bb2427a867c76f0f99433686185c30b7642842a990cb875a432633d85e2a18f17bc86050c58cf6427a861c7530ea2177484f50c18eae1d4c85250bfa102212a858c7570ea642c23cbc8b50f2d42f611c81aca147062c85150bb90be214a43ac8750ba942e634390b78baa127443ac875216b221c42850b3842e18f2858c2390c7942be3ab8753215b10a431d50ab84ba0882854c5d510e21d7c11087d1049606f2853c5d50fa222e443850a5888218ea851c24f037942863a987510cf2427e1908718a13b077c0dd509b8032003a84cc0fd198d425e2e485c30036138a84ac8750ba9424e45a87c2a1231ac45a5508f8d6242363578be6a1171d543a982b90d3d42268428426a10f217c4204d239a46077c6b04b0d8eae1d543a88b13161a192c5684763884a20fc3b187618ec20002842d06d107d420e837883ca10322d440d507f81ee0a9283ec5d510ee1da63b58769000141ee00f800ea0f3062c2ea507787c241d6414875f0ebb1d7400050738baa0f84838c87120df22e4414506d8ec621ce43985d496431d543a98b2116761a0c59e4bdd97c2192c5ee506b8a021b1a834c8a310e5419e45c87d0a0cb062c0de50638eaa1d4c3a886cb0d8e0a242eb869ea0c30b4c82fc5fd0d91) (ReplayFast.packedGroup 6 0xe9c1d08393220a007c0ba51698f7a059a8afc8cb0f79456608e869302a143c645c88a0a1a317d434f509987d620e2695cb2b0771342e0788a0a989318245884bef8bea06ba5e7c60515e929a653486af14c92f363a987510eaa30543ab8c130b9a17242058bc10c0600ac6204ba38d5e2ff25b0c7550ea61d4460a86af18052d4e3a987510b760e4c1d3817515861d5460a87470b9a17242008c991aa233945e0816307ce16cc36e911b10c92d2e05980b5169a19345f44b23874a0e841cd83930042444258bc7570eaa14cc3a88c1114ce2c445de8609005e3102560c7570eaa17342e483a50742083c20185fb0c352aee34190988ff31b743fc88c311552aa61fe83d29547136c54fc0f7001d2a763ab87550bf607fc30e4a7389420502506c043008a14ca4f5c6710bc5279683885d493bb1d543a985c90b861a7c350866f09b5274e2e685c9007e10224b0c5cd074e0e9402880f090df21bc2ea41a58e4e277415387530eae1904111875112c21d545e78bd1179a17342e481a50d02274c8a085e50bde0934301840117450936694824d1aa1274e3a98757047219020d2c9dd0ea61d5c320875112c21d545e78bcd13a6069431d49dd8ea61d5c320875112c21d545e78bd1179a2d4c39386830472274e3a987570c82088c69591410bca17bc6bd8d550c0618141db8b2b03251c9e3ab87530bda18ea349c7b511861ea2312c7751121188e33f82be8a6718942eb862283470644082883305be1d5c3aa87530ea21d1c2e183a70736068c33f853315862afc560860313d61b7453988ad02ba1dcc447866304da09cc54f807f13a514ce0d185bb074e0e4c0b885330e4e1a4c4c2c0f3063e0a9241ccc3707d2310241bc6dd07e622c444988388e4f1d543a986a78bda19c434f46a18d4e176435045338eaa1d4c33885ed0d39068e0c88105106604242dd83a7072614cc39381a302e91c9e1f187570eaa1d4c3a883a107362b0c55f8ac11576180c34080fd188a35ec55485e50c4a082415f41a38b760e9c1c9817101e606440828109106614cc1f188370eaa1d441d0839b0e4e0afc0d1800f003e008c61985f105860f546248c370cee1b241f485f9188120de3a885c90b760ebc28089848347068c8af47278322041408488330a660e4c2dd83a702e2277416f87550ea21c9c5f780fd16c11c9e1f187510e8e17242dd860313ca1c9c331888f0ee620dc45683f30db6131c354850717d527963ab87551af6179430d89df8bba0a824eec7570eaa1d4c3a885c3074e0e841cd8993182630445f6868101fa03ec6228b5f152a007c15f815d0252005c00748338eae1d442dd83a7072611ec23e8471157e282c5f280b902e914ce2e485c309c60eac26e82df0eae1d442e685bb074e0e941c98533106605d455e8abf094609c41398a9d13a603bc0768011006e003a419c5c90b86138c1d584dd0eae1d442e683a7074a20cc55e8abf0946099c1398aa313a602cc007909b002a03c2419c5c90b86138c1d884dd0eae1d543a885bb074e0e4c0b880f5212e0fcc41c8775116220cc608826704e62d2c05b8a0c906717242dd87570ea21d1c36e86db0d521c9c2838bfc8e4f1d4c3a8826704da09c413987270d06283c05b8b4c8e4f1d441d0839b0e4e02dc4f289df22de2772393c75107420e6c5918b1722de2b52299c3b10b760e9c1c987270a6605d2393c7570eaa1d443a38abf1582180c1f98663106e22bc4474533813212541d882df02fa1d5c3aa87530ea21d1c2dd83a7072605c407a909707e620cc41b88390ef61dcc3ba88590f1e223c45880df0cc6282c6098c1117fa342c05c86dd09421c943938be518121614299509787561d5c3a883a50742180486886030c12425c58850d18c020eac3ab87550ea20e941d08c110c0e2c4c84bcd710046003c00d8015042935c61d283a10422084c697c01320f5342e04c82df02fa1d5c3a887470f1e204406f838914160d6405b8b4896fb1d5c3aa81a5033218925bdc20903592dc63ab87550ea6179c34e85dd0c352da63aa87530be645aa5a8c3bd09c52b8e1dc8a87a102209a1c1c27308fe03820c8c7510eaa2df43a98b7f0b92170c68581910bde17942f68d7b0d02138c5b841918ea21d545be87570ea617242e1863b03220e0c287851116e22da41de84da949f09cc23f8662911b0cd4396438383221d5c3a9863b0c7a1d442e183a707362d441c18a87011605721c1cd0b0ea21d545be875716f61d4c5bf87470b920e9c1d0856b06761cb44f588c107060bac176877115c6293c44681270cc6014c23d8b6896a31d443aa8b7d0ea62dfc2e485c30cfe1a0486849eb867615ac36e872d129b22ac3b3c8c3118106463ab87530c7618f468587510eaa2df45bd8b7f0e8e170c1d3839b03222b8c17582710ece253436e88ab115a1dc43b988c1111e198c2d4847f0e5a27ac19d808322b125363a8875516fa14548ad8a4e8ecf1d4c3a8875516fa2dfc1d0839b0cfe1a0c5a890b1057d1d7e2e683a7074a020c078424d87762094867819683231d5c3a9863b086618f41118d0b0ea2252c4a6875503ae0934337869d0d3e178c25984d3054e066407b82a506061d9c2fd85f903220e941d0839b0726347c69790a10ebe34c20c8c1910f861f2c3ad876b0f9e208c1dd81bb1a6d1d9e6948d510ece0642595c7cb0f9b)) (q (ReplayFast.packedGroup 6 0x136a22ec7570ea217242dd83a1072619ac33782d70a0645f2157c7570ea216ec1d38393051603cc0c88171020a2afa115d15b0b9a17241d283a1002e004400c820f01b7100c58b40b589c60afc5f68abb16bd02ce05887510eaa1d5c608915b14ce0bb428a817d0ea6304c4c987470b92170c05980270022046c00787af0eee22cc05a86010dba19fc3408bed01b303dc26e40b58ea21d543ab8c1122b6299c176851502fa02cc013811b0f521dc43f38cd9074a0e8467280b50422453c66a40b58ea21d5c03387531826063411b8b1d067208aa059c39301660e9412e80b4816733648ad80d90496036c8c080b30bd642c206dc09901621d443aa87571822456c53382ed0a2a05f40338991004e0044071811b1416015402b87ab03ae0f8c3b981b90f1e1f5c06d876b08e620bc1ee40d98ea21d5c5a480b501321d443aa87571822456c53382ed0a2a05f4033802701c6046c50587ab04ca1dcc3c780d8816b02cc11b821c816730ac66c87570ea20e941d0820f19aa077458840b18ea21d5c8ad8a6713260abc22e80b3016a2f94058845719ba0874041842c81631d443ab82af22b6299c22e80b1157e02d45f2858d01662d241af801f0046460430080990eaa3044176851502fa1d1c8bf86a90eea1b6a233c28916bd11763a887550eae304417685150e8e17342dd83a7074a0e4c0778021007200dc0ba8bcf0a662afc6728c9922fe05843548d070db622a43bd88030ea61d443ab8c13063e2e7c1978304855f1d443ab83a50726282c23382af004e007c010803f177a11f422e86010ace09745a445678ea21d5c2dd8393074e05d455f87551822456c53382ed0a2a05f4033874704ca02840708c7f0f1e45fc3b986a9115a1b6a22ec7510eae282c23382af007e2ef423e8021004e0e941d08211031a1d443ab915b14ce05f40338753182608dc58e833904d6089407087e711861e32157c4670ea21d5c505915b14ce0abc5de802b08ba308c3ab87510b9a16ec235845f17c9117600487570ea2264c3aa83a50742008c6b88c2b041e45fc2f585f90c350abe23387510eae282c3aa8c1122b6299c176851502fa1d4c60987470742274c300845d0132008c1578be508e645ec5a480bd157e16342b3837904d62c742c18b5f0d061b743bac8a90ef645a22b3c7510eaa1d5c608915b14ce0bb428a817d00ce1d1c1d0839301ba1e3c2b3877306b61dd28bdc7510eaa1d5c608915b14ce0bb428a817d00ce1d1c1d0839304ca03743c785670ee60d643bac8ad03221b6c35482d6855f1174011809908ce274c30087510eae456c5338a0b055e1d5460882ed0a2a05f4033875318261d1c2e480bf01822afc5a4835f04ca159c06e80d90b4e11e408a81a502d244cc3de8bed0ef61a0445486dc8acf1d443aa875718220bb428a817d0ea6304c3a383a10f1e1e443b98775115a204c36e83890d060ce45af8583163911762e485cd080645ec89f84670ea21d5c50587551822456c533851502fa019c3a98c130e8e2f943fc8b49014a099406e845d08ae1e4464887750886219c0d285670b651fe61d2839303820972233c7510eae282c8ad8a6702fa019c588802904de119c58b87f90ee61e3c07080d9013245ea3fcc26f00521d443aa875718220bb428a817d0e8e17342e487ab0fba22b408d84090c0207b436d81b30d5245fa233c7510eae282c588826f22b6299c014800900061d5460882ed0a2a05f4033875318261d1c2e685c90b8616ec1d3839b0726007c010805f02ea2afc23380e10f1e1dcc3d588ad023645fc08381050d522ff40c886db0db2140430086810d0610045f68b5f077a1284144808f02820562233c7510eae17342dd847308d62f92157c7510eae282c3aa8c1122b6299c176851502fa1d1c2e685c90b760abc3fc847908e611f40d28be5177a461c5888029023a309c3d7801f00421ddc2338ca31166110c8bf91850801461e2e685c90b7600fc201844308c90abe3a887550eae30448ad8a6705da14540be8747074a0e84132826f04d62d245888b1d03820abc08e87af0eee328c459823722fe08448c2c6a90c021b6a3fcc7510eae282c00187551822456c53382ed0a2a019c3a98c130b92170c1d283a12306009c0158029177a2c444e98601230e083c1578b1d01221fe433f868116a22fb23fcc7530ea21d5c6098339031a1d54608915b14ce0bb428a80670e8e1b7445587710fce0892157c02707420e943a8875700522c448c3820f031a00ac5de89d30c021d5460882ed0a2a1d4c6098747230a160c5af86830ff20aba8c3c7570ea216ec1d383930046070463d81751692028455f51858ea61d443ab8c130b860e9c1d0839b06760cd41978a9516be2e7c0ac85830256008c0e08abf18f602845a4518382fa047407087ab115e1e3a8c0c5cd0b920e941d0821308122c5a8bfc7570ea217242dd83a10726141c16b917d97fa04240c8517b8ea21d5c2e683a5074e03bc50585c90b7611cc23e847917ca2ef40d284670886100a8bcc8cb0ff545de2788bfc9aab31141f58d54a2eb115c6b04b3396662cfc1ec8b44a2e7008c007509986760542446c683111920e684c883907de3542624cd4319ce0e841c982d71b020b0c0c84bcf8eae1d445e7860318912f3e3ab8751179e2ef28b8c7570ea6179431e516d8eea1e428b5c5c90b76) (q (ReplayFast.packedGroup 6 0x1d543ab8c11074a0e4c1cd83a12222299c17685150b9a0e9c05880f114161d4c609833b0ad605ec3a385c90d0203ec239814d0ee21edc3d488ab0ee6047436e8857005618042658bbd0762102a05ac7510eae0e941c9839b074202cc8888a670b9a0e9c05880f1141611740a18c090a96264c2e485bb016a003c2b3862300522c444e986150a02157c5fe8107157d188e3a887570b9a0e941d380b101e2282c2e48c1f00ea44cc0d245678ea21d5c1d2839307360e848888a670b9a0e9c05880f1141617242dd8bbd005630f42809176816b12cc3a88757074a0e4c1cd83a12222299c2e683a7016203c4505845d028630242a58567177a00ac60f8c3d00ea12740d2884b016a1d6c61b881b0775159e2e485c3078a136a0a1c52d08ba050c2b380f3027d159e18f845c8abf16ec1c983a702ea1d5c3aa87510b9245ac0118a670a021b1c8bf445d816602c43ab87530ea216ec1d3839302e22afc22e8c090b0e316c8ad8a67020a06442af80f916be159c68b82890e35159e3a987510eae304c37d8289173d157e3a887550eae304417685150ea6304c19d856b02f602c43a385cd074e0e940a687b50ee21ea4431811d0b66009c06b8d0a88bb1d443ab85c9074e0e8423387510eae0e4c2dd80b3074e05c455f87530b92170c083810517fa064422e855f17da12842aa85030d7a1c6222ec7510eae11745f6855f81f6329a233c12314cd11763a88757072616ec05983a702e22afc3a98c130eaa30443a385c90b8614541768107020a2ff40c884a10a06155435486ef08ba1a0c233445d867615ac394894d0db108b625084da816b1d5c3a8801507820f2c5de8bed045a157a059c7530ea21d5c609833b0ad61d54608874707420e6c0598771118202d4446872d0c462d7a05ac7530eae17c431d87570ea21d4c609875518220cec0598771118215ac3a3872d0d022fb433f80b50b92170c5a844398eae1d444c9807514160abe01c800e816b02cc3b888c10ea61d443ab8c13067615ac3aa8c110e8e02d422e8bec823317dc1ea40b58ea21d5c65182af02322d7c07c80b4855f1d5c3a8875518222f3c2998ce4823304640c680b30ee223043f387530ea21d5c609833b0ad61d1c0cc81f504122c7415784390cfe1cb221cc7570ea2264c2e485c309ba03dc6b842af8ea61d443ab8c13067602c42e683a7074a03b4505807304d60892067c7570ea2033c0398b1d002606648ad805e823302cc3b887510eae200c33f82af0ace1d443ab80b30ee211cc08c8bec855f1d5c3a8847317da17341d283a7016203c450588450ea6304c2b585c90b860abc27183b1077a069403a84790871200e3ab875101661dc4460877b8ea6304c19d856b0e8e1cb2157c7510eae0e9c1d085c9024e299c07c8b5f0b9a0e9405880f114162ef458b82af033201cc58e4567977a157e3a887570b9a0e941d380b101e2282c2e483a1024e309c0158a6688e71d443ab88c10ea6304c19d856b0eaa30443a3845d8d021cb2116c7570ea217241d383a101f608b2157c7510eae17341d283a7016203c450585c90742307c015822d824e299a08cc7510eae17341d283a7016203c450580b30ee21ed43a98c13067615ac0bd8119077a069403a814e823317242e1908b09c502ce3a987510eae304c19d817b01621d5460887470b9a17242e183a7074a1ea445580b316be456c533851505da046c08c802701f603c45f68a0b005200ac5888bbd08ba06340cc8b1d00e608b420582af09c508b613583b1077a069423c822c88bb1d1c1d283a107360afc10a82af8cfe180436e40b38ea21d543ab8c110f5202cc05ad15b14cd02ce173817b0a2a03e408c40b18ea61d443ab8c130eaa3044033915b14ce05f428a82ed055e2d7c059845d016602d43a887570ace2afc058915b14ce05f44c985c3074e0e6c0ac913b08e6003c5cf88bf02620d543bd8c090f7a161c0b244738ea61d443ab8c130eaa30441578b5f0d060cd405a80b113261d1c89d800f173e04c4604855f0df61ca2059c7570ea2456c5338567157e041c5fe80b5016602c44c985c90b761e3454f8502855f1d443ab80b50162264c8ad8a6701661e3400780f705160abc23981908ff72a7c26e47dfa2ce331a3c6c7550ea217f416986770d911dd644987de8ed705f48ac44738ea21d543ab8c110b9216ec67585031745036e3aa875309a619bc34e40b58ea21d543ab8c1122b6299c00b8019016a19fc17685150e8e0e9400883a101b6085430086dd115a1dcc40888a90ef61fec2f389dd0ace2afc05981b308e60644082835b058902d63a987510eae304c3aa8c110b92170c1d0839b0169159e05887510eae264c2c6800f0032005c8ad8a670ea6304c3aa8c110b92170c1d0839b0ace02d22c6c5bb074e0e4c07981708acf422c1d283a10022006406d82150bce2b02239c0b30ea21d543ab8c1122b6299c176817d0ea6304c3a38289037e2e7c5a4832f06a60e241328261141601f458e40db803200448ad85cd0b92036a22eca950ad603e484c8693023108ae6228115198d04a62e183a7073604a40ac40b38ea21d5c8ad8a67016602c44c9822b001e1d4c60987551822170c1d3839b055e2d7c341845d198e03e40798159152911768ad80b30ea21d5c53380b1132608ac00782af0eaa1d4c2e485c30d42117434f85f301ee) (ReplayFast.packedGroup 6 0x1d5460a80b10e8e16ec1c9800922b629ac0be82ed0c2a009c00f8175158611745e0847b0c06157c6618ce50762041c08289dd16a611cc6018b7f098a2fc41448a7288bb18543a987510eaa305405885cd0b9216ec200803f01b62c54280860508b913d667284f11ad913a630a87530ea21d5460a84f522b629ac1768009152e19fc0588747074e16ec1c98027003e05d456184e91782180c2af8cc319ca0ec407d810708e62fc46018d07094204ea274c5cd0b9213a420046158ea21d4c2e685c90c2a10245e046158ea21d4c8ad8a6b0ace0ec43aa8c1505da19fc05887470c06157c30a8cc28acf1d4c3a885cd0b92102c41c8bc089eb1d443a98755182a02c41d385cd0b920e842b384f5024e102c53586939782180c6618615188113d62b387510ea61d5460a80b10b9a172427a860308022f0227ac7530ea2159c4cd847309ea004400780f51a0d13d636d87530ea21d5460a86930a2a0bb40138a9702f619fc3a386dd116621ac3d7811b115a22bc432856708e619bc6a88cc3133617342e485bb1a0e31c420080f5028a2f041f285b316a613d46b88c0320c2141a36dc7530ea21d5460a867f0d260bb428a87470dba22b4457888f0ace354405885cd0b922c54138840117820f9433146d78022003a349c3a7074217243a887530d7911ce3a987510b92170c26d847317e1159e3a887530cfe1d5460a80b10e8e0e9c2e483a10762159c5e08693004e157c17686bd824629aa349c0b10ea61d443aa8c150c06330c311c3a70b920e840938c4114d6185608a8ce48acf1d443a98a970b9a172420484e98ea61d443aa8c1509d213de17582ed162a014c53544e9804e036c33f87530ea21d5460a80b10e8e17242dd861514d614542748605162a0144507827308fe188c36c86a909fe300c27b8bd1077a2fc407d8567197913de0bd856900ea03843ca87911032224c43687ad0b6613dc08d4623816211fc13987530ea21d5460a851502f622b445988af10d61e3c3d780e1023a01d407d8bd1077a2fc2274c7530ea21d5460a861514d6145401380db02f619fc05887470b9216ec6618d6d0dba03ec45688b317e222bc43583bd10ca1ebc5e8811b08ee15a427485011805185601380db02f617b433f87530ea21d5460a80b10e8e013c0298a0f162a09cc23f86051ada159c6be86d70cd622b434e88af077a1e3c5e8807501c1159e3a987510b9216ec35484ef09fe300a2afc47b0c06144441b44cb81e6003a239ccc31aa212fc6b6445d9ada33942788c0288731b2c067422b819e2dfa0d2c66b0bce068e2fc85e281b717cc06d40cf8ea61d445b080cf18050536464814390d61eea06bc7550ea229a2067c10919d502d62f685e281671de43e040b18eae1d442e183a7073602c4059815d152902ce05887510eae17341d383a507420e6c1c980b3019e03c48888a0b14ce02d40d28075183e045462940b58ea21d543ab8c11074a0e4c1cd83a1019e444453385cd074e02c40788a0b016a1d4c60980d702861a043418bed16be44bc5de8b170056307c039916f1639050e06b87510eae0e941c9839b074202cc06791110456299a06bc5cd016202d42e184530bde1d443aa875718220e941c9839b074202cc067911114ce0bb428a83a701e2282c3a98c13067615ac0bd87470b9216ec33f80db0e5a23043b8886311561b64354850317fa13cc27b8c6d187a035c2d940cf816a02cc3a987510eae304c19d856b01621d5460887470b9a17242e185bb004e050c5f6915b14ce145417680cf0cfe05340d2845309a61cb4460877111561b64354850309f22ff20a6c4330e4e033e0bd87530ea21d5c609856b0676009c0a18bed0346053c8ad8a670eaa304428a82ed029a03e45af89930b92170c1d0839b09ba138c15f80150bee03dc06781a508720f4a067c7530ea21d5c609856b0676009c0a18bed22b6299c3aa8c110a2a0bb40a685c90b86137407c8b5f07420e6c07b84e3002a0afc0bd81a3029e02c44c985cd074e0e941de80cf141641ec07641a38ea21d5c013814317da456c5338753182615ac19d875518221454176814d01f22d7c05987470b92170c2dd83a707261ed43dd87710eee20d4464845d0cfe137427183b101ee11cc0d283bd177a068c3958289173e1bec60484a117fa041c55f883302ea425c1f944738ea61d443ab8c130ad60cec013814317da456c533875518221454176814d0b92170c22e867f01f22d7c1d0839b057e138c2fb84678866450222ec7bb0eee23243a887570ef505360bd814c82871d443aa875718221d4c609833b0ad617241d383a108b902d63a987510eae304c19d856b0eaa30442e483a7074202d4013814317da1176233850f02f60bb407d814d823a1a4c0a64143816a11743ab8751028630242a580b30b92170c23984db0eae1d444c985c90b760e9c1d08393002a003c00f81750a022afc5fe810708cd11ce2a786fc816b11743ab8751028630242a786fd0eae1d4422e80b3028630242a585670eae1d442398bed0c461d5c3a8845d08e62fb405a875518220e941c9839b074202cc8888a6705da14542e683a7016203c450581431812152c3a98c13067615ac0bd89930e8e17242dd81150052053458887b50ee222ac26586010dba1b6c34186a916be140c146917c899717342e4840b13a60f1400744738ea2)))) (q (q (ReplayFast.packedGroup 6 0x51c0778a0f012e11cc093815d14d62a5c22e80fb0ff62fc2239c0970ea21d4c2e683a5074e051c0778a0f0b92170c1d0839b024e05745358a970c2a006c239845d98a6309c0688c7a83db110c04740978ea61d4422e8a9700ce17341d283a7028e03bc5078755182a02c42e483a1024e29ac27b861507620fcc5e0851100522c5404b81ec8a23051c2888c2287e7145423f827302fe180c01580e107e61e5440c883a8c2b1d443a983a7074217240938a6b008e17342e1840309c62f045f8802b01f6309a27bc0470ea61d442e685c90032005c201855f1aaa2f0222ec1450ea61d444cd845d001e021c042875b163d11763a9875108ba2f042e683a5074e051c0778a0f008e1d4c3a883a70b92170c2dd83a10736049c0ac8a6b01ea04c401584dd0a02303461e8bf1092e300a22ec145028e17242e684030032058a0f6c51118f5058e3a9875113360e9c2e1839b099605620a3c1450ea61d443aa8c15133602c41d385cd0b92170c2dd839b0726009c0f686010c0618145e08b150d9e10040298051009629ac507817d05da145423f845d01c2460c3c987950f2221ac40c8893102a21b43d6811b02ea2b0c0838c030a02051c04b914502b1025e02387530ea20e841cd8a9701f603e45f88b63077a0afc0cc8096828f1d4c3a885bb07260e9c0ba8ac30e8e170c1cd8c4f02ba05840b18a970712051c2d9445d8ea21d4c0588755182a07b43028b1509ee07d422e44f780ce02c43a887530eaa30540f686031782181458a805314d618041d283a1042211cc02387530ea21d5460a878d0fbd11ce02387530ea20e9c2e183a10736057415f8a9701f22d8a0f6c7530ea21d5460a861509ee185436786bd07fa11cc3a88753004e1dac44a88190fc6224444988b10eaa30543a381ed162a014c1048a6b0a2a157c36e476b81621d1c33141ed83da06cc22e475b8ea61d5c396c2230c8111ce01380470ea61d443aa8c1501620e9c2e685c90b860e942d685a908fe11dc5078bd101da014402780830102019c58a8a6b163e2a5c17583370ed603ec23946db99860afc1548b628d9f02c43a9875104e209cc58a8051141d185630a86bd993214463a987510b9a16ec22f85108d27011c3a987510b92170c1d884c708e518563aa87570a6607fc22ec5cd0b760e941c9845c8abf011c3a987510eaa30542e485c307420e6c15f84e316c61a145f8451188d62fa2239c4e317e11176235825d0ea61d445f485110161051630a87510ea605145f4438390d61e4a0a2c00900061d4c3a880b10eaa17242dd83a5072619345a6825d1646071c0108a6b16fe1b3c23940478ea61d443aa8c1501621d1c33f845d0c02011c8ad8a6b02fa0bb428a86dd115a22bc3c7814500ce0e0c2af8a0f04e611fc0708029162a18545f487f90a2118562e6913e8abf1d5c3aa83a70b9a0e940778039006e14ca1c1c14500ce1d4c3a88755182a19fc023915b14d60bb422e86010e8e145436e88ad115e1e3c0be80b1013208ac5a58a0e845709cc23f80dc828b1d4c3a88755182a19fc023915b14d60bb422e86010e8e145436e88ad115e1e3c0be80b1074e17242e183a10736057454b80cf141e09cc23f822b028a026401180dd01be01cc03a802b00522c7c5e88bc1162a160c89986a0828b1d443a98047019e283c8ad8a6b07060512288c64d16990e0e1c180d118f6045463f438398a6045462b41458ea21d4c02380cf141e08ac058847f0736170c1d3815d152e1d5460a867f22b629ac176845d0c021d1c28a86dd116621ac3d788ad115e21940be85bb0726308c60f8c27023605142d9817502c62b0a115c0b104e61d1c3a987510eaa305433f804722b629ac176845d0c02145436e88ad115e11fc3c7817d074e17342dd83a50726009c010801f01be05d4235825d15862fa40568b4c819f0e9c2e683a501e2007c076404788ba18042f6867f0ea61d443aa8c150eae1d1c2e485bb07420e4c0678a9d008e0e0c8ad8a6b05da145436e88ad115e223c28889610c3a17e428382d70455144630080b10ea61d443a38a4f141d0e0e3a98751074e17241d086bd00ce033c013845d0c0219fc3a987510eaa3054058874702fa0bb428a86dd115a22bc3c785110706283a288c7530ea21d5460a851505da033c013817d0cfe117430087470dba22cc43587af0236011c2f68757074e17242dd839301c601440ba861d158617e408385071805011e3a98751008e13a68ad8a6a808f117406787550ea62dc43a88bc1008e009c33f8c15133602c43a385c90b860bb42af83b11545011e067845d0c0219fc3a987510eaa305405887570e8e18545e085330a22011c0218a6b141e0bb427446158ea61d4422e86010cfe1d5460a80b10e8e01240228a6b141e0bb428a84e98dba22b4457847b911e293a067c47b0b9a17240678403078a2da2067c47b0ea61d443aa83a7074217240938a6b08ba17b44cd85cd0b76100c06d85010ce21a7c26280cf16fe0a2c00744c58eaa1d442fc86c688f71d4c3aa83a108ba17b43ab85330c3617742fd869f0b0645c2239c507019d11763a987510eaa305405883a70b920e84239812714d61a4c3a98751074e11741cd85c309d205740ac899b2296132a239c45d0736170c1d384e902ba05643a9875113360044265445d8736170c1d384e902b217b433f87530ea2) (ReplayFast.packedGroup 6 0x1d543b586f50dee2e743048b808ed71d5c3aa87530ed522a640d88330cb522563ab8753036a192c58786f3161121b643687af0de61cdc43a8794912316ec2e485070ea235f4672873709f202c45a286b90c9a229c87b83e08ff316ec2e485070eae35fc6c38ced0f5e13e43fc8883960243845d748798b7617242838c9f1932327463f873709f21fea436c86d0f5e1cdc43acd7509e233aa3d7c7550ea202c45e787af0c0e2efa436c7570ff61cdc6ba849f109a22e441483e107be19248708b00909f1c2c427849e90cb449400a84db0d3a0afa41dc7e70eae1d4441b883508aa0f645998649165d20de66c84f11a7920d60de87d70fb2217c405882f11160f7432d86030c0e2c323f3c7570eaa1f9a419c6050c0e2cc240dc7530ea22b5456986f3159920665a38acf0c122cba401c5df0bba152c25847fb8eaa1d440588c010c0a2c1a3fcc5d70eae1d4c32483e1104e18ec22088b50866356c40d86148fcf2d0c565860516811f8e2ee87550ea217242dd86cb054a03dc28047df90ea127a3e0c7570eaa1f045bc8b650c0a2d9a3e0c7570eaa2b7c570860315b51ef685381ba8f772dcc56e860516e91ed657c8afb0c062baa3d7c7550ea22f3c58947ad8e6e197223dc7550ea211ea3d5c7570eaa2cec59c860316591e563a98b0521c22eca3c9c5bb0b92141c3ab87511b0e115c67684f90f232f6c3258bd488f711ec3c886ad0d562c9a3c8c7510eaa11ec0c886af16891e3e45c88828f17180c581477b97ee1bd45fc47798bba1dde1d083930d791dce43c85d48ee335842ef8d2303c234bc61c476b981e2c3c3048bba8eb7177c2e685c90802102437dc01f21c51b6e38086fb008d1b3e07986bd85ae0a92349c6f517bd188e3a9875117122e343798b8a8c2b0fa41db45678caa1934058455f83162b9a287c5d520e20f7202fcb2d1756192c5d2405d80be000c02e450d805609ac039918289ef0d2c0ae44e984fe03b2262c6290cb6108c8438888891316543a2447b965242445a1440789260a1c0774405880a171c2034477890244b21bfc1670f7a232c3c587b301ba0dfc0a74473891215bc2e8445d892203b221cc6990aee1cca0aec18302b909ce33b816381ee12c20acc33b0e55051633981a2825300542f48aa8812f0bcc04b41278bde0f4a092c5ef07ad036628c85990906174204bc51d0245012e00f80e504020162023c7510ea613a40938097024a007c02580470ea61d444cd80d9198e003c009855e824f012c02387530ea20e9c2e485c30736138c093815d09ed04963a887530b9a0e941d3812701e2283c0bf804b0eaa30543a385c90742049453582ed0a2a2f343008129115e22b43d586dd028a2f040158c370d2604720a2c5c90b9a012c20141298ea21d4c2e683a5074e049c0788a0f00962f3430080b10e8e11ea093c439012e02643a98751133602c41d385c30736049c013801f01c6003c507816302fe09cc23f80df152e1e2c0ac913b025204c44658ba1158630343de83550b0e059a093c7530ea2011c2e4804b0b86138c5f883a70b9a0e840938a6b028a2a5c07d8cb5184e100c1f58bc0828b011c3a887530b92012c2e184e317e21d5460a845d0d0a2d8c23980670b9a159c2018bc116fa051458f8a0f01021d6a22ec7510ea60e9c1d085c9024e29ac0238c45198e045467344398096004400b8472878b19cc38c41638096011c3a987510b92170c2718bf101b203ec27440d98ea61d4402385c90096170c2718bf1198e32d425e80f71979012e02580470ea61d443aa8c15074e17342e485c3074a0e841cd80150032006c0ae80f1057e049c54b8a0f16c629ac07c8cc7184e1a140158bf1078a2f02025c7530ea2266c06c800f0ea21d4c1d383a1012e172400f812514d6008c02585e913321d5c3aa839302c60b0416b85f90cee187430d84c503ae0f8c2728439077a336408a8c32887332bc1ded0eb0375058e3a88753074e0e8404b85c9003e0494535804b0eaa2dfc21c87550ea217242dd85010a0e19f42fc86c881b3058c02580470ea61d443aa8c15074e17241d080d9198e0ff40938a6b08ee2fc43428b63051616345bf8ca3020a2b0a0b1c00900961d4c3a883a70b920e8406c83fd024e29ac23b8bf101f6058c54b40d9809617a402387530ea2266c2e485c301b20f52025c09701321d4c3a88755182a266c05883a70b9a17242e1839b077a2fc4287845d0c0618145e08b15081200fc028804b00a6009c367800f141e29ac0bf847f01be0bb43c888930f5a047407d8a9701e6056222eccc30ea21d4c1de8bf1008e35ec04b899b0b9a1724260845d1ada006c08c80f7001e007c20443bd812e1d4c3a8899b077a11dc22e8cc30036003c00f862288ef011c2e485c301b10ef604b8099008e1d4c3a88755182a266c05885cd0b92170c301860517822c5420483bd078a00fc02880270d9e2f440078a0f08ee05fc06f8795103221b426e84a3094a300c606855d0a19144612c822089ef2fc407d8a9688e7011c3a98751074e17242e183a107360afc093855f09c62d8c5358cc701fa2fc222ec0471af634a43a9875107420e6c36d43f39936326436a8c9c828f17c485841458ea21d4c1d383a10b92049c53580470eaa3054058802b07e631143498c26812f051402387530ea2266c1d385cd0b92170c1d283a10736)) (q (ReplayFast.packedGroup 6 0x11ec023864b1182266a023c7510e8e011c058819101ae099c1ac817d05be09443fa8893102620041c482c5066a04245ac424d8e6e06443d78d4105863392067cd030a6233fa02fc5dd0ea61d4484f8a950eee033c18f87e30d8a0b04110824b0bf203cc3ad85df1ae2175c02f8d491afe33b40c581bd0f2a1f5c278885f1aee210440182731ace14b422b86290499017e54a8777019e0c7c3f186c50582088412585f901e6017c6a0818b037a1f5c3ec885f10162104429888b07aa200c6b684f50ef6119e296849e87ab189c110824b0bae17342dd846522ea3584311852d049b119c210405f863e1f8c36285f901e61d6c2ef8d7104421d4c2e685bb0f5e1bdc45686f50c92093423280c300be0502126cafd0c0e2ea2067cd17152a0f543bb83a70b8616ec1c986930aae093436287e302e2033a3afc01b0359033e2eb87570ea618ec31e823f0852085c067424d81ee17e42ef85dd074e16ec1c984ad096605c402f8d4103161d7c3b8821f223e0a9c2eb87570ea618ec219824c8ebf175c3ab8753043a18ec11f8429019f033406780ca80bf17e43ad85df1ae21ebc3af805f0ee222b4324876a8ee3175c3ab875321651dae3ad85df1ae21ebc2eb87570ea61bdc37a863b218210a469b83e91751017e2fc875b0bbe35c43d785d70eae1d4c02f88190c9242b43d5405f8eb6017a3afc5f90eb6177c6b887510eaa1b2c16086270316283c0c587af0ea21d5436582c10c4e17e402f88190c9220d202fc5670ed610a43af805e8ed7175c8a046938eee17e41ea80f70eb6177c6b885d70eae1d4c13984e50d8a1f8c34990b309da11542fc87550c4e2ae46a083e11056228c44288a90f5e192c3b58a6a849b088c2eb814721820932349c3d50eee177c13986c50fc6175c3ab8753216617343bb85bb08ca0e4c1d383d50bbe05c407b85f90eb635c43af805f1596115c40d87711a710f562dd85c30aaa1ddc1ea86931a2d1e563d787550ea21b2c44182c10c96192441d46938b9216ec28086928db71ebc3e0889519e91a4e2fc875b0bbe35c43aa87510d960b0434984ed08aa1e54110877b049620dc27a8ac30dee22b436d860314191e563a887550d960b042fc85dd0512418c3ca88370316189c27a8a0f0c4e062c41a87550ea22b34569864b008e1ebc6058acf16b92b4e3ab87550ea6301c5358b5b180a2b3e3418d7a959b2b343b5c64b0de61dac6834acb8eae1d445658bb70c962ee2565cacb159b1ebc6834acb8eae1d4c32586f317751e562fc85d70eae1d4c8598794907743b483247958fce341a349c3930b760e9c0b885cd08ca1e5441b818b0c4e20ec125869320ca1f64405888b0c4e1d545618d070cb6180c3038afa907717342dd84650ebe017c8ba85671075017e3ab875100bd1e562e685bb08ca1bc441c91750f2a1ebc87086f315fd20e63a9875117b22f6c3798bd28ebf177c2eb821d019a032c001801f0ebe0f4c41c46f18ea61d445da8bad0de62eca1eac5bb0b8615543bb85f90bba175c3aa87530ea20e9c2e483a1000a002409185010d960b0414a828b04421a7c12584dd0de213b422a80bb07aa2b0c6a488370ef52b0e873906487ab177c2eb83e307aa015c41c477b8ea61d443bd86db172e1bcc5ca46f18b9216ec28085c30aaa173423286f11a9235dc6768d6709e2115c3148a728de32b0c41b90650fb2202c44586230d27115c6af84f119b9188e37887530cba188c36d869295871d5c3a8877b0db62e5c5c88649170d299e53383e08ef3228c44247778ef203cc68987790b761ddc43a80f31a2e1bf42e484ff0ea22b0c3bd86db0e6e2e5a561c7770ef203cc14785c90b8617743a985d70eaa1a7c26e85bb09fe1d4468b88750e6e011c6248beb0d0e2d623bccac30bae1d5c3a990b30ef12b0e3bb8221063e16ec2e185551a2e2b0c6898cf50b76170c2aa84ed08aa062c3138d0309de41ca561c5c90b7613fc2e683a10726119454b82d710ea11ec2b38790952f1d5c3a88d651aea115c2988a969583077c5774a0d8c0e2c2a3bbc5d70eae1d4c50690b30bba03dc3bb4abba0ce2072506c5df0bba03dc55d84b10bfe088418f8ac10bbe175c0078a0d22812b062ef85dd01ee2aec25885c30b76088418f8557060608742ff852d095a1d5c3aa85c907420e4c00f82d70542160c29983e3226610b422a83dd105222e445b8d170c4e344c55fc7370e152aee2dd85c90a0d2ae6276845507c22aa641488b910e22a8e3139078941b170c2dd8557085208742ef87570eaa10b40648a0d0ebd2a5e5ee8b368ef71d4c3a8877b171d2a561d2839304ba088418f8c8291771c2c83688ba94e7062c8394a6b8eae1d545db8c050c122c2240cc7570eaa2062534c18b228d1bde2ef87551ae21d6c37b88ad0c0e18145c14a679056189c39b88a3110a197243ac8c110e9298e2ef852d0a6210c46484a4f8c962f8a3c8c7570ea21e4459a4a0f8496451a505c7550ea202c46008603176927765b589d38d5a2f5a4cdc7570eaa2fec3568b72932717242e184dd074e0e8409185bb09fe35d46658ceb1b0213042788ab916de0414531496190ca070c46087e78f5e1f9c3258882918313bc27c8ce091071d5c44148658bbe003c2ee85d70eaa1d4c2e485c3074a0e841cd82a1039a067c43248b380460e9c2dd839302e20332456c7af0eae) (q (ReplayFast.packedGroup 6 0xfc2f18297053606cc2e682170f1622e4414847b0862115489f83dd07c235c41f187c30dee1b6c3bb478b8b76170c27a85550b9213fc0d985cd10e211ec218913f1ae22a8c6bf86f70f161f9a23dc5bb0b8615542e484ff0b9a119468b8a9708f6159c3ec47bb87420e6c2ec85eb0bce0afc151478b8b9a172486084008ed741d41ee475b807e1d543a886c90d8e0b04272883a81af062406b472789f20f820d0c3a50742068410846f98b9a17241e184008a1f19dc83544f58ea61d4486243bf8ed620ea0e2cd871afe1a4c3dd40478b9a17241df8400807f17741d0839b0a1e177c27a80f7007e071400781c30542067c1d285fb042a0afc0088015054a16ec2e68047013211ac2fe83a70b92170c18f8727227a114c283878b08be20cc689403f808e117c37c804701320e4c1d2825d043a16ec2e6846b0a1e075c3ab8751167e2ce4494875b007e17e46a3864515cd00fe023809907260e9412e84f501ee143c2ef85d70742084410988510332066c590800f1af600fc3d5475b8df2011c04c8393074a09743e046f98ace0e9c023809907260e9412e8221063e44f410e85bb0b9a11ac27a80f70a1e177c3ab875507421be441a85f90422084c11b819b01da003c3ad803f106e093c6a04837906e02844f88603140520de55a8603155920d61278d468df30e4c1d086a905ae1be23adcab70142281237cc04701320e4c1d2825d043a177c2dd85cd08d6430c2e18221063e1aa441a8557085a1be41d3913d0b92141c41987550ea21d6c4e98bda906b13d407b85df0bba17242dd83d490671d543a88833211a0642419c6ab0d622db23e0c5bb0b9a011c04c846b07420e4c35482d71069143e28785bb0b9a011c04c846b0bfa17ec27a80f710661f0441b8d7c8f83430c28785bb0b9a011c04c846b0bf6210422f8d7f0c4e1cdc429824b039219740c8888921ee1f02429c5fb04420c7c68348418a1e13d407b8833008e02642dd85cd08d620de22f8606906717ec2ef85cd0b92100420487e38042438a287c04701320e941c9825d0a1d1f063aa8751211e0f823dac6d50d6d181e3ab87b50c0e18243028ba48c0f1d5c3aa8be30c0e2e9a3cac7af0b9216ec1d083930a0e0b5c3e0858c8a1f1e5402380990b9a16ec419850f1a8e17e4235845f0fc63502287c4f52142011c0c588330f2a08843ab8755063e20dc2fc85331b0e0f8c22f86270a1d20de2dd85cd008e026423588370fc6341a41bc45f008d1e56419804701321d442e685bb0f2a11ac22f8b3f0e6e430c6a4482b8a9610c23cac4f52142011c0c58833044202642ef85dd0bae1d5c3aa87530b9a170c2dd831f01ee20ac299846b07c620dc1608289037a1a7c3eb879510be155c417842d108213941ef484189ea177c2ee85c90b862d4425648378b761734023809908d6117c41acb250eaa1d4459f86ad167520ce110831f19ea093c023482b8d5217fa40dc3e10d6e20b440cc8871149065e0c481969027221c45e47c18d621f023f1c7570eaa2b2459d860516711e2e2ef85bb0b9a011c04c846b085a175c3ab87532166011c04c821d0f161be43f18ab3014227fa401c7570eaa1d4c3a88b8717aa2f6c5eb8bd915ee181437a8d7e8ff327745ed43c18b9a17241e084008fc7029405689cc89eb17242dd84f50bfa13fc2e68047013211ac2ee90c30fc608840e482a501e6117c43a87711a2d1f8e86185bb09ea17f42e68047013211ac2eb87570ea6170c18f855509da117c3ec90b30b9216ec27f87530ea21e4459f8b3d166e1bcc37b47d98b76170c2aa85c909fe1d5c3a8824b0f221bdc0678bdc8eef1d543bb47b58eae1d543da47bb8eae1d543dd46f78dee361a311c6231a8d1f0e6be84ef1ad91e562dd85cd008e026423587530ea2117c59f8b3d166e2c843798d848f171d5c3a88b35168219245a244f58b761724280804709ea16ec2e6809908d6170c8618393074a0974110831f0aaa13b422f85dd0eaa1d4436590630f160a243ca8b371642033c6c24795849e20da3c5c5bb0b9a0264235845f0f211dde40c883315a2180c56344f589ea011c04c85cd0b8616ec1d283932186361c235825d04420c7c2aa84ed152d1dc63a987510b8616ec5ed8bd910721bd42aa831f170d188e2778d3c8b1b1d54311858c8ed70b0c668475b93d2028455544f5808e02641d2839304ba13d23a3c00f010a057237bc4ef1aed1a4e6a482c319d913d61d0839305ae13d2311c755110643843c544f58b76088418f85c909fe011c23d824f19e9011e2ee87530ea2427c023405f917220a41ee404780be17f42fd85dd0bae1d5c3aa8753008e03dc27a8c9f193a189c39b863d028e088c644818901ae175415388710d3e0a8445c83f30582228435a44f580be175c2e685bb04b2088418f88b308ca42bc27a458d91062ec43028aec89eb017c2dd85df008e03dc2fe85dd0b920f5628384b081af065c2ea91610f85011e02f85dd0b8616ec02386fd0aaa0c7c11081c90549011e02f85fd0b9216ec27f87510b9a011c64f846b193a3254531873709de2fe2023c05f0bfa17242dd84ff0bf6173412c802304420c7c4598465008e21943ad81c30ff2035c139c86d1af9035e43282c10bfa17242dd84ff0bf6258444840478442017c2fe85c90b7613fc0d985dd0bae1d543a98295051e163434f915b1326) (ReplayFast.packedGroup 6 0x259c3a3821e82c70c7c0b8404789ea011a0a3c25900460332023c1c5008e058c1d283930f1a03dc6a48147078a097467a83c7863e08821e2c1c5008e1d543a8803f0cea1b1c0b186271a820ebc2f184e51ae20f141e385d510e222e441483e107be11541f783e9085a30cc69b801f079a003a0a3c189028e347a1e3c5cd0b76119469c84570c0d0f162e685c9080210241e3907a838b036c023419d8a62437206dc03f0eaa1d442e485bb0a1d02c622f90de808f0f141d680db02c600fc2e685c90b7613d46c38d7f1a92071433e80f70bc606742358c9f085a117c0238507016107160b180db09ea35241e285cd0b7607142358c9f08be0f220e2c4f5075a00fc12c856704420a54311819d0bc502c60e287570eaa181c05881bf0f221eac3558a4e87ab005420443c98b9216ec27f87570eaa361c6bf86f7038a2f5c3c88bd50c0a06fc57b43c582c6036c1e285cd0b7611942e484f51b0e359c1e484570cfa03dc1ea82a50a0e33b43c984f9166a06fc40143c981b613d46c38163078a17342dd84650b9213fc1e486f30dee1e4468b81c5037e0c7c40143c98b9216ec27f85cd08ca096487d8d670dee115c3c843c589ea35220e2c8330eaa1d443fc40db81b60fcc0e283af007e17342e485bb0cfa03dc2f1819d08d610b44158507008e03dc33e83af095a0f243a883c50c06117c64e8c8f0df21cdc1f48bb4878b35f4672873709f20f12301c0b10e6e344a058c7550ea202c45f386031755067601f8259004608840e8831f03390fce0b185cd0b920e941d08d411a8e1cdc0a382110f5e431c20040db82c607142e685bb08ca036c1d786ef074e17242e1839b072619f407b83d50a0e12c42ab83f302ea04e43b8c15d0eb708fc10f46f9993a13e463f46f388be115c64840db8eaa1d442e685c91a82351c69c873708ae02c45f386d50c06350c5d580db080106761d385bb074a0e841c9825900460874007819d02e2085402180c487e700fc1d385cd074a096401180c904320744007807d008603c21eac0f70cfa0ebc2e485c30b760c7c2ab83d4878b1d442e685c917b6117c64c8a0b0802011c86041c590ea00fc1e280cf075a07142f185c90b7613fc37785cd07e61dec11086fd04b20a9423581bf0ee2117c43c43f3875a1bbc2e685c30b760c7c2aa84ed085e11ac12c8637043907161e280cf0b9216ec27f86ef0b9a19c4311822104b211ac43a86ef038a0fcc22f87708c4700fc2e685c30b760c7c14b855509da11ac2b3c25900460752067c5c90b7613fc2e6846510ea170c2dd86ef0aa21d4441c877b08ae0c7c6b280cf0e6e2fe21e2c5c90b7613fc0b183a5074235046a386230e6e07143fd86d50422422c6a143c1875a178a0e2c6ef0eaa1d4c3a885c30b762ffc60086f50de62e4c5fa81bd863e15520d3c2590046178c14b81d482c71ddc0b181c507820f142ec87550ea200fc363818b0d920b0427281bd117221c437c81b301ee35fc2ed81a70eb6115422f842d193e011c6b887af0c9e17520d3c163038a0f041e285d90eaa1d4401f86c703161b2416084e50df233b40d980f71afe176c2e685c9074a0e841cd83930496159c127821d07c2327c416882f1ae2221c42f87a30fae043c0dd811303be07846988c4b0bee069c00f840100b51dde1e081b3038a058c1e285d90df203dc6bf85db0b9a17242e185bb08ca359c22b875b0496093c64f8d710442181c18f84010786155c25746f98bb21d543a8803f0d8e17242dd85008de30c9411043c182c6071427a85d903660f0468b46cf84ba08720dec18b10521f441f085670379058e3aa81c50bb200fc3a881630d921b1c27282c10316189c55486cf07c11b6e83390648b1b189c39b88ba849b0fa40d0cae307b9058e0b180f7038a176c2ec81b3031617242dd83a10726141c16b84ad054212cc37c81a10b1a09346be458d8f2a189c2ea88770bde217c6ac882304e70fa41dc4163838a17640d983a1072609cc2e485bb09fe058c37781c50bb6170c2aa84ed085e11540238d0710ea163235eca87076d16361f086f1106243bc0d9818b074a0e84870858d03720844125819d0439058e0e285d90eaa1d4401f81630d920b04313818b0d7a0c7c85446bd8b9207142ec87550ea200fc0b186c70b761b2428080f709ca0b0431385cd08ca1bbc2ed818b0b86155c25786f90d7a1b3e2b3914682c707142ec81b30782058a35ec5d90366062c1f0882f10be1f5c683860703ae06840dd82c10541058e0e285d90bb6170c37785bb0aae172428381630b76172428385c30dde155c2e684650eae1d44067887510722fe43248bf2878b433419287530ea20f120e2c1c5007e1d543a885c90b7619dc363850108f70ebc2f141c5838a0ebc01f915687830e841c98273863e1b3a0e2c1b30b9a17240e283ab080200342f083a1072613d4139831f0d7909ce2e185bb075a15442e684650b9213fc68b80cf12b625ac1ec897c838b1b6c27a847b0b9216ec27f81b3074a0e841c980f3044209746b882d710ea07142e185bb09ea06cc23d821f04420e4c1d2825d0e8e15440798d710b9213fc857842d0782093413943c18b9a172420483c120f51d1e07985c30736050409f80bd0e8d1b6e23d84f50b76170c2aa85c909fe345c43a877a832306443258b7288f71d5c3a9863d0b76170c27a831f0aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x62c439407b80c201ea3e0c0610f812ae632285d4956f064c55ac7c520ce06ea559c23f08a52aae379861080bf108c02f883c95531ddc4184aa383ea2a5a54ec44908592a5e01081d0952b0fa435ec6bd07b929ce1f4916494d70bd42874a638ada155a527c01b07a5283e1b98172941b323464785d0941719e42a680f5095d281636a860c94070f8c30f49ff819a031c13c80f093e3115c21149e589de0f824eecce519c60ea24e9c6550d71266e259852d095d264e16181ba92fb13944b5c4b30959259e2a680f5110922ce27c88b292c30d1413a83a88d171c84345495b98da31a41d448cb9a0634041d448c38daa1842460c4bd0d1d1a2e36a868a917b12f479843118cf60ad418848bb90321f52456c5fb115922e688d86dc916b0fac6e848b385861ae2457c4ef07bd22b60fb81d091570bdc10948a985720a82452c2bb17dd228e296849c90c30ff443048a18e3a1c641b8848891330bd427a489781ee0a8a44ac3b711272cac0c9479f88b21e7c1ee46898e421a22448c24b20c9221e0f081ba8a87221c25745398a72150c2e8488d80320f4a445d09310c9222626984ad110f00141eb48858cf212c2441d081076d21f686983b690f74214211487987c60f3a43bcfbd09823c320a9c13b0306054c2e8487589ea14ca438c4c1093521b6336886b8bce178a433c48708c921960ee819290c7279442f4861802a173242fc45707c1216e22b83da90b30b0c83248578f020e22429c45502be0332428d083084d211e3d388a6908b19ec41a484193ca0f7a41cc5e9003217341e985170aea174241bc51b09e920d61d585e90bc520ce1f184b3224520be1f483de90530fbc1ef4823854e205e36a868c902b1e9c2ea481187a60f5c1f184b3101b0f7c405d0d90935201608a810f0dfe4392188c3110545200e15d81f317dd1e962fb87a48fff1234077470d8e1a178a3fdc8ab0ece1ca23fcc44f07ad01ee068807a8feb116483b47ef854e1a8a3f5c3eb07bd1f9e25e84c11e391f767fa84bf1e491f660eb81928fa342ec3e547c3897e1e6a3e0c0d10ec21bdc03d47bf897a126a3ddc5f707ad1ebe2fb801b07ad1eb633d83230f5703cc15147a7a176126a3d2c01b03611e8e84184228f3f108c1f1843307a51e7683783de8f37126c85f83ba8f2b0a9c0cb479388b20f823c8c6b9093e1cd4296871e86ff05ec1bf450d88fa14323c6c2f122411e2e1d7912682b31d2c0ac47878e9a22323c1c2f722111b763a686dc829f05ec0a7414982f605220a5c17b029505460bd81508db31d3436c41938312064a0cac189032903860bf80e081bb05fc06e46638e9e198a08ec17d0239046e0be811a8e531d2c394472b8e961caa3c0c86b0f7d000640580008eff202c3d3477b90161e7a3bbc80b0f051db642f87a48eaf217c3ce475590be1e023a9c893108d1d4644987f48e8f224c3f54745915e215a3a1c8af0ffd1d06461885a8e7f230c422473d91862012399c8cb10b11bf644388988df3221c3cd46f791461e1a379c8b910f91bb645c877e8dd722d444b46e9916a21ea2eac8770ba916ce43385b28dcf218c2d946ab90c216ca1c4c815071100063b680008d270eac84d416582f205920b3c17902cd037e0bf80de8377062c0dd41b7831606da0dcc18b037105a60bc8168810b021427b44778b2611da244c751091110e63a984388cd31d5488944e9830e13a222ec18708b907b600c81ec8233006c08c41278756049a025c013009504961d58124845705fc11546238312450a303c3ab1955160e17b85828c07005c5cd45cd875634ca078c18701e103ae0c380ea81df061c07743d387560f4a076c18701d9055e0c1815682ab060c0aa415b8306056a216c3ad085905d60c0817482e306040b845c98eae19a21e8c3ab07a10f5e1d583d6895b0ebc25644ab875e12aa254c3af09510f3e1d583ce895f0ebc25744b1875e12c2091c185024510ae1d6842a885f0eb421745c38eaa1bb22ddc7510e89143e3aa86ea89eb1d54374446d8eaa1b9a0b7c18102dd05ce0c0817288d31d443a144318ea21d02203c7510e7d0fce3a8873c879b1d4c39943c9830e101a094c3ab0251025e0c28096878b0d2c88b43bf871220441dec8af0fb90e9e1c485b3223a205a1d2c80d07110e860c5909c833b13bc0ce439b8baa41a4442439388da16e423441c58cf2442a067c6270f59011e1258220807f033c1d78047007e06f633e910a8323232c3f74163a0de1f12067c4f5019d036e0c583bc819f036c02381910b7617340b1846b019e0eb4216803f0eae1d542e685c90bca110430d8a9d0805033e2dd83a70b860e4c2a880cf1a2e0c7c0798175028106460b18393074a09742dd85cd08d6170c0c883ad086206f4110419182c60e4c1d2825d0b76173423585c909fe033c37b86f30f21058e023803f074e17341d281c5075a064412c80230ace144410e81d1052a058c0ff800f018a01f40784191838a0eb42dd8047007e1d5c3aa85c307420e6c1c981910862155437e831f043e1eec16b861d0bc60a74338916e832307142e485bb09fe11541e483c50dee35246c3875707420e4c16b869303220efa1e4c3ad008e0c7c0798221043e1eec8578746878b189c43a8a7319e9058e1d385bb0726058a0e2c5c30b7615442e684650b9213fc06786f71ace345c22b831f0f22) (ReplayFast.packedGroup 6 0x6c2597c56d0b222cba67ac13919db15cc0ae4ceb939a04144d749f188be0fa41ee45098c5227c2282c5090b6e1412673c2f104ee06fc1094ce58b4605d2671c1d503a60a84152836704ee0bdc15b83a8848f176414981b0848b091c12183a88483090412283a899c3126c66ed0bf077110e61a4843899b3123c2e4849300b133562fd861e99a309d41d44ccb8bfa443a663c4f10935330e3bd8824997b12440774cb58b2611aa657c5fb03a532ae2bf9138994f07d400980210bd617ec45681af1606328e0e9836d193f0bbc01f4bff8bee06ba584c02100262c2417c82f317fe06ba64ec237043d2c2602a845d1611326e1bb85a302e524a62f881aa920b17c458546bd87d61af246bc5f11881029646b8905014a234a46bc92911ae02b446c4929814202944944c4984a6085c6244c99843e088411a822f192b095c1d44c4983ee17ac10e821f18122d4412b82ef1891322611b8c88992308e42f8863e991f19cc5664c8d98fe11a2644c21d043e2d2c61949918bf22d0a4c7c279017603b24a9c95313221bd44c74c7b897a2e3a380c6f50e02262a4b6c239043d24c663d8c89126219544b64c898c9619244944c838b2a1c542184c7f86ea0dac1104c7b92de2644326893298e325bc48880a311bd31b6292852102312e961b68ba498d3006c2fb8c3698b710b400d85f70f7610bc527851f0b2615b424185d088e716442394c5785e206aa629c435076d23fe11c85f10c85029605280a311fd313e11c821c98972d2c12e4c33802e08dc5858c11186606c2624c33d07513116298849c9883000c61bc21f043a06b40d88c1f067a30da61ec63d16f20872619c33d186530e610f821d186f0d9c619c277075130ae2be815c984f20741dc4c238af2057260fc1b105ee06b260ac89b102d304e0098205035d304611b801716160bdc0d840d181a200c2247c48f0b91303e00981f5181530362ba85d0981706b41a281ae981307dc2fd81ad0006074a603c235043d301619e821e9807089c3a3880698032c0c0fa8bff8bae074a5fdc51b0b852fe61f583b69303167c2dd4947928e2604358899697ef028446f4bf5804207ec0e64bf3822a00ca5f8c6d516ea18425f6c5930b3212c20e1c1c3043a0cfc5d3827f07510cfe110833f04392fae2cf846897d30c4c5f3c13917cb0d2c10f4be38efe043a5eec189031600a417483bf877e079a5ecc1ff152d2f5e249828717ab2b4c0764bd38d8612225e8c7370d7111ce28c8472979f116c2134bcd8e6e26325e0c23d062a087a487c90f0dea24425dfc23f0eb6024c1a0813322712ef610e836517770bc45d64baf975e08825dcc36f176f16740ba4bb584ae08825d9d11505592ebe10e8bad84fa0cfc1d44bab898e0ee25d4c5fb0c412e9e0e68ba586ca08825d1c22f04392e860118b92973f062c5cf800901e633cc6678189174233ba5cbc187030a00845cb4b9f830e060c5ce8b9f0c062e8c667818b19e62e860c181870c0606145ca8ba1172f004c5cb4ba3831633cc0118021199e2e860c38185194a30b46408c59022a03444674b9f973a06246774b9d8302060c5cdc31f02712e5e0fa8054972b061c0c08b92971f2e3c1dd4b9384b203125c8c43307752e3e85f849c971b0f8c02e4b8b89e243725c3c0050271222e0ee81b911161f3a5c1c181030a41bc83383e1037604240858a24970319f42564b7f8c7a18fc1a48b7d8af60f325bcc48504f617225bad0f710fd2dce2eb864316e318f4245c48b0b912dbe08883e10eff1dfc4184b6d8a2e2dae2cc85d096d319ec151413786d2165c09b817096cf419c83783df0d5e06ea5b2c34b22712d8e0788b6184f208725afc51b0a1d2d7628b84a10a051b661a882db101d0b9e17386830db12d6e2cd83710d8610c25acc44108592d4e14380f091030784308888103752b6629481228f0300440ae40d58f0221a406a8166947728ec56c80fb14e92d462f581aa969b1524217488d88a222325a5c21d06ce087a5a4c56f0aea12ba4b0c1fd059a074a01fc03f12c120e601f883882a700fc0a94539807e14e2239c03f08e5036601f80d8968f00fc8944783807e1e0a5a2c03f226d174601f85d0875300fc1d44b438b9209ec5a0c23304392cfe01f821d03a2075411982f107512cf686983b8967710cc59cc45508592cde03087688d1f1a3c24e889ba176226a59ac7d109392cce1dc8b2b03291e6e25e879a964f2c9c1dd4a7194e2041450f4b3181ea153409d4b2f8942154a596c325043d2ca68b687b8964f06248b14b258c4a22c23dec18b0f792c8e0f081b89643424c0ca4b1fa10a10821cdc39b019d2b2656486b2963b1f341dc489391260ee258bc24b04392c56832815f04960332589c0f3063e0502427c737109d1f7e27987de962300840074b0f8a9610ba586c44308592c2e11b801703592c26010801303ea016a581c01316052c1e33c85e28d671cdc3594b0583be06e2581c1f503592c06154819495ff077c0c990f303712206877888095fb0a9c1504afb864a1d6a57cc189159d2bde40583e088cf119c2764aef8daa1aca573cb2b032d2b8e87b83dc95c3075c11181928e17204c3854adf8c4e41f256ec24f03712b5625e849895a708fc10e4ad181ee12c2567d16307712b362f885e28edf1dbc8324acb8a62127a564c8192129108e0318422958f)) (q (ReplayFast.packedGroup 6 0x4ec2a78139030a28b400185bd030e0e4463c80c7100a11a46984089833e004444c80030b9616f40c381810b9e17140c281b7145a1df404d808918ca2e4c50640898302060c0cf8017000a02245cd8cee8113067c008800515b606140c081b7145a060c50d8899033e1df404d8005061204ec09c886b0aca03fc5258289149a0d6c044833704d6053c3d987b922be45b40b385a701b902260c28181036e28b4525819f002e0a24526835b0006001444c818314361df404d8391148a065c04487c514a61bb423c803306fe075c0f281dd0b16163c52c8a5f184e320c5528d3e90d70ee440e88250dda1dec019810104de0ccc0c78a450112294c2b48479029e2ca406e4309830a06040db8a2d1132067c3be809b0006061c640830910d60ee440e86ed006607745c98cf290d7000c0c38181030a06dc5168183143622640cf877d0136320406280c7000a12cc2b284c701fe12fc6848a4b1a0219bc2578289149a0d6c402814f066e085c5224805830a060451683910f66457c0b3858f14be1c545f54309830a06045168183143600145288355065a20142598565098e12fc0a78d091a021ecc3378b8122be43f415281670612163c3778b5b14bd20162e585c5030a295c1dc88250ef60404153912a8efb06140c081831436004400b8005000620143be813910d51df60018005002e0044003877c90d733bc5cf886b18411df640281850306286c5cf877d10d703fc59e477d873e0e641d1818514960afc33882890efa334c6148b5d041e08542fd886a96bb0e7c1cc83a30722061451e81e503ba27746578cd68efb06145268181145a2e7c0858a590eb21df48498b5d03ae30846178c271a3607841618d27154a34b2613cb1d03a530865cf87592126061c0c1887d032e10cc60ec22301252d760198195185d2c762e585bd0bfa141a402cb9f186a348466d87590efa00cc0eb81dd03ca34d46a785fb03a60b0440284f905a6355a0dbc19f002222640db8d17186906de0018005033e005c00881b700522b6e0c08183173630b2552c39f073219dc2fc82a1057e179c36f862093db0ee43cec79d103906de0db8b9f073e06040c183a31a6e34cc5368a77041e08542fd89ed037e2a0c08287590136159c63e4a818ce20a824f6c183030229b40c380c514fe0284610811518f906de617811519a5067e44c839f030e06040c1839907460e446318b5d036e27145368c751532314407c8d37154a067c62e41b7800a06040c18c4d18a22d740c38183036e26f44f68c2701f2279c14489e2836f31445ae889918c60e7c1cc83a307222c7463a8d1f18c22b6c6948a81058230740db80130f9e34cc62e4d1f96ba31d4628889918c60e7c0c3839907460e440c28d1f183a2e5c02e8c5d1a6e348c0df8d289a3f314468f8b5c9a67420484983b901fa065263ac187030a075c014805d18392d760c2818316ba286a626c303027231625aecadb184e06145268d3d0b7a31541698c7718ea2d746264d3186c6297a63ac18509f22962626c187030a2b6c6138a4d134e06045168b1d149206fc02e889918c6295c62884c701fe31d400e4c2795b6000c2e585bd030e06040c282c118aa309c0eb805d03a630742fe8c770a0e13e4675802914b1309e0c28c551a622b6c44c8c63189a07d40cf8c1d18a204540198a4b0dda03fc6134c4d830a060462a8adb1132318c5cf839f030e0e641d1839118ba314469b89a7145a34f40858a59045a295c07f81950f961da404d8d33189934de07d80f9166534ce0018b949a6306040c28a99020a28f256dcadb18a12c760018187030234da56dc187030a34c402e8c1d18c2226463185cb073e17141c8801d1a722b6c58e8a3d03c231bc2f582d70bf2188436f8d3298eb31d415c8a4a845b172c2e2822c9a7b060400281830276316258ecd31030e061402e8b1c95b7061c0c28adb149a00a44f34d399132318c00285cb0b8a06141608c550586045463b867705420ae4699c4e318ea131c52b4d3198c2001c002839f07320e8c6288d31058231541618c770cee0a840cf8211034a0afa698c1d70006061c0c081851a62269c5168d331a6f092c05080c5189934ce44c8c63073e0e641d183911a6630740098c5d036e1f5c3e787cd21260ee407f81949a6700cc8a481b69a63075c44c8c63073e0e641d1839101f603e45998c5d00262c7668f8c1c9503009c44c8c63073e061c0c183a3030a26f450d802914ee348c1258d29058206fc1078c61033e06dc6288a810fae03f458e4d29830a060c50d818114da2a0c0828c549a47060c0c08a6d030e26f400180c51a6229fa44cc015003230741c883a3073e0e6400d8c5d1a46075c0ee889918c1348e00a8019183a314469181151a5134c60508c4c9a53006462a4d23802a006460e801b00062e7c1cf818703020e8c0c289a7147a28b410780330dda1d7404d8b931899226600c839107460e7c1cc801b18ba001c00185cb1a46079463785fb0bd218840e982d313d62262691cc51030a348a632c39f07320e8c1c8818518ca006c00c8c5d041e314460e8c6103ba348e51e8d1f822a3152632c39f07320e8c1c8818518ca34d461a80171a42083c65981dd147a345e08a8cda9a27061c0c1806b00de26f2685c4490c821c4c217498f890e263a683c1fb023e0172681c2f705de074a67fc0170492) (q (ReplayFast.packedGroup 6 0xfbc2788187030606144fa8a5915162bb40348c748e530ae45f7409d836e0bb4682409b836e026c64b8061153a31ba04dc42d088210b42198143092a14b454e809d00c2318c1f483b7104242d424e809b18a102762168433092a172c2de85cf0b8a2834394809d07751ca624a8821216a127404ec09d18f11a6e25e8cdd15a906de2648a9d036d16b60c0818516ee2af40828a6489ff097487d41b78286061c0c0852d036e13fc03082ed18b116a6313884e89ff0bb464041b797420e24065824b0b4e0e441cf82d7092a172c2de84ff0b52127c426906f20ce16b46a28c7719d206dc83245ad830e06141ef85ad185200b401789ae8b5b061c42c8c61186206dc01689e88b5312542e585bd09fe0e441cf82d7030e169c24f884d20de1e8483381b918c2335c61881b707be27a4015810e8b4f13bc2788ce889930eb426445a5897e2e3a2c5ccdb112a334a0dbc1870302060c0c281b68acb0f8c1bfc1d70c4106de538806919d5050e0a183ad06fe06dc264c5f90cee442a252c5cb0b8a13741e74389830e060487a43098cea442a0dbc4c90612050c1d685cb073e061c0c085cf0b8a0e8c0c281b700c20de45d08389003e11e406382110852004c83d805708021eec25291308713050c18481b700c20de40c381811742172c2de839f0b9e0e8c0c2838889930dfc1848143075a172c2de839f030e06042e783a3030a06940db806106f22e842648389842610242c5856508520e2469d8c3b1ad6140466f81e115da041e51e810715310e261d1839f0426173c2e485bd072215242a584691a0a33cc61681e10711162e2b0854b1a0a0fbc6164565830e060c68989ef00d22a222b0cc3b07de35aa264c1870302050c1d6837f034a0c240db806106f22e842e5839f0b9e0e8c0c2801f08f2031406381d70422092c22a8429002641ec02b83e308021eec2528d3b21ce06e223cc5cb030e173c0c2805500ba0054200438995ea2bac3248af086ff0c240a18187030206dc030837917420e242a58cf31a1e172c2de839f030e060c1c882d70a0e333c161837e87130bb4680437f89f227a40348a8486f3324c2a58c8086130c240a142ed81e62e72116cc351a42222c69a41e383ba22520dbc39f07320e8c1c8895b0a9631620cfc3eb185905260c381810306023404980030852031a0a1c143029235720b0c3eb011105462de85cf08c9050e0a181510b7a17146808afb0aa1054607b85bd0b8a1d6c5ce83210aad052e61481dd19a5050e031839f07320e8c1c8895b028631620a4ccfb028703d45ce41178cea178a06ec62b163d02762e585bd0b9e171450684bf1925026e1cf839907460e444ad84bf18c502262e581870302060c2e28185000a22640cf8017002202244de89a7013603ec07c89f313c6138c34b86990d3619fc4fb89f905da145419d856b013a08b409d814f19ee30b467787b71a6e446c0f286dc813b061c0c089c5030a269c0c189bd073e0e641d1839113ea041c6698c2919b634dc0eb81e503ba27745d48cd68137001404e809b194102760c081830991026e001839f033e0e641c883a3002e32a40088c2501122264659809d03ba32b40f18187030227140c289a7022e026c60b8183137a05dc11689f30aca0374610833302a2050c1c481610b1503760c18187011226f444c809b045a27cc2b28391030227140c289a7020a279c0a587b322be03745e989fb0b1e0d8c0b340dd833e01941848cb6813b061c0c089c5030a269c08289e707320e7c1d183911952275c23c820f037e03144f080a718f1026e0c38181138a06144d389f5020e3282044c19f0022005c44c800500060e7c1cc83a3072202246128cb3195206dc014837906fe16a42b085651666224c199826b013a11e404d80dd1652052204ecc2500520e641cf83a3072232a4659818115320274557437f800600140cf8017002202240db83790302060c1bf84c9827632921bccc2500520e7c0c08183074629b453b820f06f206fc541810519410de60c1818114da061c062837914fd0dfe0cf8011011230940db802907320e7c00b83a3072232a444c8cb3000a000c0c084c9153202761078479030e060404e837f0b172e4c63c437f830e06040c18065013e329465b8aad06fe04e204ec18703020314550809d18f113266598399073e0e8c1c88ca9030e06040c18479013631e4652814b018a04e43dc87470992225419b826b045113260c381830866085c0494479973e061c0c1875910fa424c2198c1d03250de60508c788613061c2e28449177d06de0c2818314360e640cf839f002e0e8c1c8808919520044612889900060c242b281b6861306140c08a2d19662e7c1cf839907460e441dc881d21021bb43ac80330136077463c8b95195906de0c08183000a067c0448ca5027606dc2a68017073e0e642e28185061219fc15f83cd14961a1c52e4309811206140c18a1b02961ee48b687b70e8a1ecc8af81b7092a32940c08a2d000a13242d285ad0612059c1bc80dc861306040c1813b0a9a33342a58cb70c5614b40c28a2d173e026c0519088836f00140c18181033e02246528139027606145168a1b113232cc2e585bd030e171465d84db14ae159425e814b028623241848551036e02840518a4914aa0dfe10b842901250c26377871314ba0cec39441b78302060c0028089194a) (ReplayFast.packedGroup 6 0xf823cfc0650f3d05a60be81688f4718a43d141c3830e070a564c62715911fd603287f495e305fc5ee4a7f8be229fa575c1f51611213e2fa884e8db30ca436c4adb86ce30ca286c5130a19276e33789da8f6711043d94ad984ae2e9a56ac4d716c52b061298ba2911317cc44448098bf220224fcc02313f12af633e8ad08b9b0fe42e64247800a091a46bc23911ad162e338858a95730bcc09149618bf22582558c02118012abe2f58c0882b315ac0ac451586d61452045c34b011527de29089f6955b17c467f49af86ee26ba552c37719c92a865cb8ca695370eac6364a9989262d4a446c5ef11192a3e07b8b80951b0c0456c4a8b8cfa41fa527c5f7149d225e33e8896810b15e40424a8996ce1842542c4bd101722bc277880a950714b427284b094ff08e40d581b1000a004c10e8ce7054129e61f883b894eb074c0ea81f303e23252530c30d056a0a7a51fc48701d927f6152833d057d276e26984ad000a448a4c0c45f049e20ea4aec30d134d156e2b184368ab3156c2da8558907b130485b47e789f20f7a38ac6710d451c462b883cc8e1b0d0c38883cc85cb05f4172880e8c67115c76d45878bae10ec1e9852f890610b228ac71509b3165423444a58bf2442a0a8c5bd027b173c23540d58472086a023c181030604f4023875b18b1011e02385cf0b8a019c0a8870d01aa114c1d5867b0c6503560c08183027a1c3467d804713ce34241cf839907460e444ae87e70bb219e433988cb1a1e035425284d90a2a13cc667451587c6203226cc4c1194903561cf85cb008e279c0c08183027a1c3467d895d0fce19cc27a839107320e8c33c88cb1a121bbc60c818702ee17140c28cf709b210d441e8b85178a27f45468ab114c22f2419685870a5e145406a495d9a12172c2e283ab075e33dc26c8435107a25723f3c0470e3e16f41c885bb008e06040c1813d0e1a33ec0a889e71a1217f42f18acd0c5217bc6778cf7086a20f4593470d885e011c1c889808c671c7438f85bd07221f9c319870c93ab17f42f1498189da087c31c88578e3a1c6c339898082a3011c0a8821f085e18e442b871a907b131c65241518302060c09e8cfb02a2087c0c08183027a33cc02389e7107a34145cf839f030e0e8c111823919de08440ef8193212621bc20a8a7900ea276a41ecd09086610d467b8cf3073e061c0c18399074604a4616821f047233bc1078ca5057e077415489d500ea29d20a8c181030604f467d8063173e18a422b887a808f06040c1813d008e20f46794047808e14440c08183027a320453f8181030604f40a88d0f147e345253fc45508b628062768cfa907b16f41c88151086206040c1813d1a2a172c1cf818707320e8c41e8c8114fe11542768a01018e33ec2988009119619f428384b094ff06040c1813d1a2a05446878221049628fe3138b9f073520f604c81b30cbb0e441d190aa82a306040c1813d0b960e7c2e783a302a2087c11c8cef0cba33ec1d6842f13e618dc67b8b990bfa17e46798d05080208441f48ac08cbb06040c1813d0b7a0e4423481511402115468a86270442092c3ad8c59173e018c213883d210e1e3c32e8ab90cb528060c08183027a1d6c62c8d1509da33ec22b8187030628045f08b89151e1bd4039807517be2c6c31c8bc282a30e440c08183027a08841258d15073e061c1cc83a3030a29fc6408511043e33cc11c8cef150633ec29888cb0cea05440638389001230b410784b1199e07742728457147e2a6c082883a950706040c1813d043e08e4677851119e6345431384ed08aa2e7c0c3818515ca157c83781d703ba0f745c68c2c94ff0e4411083a3013209742fe839f073219dc169829f054a00344f48acd057d29c607b85e3163a12c2536c449085d299667b85cb0b9e067c52fc4030111297623f80de9013179c36f861c81ab0d5406a88090615295e2778af694ab067c0f147fb8ff61b7242bc5bd072216ec23486730e3905a608282df10ae05a2529c4ef10e129464f7883107b91e8e22b912307ae0f8c21987a310b529361ba825d0fcf17f42dd47dd8fce1f72525c57316c9292615f829e948b1d9424e4a3d861a087a506c17d02f213c4086484187d221024fdc523220927e612c81d0825b04b42b9815a8117022c61549f785f61a5c2e144d784fe03c226ac4d509ae17424f9c441085d27be0c5800093d319ac05a4481885e120427649e78cda1cbc38e49e38de61f124f0c4850b9126f618f821e935f168c218482b875a20aa4d3c25b04aa0ea23fcc0190ff1232634e82fb0d49226607982a305de0a92097c005025e0252435c4430855213e1b281b117762fba402c4810cf22d2433c888516da12ba208c3b708220f722e6c4cd0b991eee25f849c82330eac08c47b98df21f223dbc01120f51ece5ac8593085d1df62fc88348e8b1c7438c83750911162e165814385660a7a034c5c5030606042de8143092a01a42a9855101e64532116c005011d06de874884c80d301a422a81430a5a0bb45c58cce82970bb467b4149830e06045d0409d89e616a204dcc8100c23162034c09b030e060406380230196092c1c4842d0866050c0c1809d00d207b43018149044608b41f483b7103a41bc1ef84f119ae052c2c54069813a172c0a18495013616f40c38181018e14041d18389036e0e7c01182130b9e10241768c2d199e)))) (q (q (ReplayFast.packedGroup 6 0x1eae07984f1031242cc09784c10f561d4a86cc06d21a601b486d80f3215e17bc6a490d8a1d7130424e50e988be3ad2871c2f50b8543861b48170a15303dc854479b89e21e6a3a9c4f10ea5436e0798f0ea1a703dc86950d981e63eda869c0f31f851d4e2ea90f72176355c24f841b20f916ce3a985b2a19b17bc2f28f3aa18f3cbc07a8f0aa01b17c42f685e52019431625e8814a1870fa46a250c189e2217a858c5f1216142fe1f484f11e3a41d420f8840a16717947895075a0ea3512858c5e51ff942be2f28fc4a15b210c28447659f8e179c7e2406d81ee17c40368765215703cc7cf50a981e63d6a3c4c789162d01b607b85ef0eca01b40798fb8a14f16840b8509f8bda3ef2831c5ef20c541c62f785e51cbd3976313902e95f717bc72e412f8bca17b47ea406d95f604bc07b81890eca427c3e590a720e61dec0009071098e01b284fc1890eae1f343b490710552427a853c0f3214317947e6509f898e41ae081806f077539be2f28e6e95f706243b2812f15f61e24839800100c203cc07b8ea7162e41ac7d64afb8eca03dc2f685e520ad04be3b2812f01ee03cc71e476581e61d9457d85ef1ead1d962f280f315f61d9484ec5f10bde3e6a842c0611d3d1d9607985ed15f606242f78f4d213a3eec7868fbd162e13048428cc700c21d9284ecafb025e38e284dc4bd198d2bee2f28afb212232ce25f8cb3212d42660988156a12f03cc7ae509181e63bda57dc8830bda3cc457d4cb387d232ca036c2a90c4601b4081508f9a8a4364663508d82aa422e1a08be4a10b3ea48358ea29e6312fc7984e25897e12f47124cb399663552451d0d5000210cc42a88a3085d38ae2f78e2a9ca7179472950838982331a139c4bd04e541c60798f109a1703cc7e74ca1902e3e422a4c54909d91e261f490f70f9a41c2057c0af0f124192097c12f01ea3282223c7d720c904be2f28449153a29b411f875b15a604bc2c98b79088e342c2aa4ca1800a17942248a9d047e1d6c5698b79194141fe2a784ec956b2ad40ca507988662ce41ee507387d220c4412907187ba2cec30a506d8da61842223c005088e10bc2b98094a0d700245de506983be0652831c5ed0bca410a830c0f31ead2c5e0ef87cb0fae2c160c98b1716093d3627890f72176119c6ab4f31897a3d3208ec2a703290436086811105be0472792c83110aa2e7278ec4f121b63512744c45f17152ef65ca85d704b2159c4fc8bbd0a21361e0ef8b0096ef07945bb4d8584b20872590cb21104d1ee615484c10f7136063e88b008f7304043dc8b009aff0fac5d54d7da19e2c026bdc3eb1aef12f455d4d7587d612fc55d4d71909a35b6837885e9acf0fac1ee4d658642087a6b0c5b50b821192661c2a9098e040466183ba99d707946ac8ceb1601357e2cb80c69ab70b4c2b34d5987de07945f94d5789e20f820dbc4f1036e331a659c4550341220e27883e91a8a32cc41384331105355625f8b1e9aa3115c86e4d49897e351e1f48abb87722a1c6a2489387d2077c55d8b171125351627883de8a4f12fc57d40598242048c29380589a87145c26d4d41847628f269ec5b50b7e140269cc08d012215f489c4d378462087a69ac6290ee534ce0ef81dd1b4d34c62ec8d2d862e0a941b682208fff02343ff80949a530bec2e148638c52218a691c3f103ca2cca690c183030e0232610c3e91841345e19e8a8a995b0d1c1a28cad1a2d347e2578d130961345e1cb8347068a03bc0464d138a2e138a67bc65f0a6533ae3aa87ca99d310b42c9855499cb0b4c0e7428f8bae00241478d0319bb087c1a282be8d370fac34d4c05868a301266dccc707d63372666c2bf06420bbc5454cbb86da00fa573cae7077532de41883de996710bc216852d08aa127c86c83da995f095c0ea4cad812a12340464ca986ca0ea2653c341227132563898c949943190404a8c97868632aa64ac3430799320e27c8eba96d713b42408b6a98fb16d42db84e298ef17042e384e298eb00840e94c6f88ae3a92636c3e918cb115c0d04c6387d213e44f64c33895a30cc2584c6186e605d2626c27901dd30ce2b684e2984f0dd42344c2187d6369a604c0f71811307637e868c983318a42ea4c1787762c6c24e4c0985a60a82600c1ff00b52fbe0c48773219e07744328b170abd2f8607b82a097bf0fac1dc4bdd89de205220bc5d50ee61f3485b83bb082e00025e9c53d085d2f262248a9d14da164c23585c1090e2efa5a9c5d50f9a42dc2968b52978b15b42ba842e9777077c5dd4bc386421d6a5b3cb67102d2eee16181bb11761ed259ecb3d16123b9259ec4bd16792ea62c88506974f43dc85d8b9d87c2119e22a846697370fa41dc8a87115d2e4e19088968f5706243d5849a9723077443281b9162f088c58b4b1d83122c725c6c3e9150920162a48b4d100a13b25c4d0ff09351eae4259081082a0eea270c31f0f55137e27085bf09bd2e161258ad2970343dc3e6841096ef0654342861095770fa45828abb07712db64f78772948b14c485b4415882a10645224b678dfa1f22567c3e9159d2d960c58b638a6218ac85b4b5d83be0fa45994b53972210ba44dc89b0d192cf62638e84965316dc2aa4b1f885a13b4219852d171d2c7685b8b27163714b4219842e961312f425f8e8895eb12f457a4afb89e22bd624d884d109641bc84083bb1676) (ReplayFast.packedGroup 6 0x87418e81fd17590df639082230c85059e0ef811c821b303c5cb81f5160608bc8bf40b3849a01b400684f1016612fc663884d20de419c861810d036e059c2e987c3082a44440a291130cf6178c2fd918f224d059e05984bf211e0fac0868cc7109a41bc86184f1049a01b424a83b102ce141440a8005031606244b880f309be0df46e88fa1217e3eba1bed1912305059e126806d102a00340c580f3028a332c7d7410d8a4e02ce059810d0c52436a086c0b309e20934036800d1e9a220c3eb88a7228205148999169021902ce03680b321b61d4c0c48b9f186e342a059c0b311064502059c24d00da0034059810da31a44da059c18b09e209343778753102a42542ea907d097212d437f90b521ee283424f8d571a8a161423883eb0a6a217439987b101661aac086837d0152059a8c8c00d2319463e3298858a31b17ec8645169858645a287ed0fd0615462e32786b8a3130fa40ef80daa30f0f8c8c2c6d30c4146063a4874b0e0d45fe56c83a8a28f0f8c6a2513d89de126a88bc6291dc1305e4128855182d3c0627785a89aa316fc59448ad8bf622b2522c66b0dbe1a724eac66b13a90a6633b85f907810936079824d0532424486d8f1907e713c42988d508533003403682990cee178c25f8299049a03cc2fe85f907e629140c58f551a923eba522d1810ea629121f9d0b11a924442126c2990cee03cc03683c10bfa17e412683f309e244f478c91410c4e21021f9cefb228e3c040c585d507d243dc1ee8455085a10cc539424d853201b433b83c10bf212fc6aa8455036e093214cc29907e644fc07984950ab214147e48fdf22fe1d4c29884f112f5228e25f88a287e70a648998299097e355422a81b7227d0a6614c80f307e6436c0ce8f1887e703cc24a82990ab201b41f98505001a0ec425f911709e61f0c24d884d20de35243939181102a25c44bd84df081e19c48868fc4a30303cc8a65117a162445c0cec4570339328e2fd81ff13f10a661f984950a0a03cc0368a5721223c642798299097a3c5433883c10bf6450431387371082260c63f840685334244079806d0936423c42583e9212645042fd8ca305323c2252bc4bf1aaa115452b43f387e646048999091031603cc16184f3225e3c628c0d13707e703cc1f99181230a44fc0c584bf09e21f0c40a84151f9146160c584bf230a13bc7c58814a30b062c25f80f30012001416184f30f86126c40a884d109610543d090672102043c0dd83b9022604540eb83e300b637328c0c0f31f6612541f984bf0a0a4604279849b109a41bc8c1c85f224d460607984950ab23dec7ba85310c5613bc4bd90b6849b03cc1268f5c96a7155421743f39aaa115425f83f303162d4c8c081b70c4e3e5a8c0c4bf14ad0fce6aa8455092a14140799181086610bc29685930f760fcc85a918317163dec313873709de260c84a518397163de28c0c7c31f6613cc7aa517f8c4e3f7a8bec72f0c7545ee39b8704948b445c7c58a44a2ef062c0c48f98a2eb08f4189821ea2e30a0c077516f85722ab2501c1d7140545b62638816a2d345a442c516b86ee16ea8b4c6510d71459e11f84490c7d2afe3138abea25f189c897465b8cbe196a352c72f0d491b3e1c883a30d9d459608a810ea2c742ec565516183ee06b28adc627200545663138e44a2af189c757514f8c4e3f728a6c6290c4e3f2a8a5c6271bad41b6153906d0d4530de0028239186d452625e90b6a28f189c7834a798f9a29e27c5c6270c523e2a8a2c00d221d450e0798f54960b43bc8678b0496a712fc5a94ae18b3611a214dc4bf182d0a6603683c100120a6414d81d315c2087a8a0c0f31e252e2642c84f3171144fe0798f60a27b062c89bc0f31e1544ce0798f168fdf1b4c3f751318dfe0442897d095225b20645e8512b80c638da551cb97154544a603280631c25449e0798faaa24303cc7cc511d8cd61b7c351511781e63d8a889c0f31f9144460798fc48f4f13cc3d35109801a432287fc6df0d8d328e004800503ee074c14581ae9547303c55181f51606074c0d7827506da340c1d448ad915a07dc0d78ca3035943d6681803ea1e70dac2dd50ed991208dc69050d98d4a1a7417d8b5ea183002414c8247046a29d2253c4a70bc542fe0fa8728a1670aa440b50b181e63d62850c34102a9427e08a8100a13b062483e500d8a9e10ba582c1df16090e6e313839a9f1f359487d822304962bfa262c45b0989342e0798f08908f211c3da4ca1a176229a632c4f3102901b62f8806c8f570fbc08a81e1006501b603687ab166703cc7a9406d8f5601b407b90aa80db1eac03680f3213a2ccc6a490b1201a426c426906f21812cce1d885ed0bca1f746a38f228f57175c00487ab18ca342c07b85ed0bde17947c78f7f1f1a0aa426383e916ba0ee45998f771042075c0e986fd05a632826b8c4330a11342e07b8efe98cb1eac63285ef20c131963d5909101e600242f685e5097e175c7ae8f5f07d209cc154882116ba2ccc85a8f5503ae294c0e982d31ec11eae3d58c6501ee03cc2f78fb898cb1eac86c80f701e635c485085ed07d2342c2638c649ae303cc07b8f110f5743640c487ab1ae242cc07985ef213d42ce26090830ea606dc42a841d000135c63d580f31ae1418e2f78e1e9ae317bc78647ab8f5643640c490be8f5743643d5906301e613c48598d712105)) (q (ReplayFast.packedGroup 6 0x2e7c11582eb054a0a742ee86770cf626bc4c6826f180a0ea2137c18905f20bec68188ed131200843568ddf1ede0454793423b81a6059403b825c845703cc0b641fb980a0a720cdc57f0799034e0b2837304ae010e5899176806f05940c4818b006e237413589250086066c12b8eb101a608fc723419b806e2374137891b02ca09ac4928217008605bc03b8b9f0312062c3c183a90476066c14e81bf1d62034c723419b831203cc74f80d31c6905be0c4839505fa0bdc17888ed12720a740798f0901f203f447c8973009b15e489c4043806e23741358239124900de0b28077119a2e7c0c5822b130e09b413889251236010c11a8199033608dc49c80ed01d617042dc8037009a08140fa84cb11da05bc1d4815b121a0db447c894501f2041477d404382ca085c03b8b9f0312010c0df825715161e0c49c829d053e03cc3388f09065a01340fd88ed075203e41a588f8865b03ac077807f0b82171c47c84dd01fe25ca021c0770312062c02180eb041e160c03f82fd127223e447680f91e35010e46680370086132c8bb422b80ee124c076875b079201dc0b28b9f0312062c18f830d062e085c88183a9124a2434134891b009a0bc40fd820511da25140f5c1051ec90596497816504ce09944c381eb11b90596497822b00ee2e7c0c4818b02ca2374196890d014209443f983bd0e860efc186831707520b643f8894505e20bcc48d88ed0052079a3f8c2d903160b14163810b020a1aa44bd88ed06022624356898d0cd3166c879447d8afe2b4c0ad43bf925e062c115816511ba0cb448680a104a21fc439e8191162605fc03b8b9f12a2038447c866908fa262c3a5832f074a0b641df83a88cd30d2c10d43bf925e08ac196890d0316059446e80a104a21fc439e895101c223e40c88b1302fe0e2c1df894512a211f44c5874b065e0e9417082df13122a34476447d8afe1d6c0ad43bf925e059446e832d121a02840c4818b059e0354758432d84420bae18f910284570d841a9835f131a2544486831f193507ae03b81ea82cb01dc87d892f02ca261c0f5c49317a90596325864d131a25a463f8bea81c30cb4182407780ee2374143898701c224bc1c7864b0c9a26344b490fb17d501de070892f072e097c0c581eb123609f41428925224e261c0b2890d01420d7c12887f7070608ac033807300ee23e44af857d02b507ae1c781eb02ea2a9489b898c83d70e7401681d701c224bc12f818903162434050835f04a21fdc3f98383077a0efc7588d9d01be07ac0f38a9708fa180417585fd12b219a44c4402d805200b447643bf81c224bc0c5825f121a02841af825103222c4c0bf8397045e24945608c8b077e251416e8cab07490efe49280e1125e062c12f890d01420d7c128819102fe322c1df828912720cc43f2c2e307490efe070821882cb0384497838f193605cc4c685a10caa25a2070c38f04ea03840b2898d1aca11a2195cfeb0e6e3fb20b2c38f01c209d413c88dd04ee246c13d89870e9e26f40b9890d06c624940b283bf11da0414578894506620cac69b8938877f09d413c88dd04ee246c13d89870e9e26f40bf8925073a0e5c12f8cab005a08941758a8d131108960c4818b077d00b6013802d220e25620b2c397124a097c46e836305d223b4655839d02ca23e489c81550b7e34e4008910482cb163c1b1818900e608943f2915f02c934de144895099570ce419b87db931632ac47c42e98312062c01482e915e2079c198832b0fb624e44a8917905120b144a240e18b6a34dc2db85b504f2237413d898708fe09dc48d827504a60e741cb80e1227223740c4818b0c06023400891351bb103862db85b5124a246c1ce839704be06240ad88f900e60cdc11287ed070603840139135805244144764d37863e34dc89a51378b4225a432a892f04f619244c35135872e0c7c079815d027d449e18f8218a2270a1c076484f909e0a8a888c66f001212b400185f32121443e33784ae959f062456750ed8cde134c25650c38bba10bc25784b10aea430628b8b6a8ed70fbc3b54d438ada12846a15091a122448a85fc063086a1092382c5310c561c1234fc2ef05ea1a7a848c3d708e612ba606d12307a6145c606508f8ce202d283cc24b078d3d362f389ea8397088c4de4087810e30aa0b4c35b02d1070e0e581c2821b00840864d5b8bba4302578c26f15e1342e206914c99670eb48874aa380422a8a600c02118012bae1ce8aea8e1b17ac3864a458bce291261bc5f1186d2c1e1d78b06981319d460449db8be6276a444c66f1111328e1b9825c817f02fc0a04c75875a003a636c72f0e2d303e2f69134977b0fc40f280d0972f17f46ad4ab783be2ada5cac01721d928360118bbc940712fc796497196760eda456c5eb1159220e2fd81ff18e907f601185fb03f91ec61048013035d1c36003800b1159196e1f18ce0897308e410f863f0c7a1114386424d875a45ca059c0b3212212fc25c90b1049a31b484b424d849a1ec40599091097e44fc277849b109a41bc25c885f216112d632d84b490bb1cbc32147b180da00340a244b981661ec489f84ef212212fc25c47b181664244126806d001a051465944b989723552399d0f720f11aae11c8d648ba73ff475a8ca31bb5149e18185108973115457b44b5a0de419c1ee8a03037111c625e880c83fb2e5412c851113f2) (q (ReplayFast.packedGroup 6 0xc3418f80370132062c128816f0322262c1d2847d066623e203bc04305e20a2414b802d042e09ba016c043006e2e7c0c4818b00ee034c18b8321005a257413082cb1fd500b602180d3051224e418b830d006e02645cf80e105960ea410e825f173e06240c58bad04fe0a0448d88dd130e0b8c016847f03ce037c1c187e081c3034c190831700ee06240c582611fd5034e03b80430312062c070836d06e20b4487d80d281c301dc0b280e101d6010c5cf82ef04cf00fc10f40eb92a200dc0c4818b00ee347468c804301322e7c49790fb04320d4c1308feb059603ac48d826304a21fdc0c8838304ce24e41a283a904fe0a0446e8987005a2972133c3290fc903ae03b821902ca2e7c3c180e189c245da03bc03704b2088402182cf05922e7c18683a9063e00dc5cb825921f6101c4c6892f0caa192c4b48987050e429c5d04043806e2e7c0c4894500ee010c07090fb04ca03ac5cb81550442087418b8bad0a0a101c17e897b131a23b435881091edd03ae07090fb00ee06240c580eb0cee08847f5831704c103ae03b804301c243ec14f831704c203aa132c67d17c10986354818b03123fb42038bcc81d72514070892f06b2010c49c82db00ee00dc04c818903163fac163867710020a843a880f704a23f9412f826704ca02cc4c388dd1fc2124c3be85c881c32514021893905b601dc01b81890316096412d82551a3234740b282a1053e3d9407b83030642038410b8fe51fda249405983311fc202747f582c70efa45e47f383a50cc209ac4c380eb11b905960c4818b0cee19ec1df80d39fd62f347f6404380ee251401b81890316059412c8d191a3a034c4a88a8b06a23f9413082f70086246a130c165006e2e7c0cdcc05134d010e0c4818b006e096468e82a705f20acc4768fe91e361304347832f15e2237405b804281a700dc5cf830d064203844ae821705b20be415982f7124a23b448d80d304d245e41d28339066e262c0cd88f883d30c5c110416580ee00dc0b282f7173e088418b8bae82cb25144978359013206240c5891b04c60b7412887f3077a1d0c0f382c502aa07a417c816483d3009c0c4818b0242059678d811511d9055601181cc80ef251401b8099173e06240c58077056a0ac415c89a7125e43ec1ac815504a21fcc1de874302ca246c16e81e703d20b1416380270c021aa4090846d11da262408282ac846b0aac4864165806e2e7c15a82b1134e066410e415584c6098448d8199124901de4a2803701322e7c11a8077062e03840b288ed05261fcc0aa892f134e085c17e82ea82ab2e7c0c5825102aa097c1d4429382ca23b44a2807701c20c8449c82db03161d0c16386a905260c043f88989055b243435682ab935e2632149c07702ca23b418b8235173e0ea411782eb040204820b2c94500ee038418b893905b608d401b8099173e062c0be8165134e0ea4497825f045e094449282eb03220cc414283a50e9e261a0b2c94500ee038418f893905b600dc04c818901a620043fe8751222a05544978217124a0bac19882ff05560ab44c480f90d0623e464b898a82ab0e740c5825104c6099c132891b130e237410380eb89261722070c321062e0d741ad898d121a168c23440d3862e0c7c0c587f1058a243408481710b3a25ea03bc2351272251401b8b9f03160a7c14e82e90bb219dc00280f3044232740d789a704b6055417e82ff077e23e44768989131a03e43568f32806f034c1498037056a08d201bc293128a034c01b816500ee2e7c0c580eb12a20d4418382b107520dcc1ba8b13121a26340bc874905c223b416f810501c20b12170c74902f225144a8835103162a344c482e10d5a0b1c070c7fd22f21cf41d280e1065e1f6a196c67705490c1e14980eb01a62e7c61b829c81d70a4c069816500ee2e7c18b821707520ac417581f305fa23b403b8b9f062e0ea4069829302ca085c15882eb040a24e4492831f031617c456d80eb11ba055447c807301f23872175c1ab03521764172c00505410a4e069816500ee2e7c1b6824707520ac417882e505262542172c07702ca0db45cf80d3048e0ea417a89890e9a08ac48682b105e623b449c803706520d5419682e4848f0c346034235861a08d4530824705390ba65cf829f1ab60a72149c217052e09be5a88a7e847715fc0ad422b86da08ac0ba816d0b6a0c7c09f821f193a13da0b7c189066a1a0c5d9880e81a7034c03b8b9f047605bc16483a9180a01dc0698b9f047605bc16483a9061a05940df891b05a600dc49c82e304de08ac0b68be5027d09be1868951064e0624589890d02f20d54678880f0e7a038418388f90dde0d3c2038701131905be11d80d3006e059403b8b9f031225141758b13121a05e41ad816f061a085c1d4892505b21fc440091790eea09bc49c833119e20e92137c2d906b606240c582f905f60bdc4768989123604143a681e703d20ba4013860511ba0f244c3416f84760bac4868b13128a034c01b8077173e0624545826f00120a4c1d4816f03a617742fe829f0a0a0bec4bd898902161abc7b74293928a0a4c4c683bf180a0a7a1dfc6770cf6101a149c32712a224341ad81790e920a4c49c86d9065b1cf4182429392a22c4c0c4829306921c74196426f92a225145cf8189054a0a742ee86770cf6101c4c6826f07520d24196c7011f4d0bae4a280d300ee) (ReplayFast.packedGroup 6 0x241c47e88d31206238c47980fb0a19028e0c48f090146233c46880fb11b504160c48ebd1d1e3aec6ce8e7d0e6e045447840eb859216fc2e0856d0ade11ac21685590cfa03dc25682650a0e0bec82f407781d601dc02180d3062e0c345cf85010a0e19f41698c090bfa1b240e782fb0f0630e2075c04301a60c8418f802d0b7e171c2ab846b085a0874318893080ef010c0698321063e062411280eb08d61214243810500ee3e92082c983125a192c4bf4077831213e474780771ee103ae112818903d5010e0698317061a00b45cf81890b2616542cb8591020a05bc021826501d6051c11282c90752094c0f5c1fb12622f5c0528c831d1d03ae069802d0b2616542c8810502de03aa0cdcad309ad010e069802d0b2616542c881050a8205bc2dc8321062e0c345cf82890336085c3c181eb039e17ec5a1804283d72e7c0c4818b1fc624c414083a905f61b2c0f5419b833608720f5c23508ae25ba0cdc5b7005a1644069819b0566041433e80f71866165c2ca839d095a0c8421c859302de0ebc0f582058bde178c2fd8b7283d70a2417d86cb073a0c8418b825d046a07aa0cdc0d3005a164c2ca8591020a05bc18b830d063e2e7c1d4821d04a645da0b7c0f70cfa16dc18b830d173e05bc15882b9075230cc117801b0bee066c0d6416f81ee19f42db8317061a2e7c132823902de0bc41d4819b84ee0a14498416f835617d42fb8c32820b041411c810504be0ac40cd820714fe16dc08285b5173e034c190802d18d2136c12f82b103360bfc10282d901c2165c2ca85b9061a062c2ec867119121c4456a826f1242241c4bb893512f2236c4ba81790e960d8c135816e84bf034c190831f005a164c082826901c2165c2db85810b6a0c5c1868b9f03160ea412f822f043a31a461c84db04f20bac15c913904de1c440918921120e23dc4bb88e911b625044b183370e96028c0b44269862e0c345cf828903360bc45d68c38833717c411c81aa81c30c5c1868b9f15820ea41648317061a2e7c56083a903e60ac407085d70bba0a8400281ae81c30c5c1868b9f14ea000c07085d9052231040d7821703e62eba070cb9f061a29d4004831705420ac40704105805a16442ca81050336089633b82d30bfa1b420cdc10501a60c7c0c48f9f005a165c2c981470312066c75d8e891edd066e01685910b2616540cd84ef03f725944c186551259066e01685910b2e16540698317061a2e7c10b825307520b6416484ef093e242c4c18923128621340bc874906c61ab4837894705f60bfc1808937123223ac1988269044a00bc1ef410581a603ae18f917681a725b40c4818b03f644840fd802d044203ac0cd896d05fa034c0c4818b1eca1bbc1c5836d06ea2a2c1528fe50ce219dc3888feb046a0b7c279894b130604142c885030a3a23c217ec96d0312062c0fd82fd1fd90c1e01f8d64860b189440342fd831608844b681fb03120c147f4867b05fa0dd43978718860b08844b6867b0cfe0bf41c5838d06da292217ec2210336034c0fdc02d058e07ec079821f01d604e42b982dd847e0572149c189133225244778995020a0c120fdc22104ae094c5cf82c707520b240a18a8b005a25b40c481fb054a0a7433b867b077e0bec15582e90e220a4a0fdc22104ae094c5cf82c707520b240a18a8b005a25b40c4800903f61bbc155871105fa340c17d85fd09120a4e2828f091f460b7414984c10d02251c80442dd83120b7217ec2c90286062414f85dd077e074c17f82fd1e123e8c156893d11de03f44bb41438ce2050a0fdc0090442095c1298b9f058e0ea41648a8b005a25b40c482e90cf60a7c1538d030bfa122438c87211e123e8c0fd8f9e860b1ab47b742e983123e9a171c18905c22474493895504d20d54601830485c3062416d42df921e240216ec99905b71cdc7d242c7847a087a162c18911f625dc49e80ff1e110ab614986870d0224ea155c56d16521372149c94f0dea25e2138c2b105920ba2137c26f203640742608f2a84df09bc45e8f2e84df131c25f902a833700b411080eb033609640c4818b2242098e5cf8c3684c311545ac41fb89821a3a0cdc259173e07ec130826f04c608d433b82a505de066a137c25b173e19ec6b28c9f0549098e12d84d903d509865cf8c070562269a0f5c91104b22e7c0c4818b180a269c17782f9129607ac47841fb84b60a8c1df86710bb2447c5b4829d04b206240c5878d05ae0e5416c82f505e61c440fd89111332255449f891d132e23c40bc83550e960cbc0b7868315e209c47f4903511be254c64e8c13153107ee88f8b69031608d464e8ced027207ea11ac18903160caa0fdcfb30e6e3ed2075c221005a03ac4b6825906e62e7c0c4818b03f6269c11a88990cee19ec33e83bf1eca3fac7f68fe509e61cdc2828982846b165c0b841fb8b2e0dcc128823503f509460798170846b0e5412c83730b2e05c416b80f3180a447a0c8c55502cb15bc21640eb84420dcc016859702e9034e12e8275043d01de39b893317ee2442021c5930b2a24c201bc36f054900b6016896d005a010c01b80d300ed038656083a881a70c5c1868b9f0596034a06fc0c5214e032203bc317061a00b401b8b9f00ee034e4d38ba3075101de1908077125e034c1b0835f0469034e02182f1123601dc497826305e623b40be82f513121d3416c82891272)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb429683210e3a1c7c5cf8189154a2c4c050825704a60ea407082c902860a94545829f000a00241478d651a0629342da85b70c7213741eb8f9f01663e6a050d0fb00ef00b45cf818900ee062c0f581c303d202841328a8b062e028c0fd80a1031200b403b818b038607a45458317061a14b40698265087219f407b84b1075e07ac5cf8253042e0ea417d82b315c2145c82f8507040a31f2051c0a1031200b403b818b038607a4545852d01a6099421c81eb0bf6028c129821716e5028e03b818b0386062401681e9014607ac077839301422a2c18b85fd080e03244988bd7014903be0c48e9e814702840c4802d00ee062c0e181e91516099405181ea8143062401680770316070c0f4867d0a5a03dc25880c903d6028412c8023019a2e842cc8866814306240c581c300ee3e7474f8fa7037e00b40f4867d0a5a03dc2588b5b03d60b4c06482db08b62444499896f0142166407741bf83d60b3c1648b9f04a60ea41868189005a01dc0c581c303d2225c0e481c721ea14b40698439064e0b4c20381bf01923e9c17182de83d33e9c7cf85311f3903260c581eb019207a412b816c83d3062c06481e902d903260f5818b172e26bc06485a104d2159c2ee851101460c5c12882a084d30b3c0b840c9804609645cf89310192124c14385c90bf6144419f8317167d097e1648bf4838700b429684ed03d608ac1348beb0bfa070c0c5807704bd09a60f58269034f0eb42888a0d034d09a6016852d09da1204134846a85270c341634269805a14b40e181eb09da062c03b859f04d109c61298b4084d3089412fc52d157a06241748f9f1ea60b6c2788982846b01b42f141c383d608ac016852d085e13b40c58077173e166402181c301a6002412f82350442087c1e2863921ea2fac16282690a36140c33b82d3053d09a60c48fa70d4206241568fa284bf17f42824235805a14b427681eb03860a542cc825e838700b429684ed0b3207ac11581c30bba08d414b825f8ace1204235423583d600b429684ed0b321204288846a84570c5c5da41c3973e00b4296842f038613b42cc81eb04be08d417d82ef04562fac82f8502846b07ac12f8235173e00b4296842f038613b42cc83a904a60884144822b0a01097e5cf802d0a5a10bc0e182a105a6141211ac30d180a0a8a115c51b173e00b4296842f038613b40f582a5062e2fac82f850481470964051815483f7073c3c1821c838719f40e141eb831601dc8bb41c381a62d24860418b805a14b45cf8b130386062c0f5836f078e00fc4de418b81e60c7c016852d027e070c1a38b1300ee06240c5838d113219f410f808b085e07ec28881750b6a0b720fdcfed1fca14c47f141c381e60c7c016852d027e2c4c03b8b9f0312062c44b829d06de0f1c10f827506960ea41648fed1fca14c47f184ed0b42030c0ba4077805a14b40c581c30562038403b831f162603cc44c81fb112e0a7488f867105e60bc44d783c704d608ac13784df016e25dc49a88db11d2253c48a89790e960ca41ab8af080ef070c158825f00ee19c486882ff05ea0b94452407784be070c07082b1005a14b403b8235047209c417881a9035609ac00285d9043e329c68f826884e308e40e180e1046a01dc12f82b1173e099410f8c69194e09a626f826884d7006c5ff40e181c209c2134c18b04de25dc47b89350d0625d418088e901f23c2a11ac25f03860ac4016852d031608e42f888ff035615d422281f30469097e0e182b1072a09a41e682390be2097c0f981aa84d3070c33882b1047229fc103810483872e7c0e181fb12da0c3418b83a9045e2b0412f83cd0ce20ae4082820314fd097e016852d031615ec2bb842f046b034c0b741fb805a14b418f80f3027e301c2bf877083d703cc016852d16260c7c5cf829d078e087c1b9803e838708e41238b9f22ba087413d8b4b075105be7d68fb50a623eaa069c67d01ee12ba03bc18b1f61010e5e290c0805b00b4069831f0642010c03b816f038623fc03b80d3062e0c345cf81eb075208bc190802d0e2230e408241eb80ee010c0698321061a0c7c01682b103d615c438885550bea08e462b826483d701dc01680d3063e0c84021816f11fe070e2b784290aad05be03b804301a60c8418b830d063e00b45cf80eb02de0ea4158826505e2070c10b89288387313c03b416f8386034c03b822f005a0c84186816e83872e8c03b419b85620b2c13241918ade155a0b7c27704f60414388915c820b0ae42fa81aa80ef034c18f807722ed03be46f848708d503ae0c8855881470c5c5cf82f712ba2eba03bc0d3005a04dc05180d3062e0c345cf807704b22e8407582c903860ea414189f881d7028c03b8ba1028e121c12c80d3062e0c345cf815505060ea410e8bf50335028e0698515005901de0698317061a2e7c03b825307520b2410b804306420c7c01680eb014615542ab83af01ee0994159871102de10b424680ed01de004458840a381a60c5c1868b9f00ee094c1d482c905b2085c0218321063e00b40c480eb0aaa155c33e80f704ca0be417b82fb05661c4489c905f014612b40b7842d03d6174428f8d07020a31c41708fa683d710ec63b416f88d611dc24286408147010c01684a10a0e171c23580d306420c7c0168b9f085a11cc02e810518e21d240b7829306c6028c48f88d91226239c19c8af082df) (ReplayFast.packedGroup 6 0x79e2f587b0837f19dc150418f8ce222a2057c1f3056202bc0d785d70bb2074c00482a083171704204417f8982211a0beca9b0a1d05ee1f7861116ea0f7a0bcc5fd15d105de15c85f50e2905ce2fb801b040206fc02e416d87d227b201bc67d01ee0da401b415b81de048a0abc2d31a2e30220a1c5fd19c904d62fe82d3026104ce33e80f7026630244fb82b917f62a3a099c50f16be1484256413183a609dc0ea412d8b7612242cd8abc82570be413240ef8a3a148c25640e98a462ae205cc67720be089405bc51b1a5102be001800513be074a04bc28301e1022e22b8ec0810317ac5bd407f86da0d9c1c6838b057e19c4152405986920f32029c40f0aba1b9c3a08534809f17e431040498be206b201ec5d70c7500ee098800e807317dc0d6403580720dbc01a817700761d6c110821f04ea08f41d482f505de00f4024812d02fa05fc4d889b5134a022c0ae89a9085e16d42bc857f02ea1a844d680c30d0a26ac2078d62809302dc27485c102b900f613a817d02f605fc4ce80b708ba00f201dc039006a05f40bd817f007608fc02780491339013e095908c809300e41b7803b042e00d40be817b142e0c7c02780b9143a05c42d18655144500f60bd817d14362ee451f8a1f07b2287201dc03906de00d41c38385070205f40bd8177004e087401e8049016e00ec4708a15009e04d48ba80e10752286417a82f11442284c0c782270fd20ef40f7860914360114157404f86de05b201dc0b706de00ea024c0350b560e1c1c2838102fa05ec0bb817f004e26744d1812b06822d1407082f505e226944da89a1031e089c3f48747077a231c0f787870c0a26dc4d9857f0c5a1e04048815a807b05f40bd817f04f209544ce803b825605cc2da8ca6807300d40be817f02f2267c01d803d009205f401a817b02f228441a08177168a038417a82f1145228d45128039144e085c02786010c121814516848f1465013e0be8179146a28a42d785ab070a013c51b818b0f0e253436e404f82fa05ec0bc8a110b6216bc1c383850afe18bc0ad8a330de2198c1e6888f0cfe22e201cc17d02f605e4508834102fe267c47285ab070e0e141c08027031e089c3f48747077a231c0f787870c1228dc516857f008a00e489d815a809305f401a817b02f228441a0817f133e16c42d58387070a0e040bb82c1004e019c07180e9010201fc5698b4501c228bc513824b05e228a45568229144a1fb43f4818f10920ef4642843703ce0194057403b809e05fc01a817902fa267c0bb817b14222e941108279145616bc2d5838507021d6c10f803b05ea0bbc1788a35144a014c3778049146e062c3fd86010c1218145168a33008a00e466c405382f205f45148a3502f628442d785ab00a628dc3c388c522360b9c354840680a70d2c2bf815c809f05fc01a817902fa267c0bb817b14222e9451585b10b5e0e1c1c28a39043e00ec1a582f505de0bc451a8a29144a013c029857f0c5e0f34519867f0c0a198c59286dc80a705e40be82f505de28dc0c586f50d4e360a027c17d02f228ac2d5838106f61bbc0248a370f0e43f445f404982fa05e42d8838707020dec3178a330c0a198c182830a807b09fc5b0403b8442087c13c834b075100d61798177006a0dbc55c85b702ea05c401d803d00830c7c288403d85ae0c7c1e38267223d00ee1b78250806b0bcc01a8523024500d604b817f02f200d400280150022012402080ef139627344e2908d0076013c2558ced02662f9a01dc17f02f2272c0778015000a00f42b9910f007500f68458780807705fc0bc857d0ae6271c4e783b3092e352a01ac17b02fe05e401d89cb14de242401a803d05e6048c2df84cb02ad00f60bc803b02fe272c0bd8a6f05e603a403f8b45043d00ee01e803b012e014c547804e80a70bcc029404f809e352c65c84c71add013e0278cb10982354a027c4bd097e331201ec09700da176c83d82f302fe05e4007803d006a048c4e689c50b8e16dc23583d9139100ee04b8059009e17642ed85e700da05fc0bc800f095a00f401d8035151a272c4e289d1137e182465f8d4d097e35a2027c17b02fe05e402789b911ea00d40fd800e809f422c17981fb009e08140ae85bf0245013e0fd817b02fe05e40a182f3009e08c45a2875a846308c40748090840b05ec0bf8179028726e447a814283d708dc10c41c7845e08040d6404f80b219fc02781eb038e07ee546828b0e2907ae2d78387070a05ec0bf8179004e00ec01a8a8d137e26e44e289d1011618244e086dd11621dd40f7818f13860a2410f41c782f605fc0bc81c7001e23d404088d4838f31d40bd8179038e1234229857d0af623d483d84e9222618f20e3c17f02f22354007404f85e6013a02cc2f30be6014e891804f809e014c01e8058838719c415c884e837f09fc0d6418b82fa05e462f8a2883130d1c6114143806a003a077c17d02f605fc0bc8a11008226e2070c2ef1951032633885df001a002c67140a585de359465d90fa81471cbc4f387190b2a15b42a940a18ce20a8a03bcfc11f7214c47db402d973e01dc33d8321052600b428890fb134e22648bb82b104c62da2016c29300ee00b429683210cf61c7c5cf80a101460a7c1b8821f19a20882051c07721f6028403b802d0a5a0c8433d871f173e0dd418340a1814201dc1c6839d09fd028614980770cf6)) (q (ReplayFast.packedGroup 6 0x61c0c182ed0127024c62c40c5818a0bb409e806319f504f606282ed029604f421a8cfa827b0e7c1cc83a3072204f467d8d15119618ac298830a827b16f42e2855701a612cc11340c585da04f42b081490cfa04f40a583910b7a11a41968cf3085e10b4034845504621f5c06282c10586343c52882c507d2139468285f90da103160c3818120ca092c062801f033e294209ec5bd027a10b231ac0470b7a06040c185c50aaa189607981388b4f06040c1842f027603d42cfc0b31ab915be059895a8ac316f42e28b528abb12741ee84b310f1154e125855c892f173c2358b5887b300441ec856e88f30f8c133445d800e3482049c23f01250f6603d8d20865b0bb4667428b8306061c30142118052167a039c5ef0bc5012611c8048805301cc2eb8187030200a400f85cf0746154c2e48ba10b960e7c0c2847903f608440098057080208e4220863e820f11045a640738aa600a400f818703022e842e5839f0b9e0e8c0c2847903f608440098057080217dc865402b8cf6442a014c32d030e06045d0839f03060e641d183910b4e19cc304802919ae154c10989dd07de07844eb8a770056334c301823918aa01cc562402b87460e441cf83990052154c4ee818703022e847c78cd68053154c196802907de169c3398609030e06045d085cb0b7a0e7c0c183a30426125c22e828b020e349c015850116623412015c3ef005613c41ec85611706276c3e28d7916023302015c187030a00aa083c10708b900ae4ec802b14810a2e22e839f0746084c1458107803617dc85e40298b4e19cc304832d030e06045d0839f0746154c10986251aca00a408382390515041e0c08185020d00a60c3818513ea29640148aec8c4b19cc2e585bd0a020ebc2d886c50d860c846b290c90c6a1c622a9c5a70bf219cc19080470aa6442a304c5cb0b9e10243be84028b4f061c0c08ba10b4e061c0c08ba1073e0e4416b867b0642011c15280690012031c302c4550589175633d83210549169e1cf839105ae169c2d8c3211515169e2d3847719bd16be66784f91a1d154e1d6800d075e0a3c2a9432d8302060c1968b31185907ee2de81870302173c0fd432d8b1a30ec1908c2909e2061c0c08ba1186201a4296822104960b1422a80c700121dbc61482c105860cb462345538b7a17141d683af0aa516ae33b81a28b3f0c8432e458d8642011a2c1c0670b96173c00c8a5e8b0312fc670457f89662a3a2becb39107515762ae81b88adf061c0c18011011d0a2e2b7828b1a7d15d641688190f69125e24b8c308adf07740f08d268abb08c43eb44478462111a29ad06f05b114762f7864282c3172c2e7816081fb29ec50a80fd14f9058620181608a1f17ec885450d8bd64582281c441024d13fe22f82c487970f2c25744f78bf620d226cc629065d125e1f78d3e86ff17a41bf44938036003a23fc00110a911f60008cb688ef13c427c8d7288e713e416241cf83ee17ec0e7446d8daa220222ec2051a9e0fbc61a44178f6a105640c82e2881f0f740008830845b061c0c1822c880f0e7c1cc82bf030606141f88c2f1886309420382a916aa182451d4407898e30940f283f115ae1a1457943c988b20f72147c5bd0302060c2e2813b02720c942a8420f873e0e641d1839112b60a1c649407b841e01ec1d680b30012001426580f71a0101ee10783ad0472088c2198181030601ec147804709da04ec10b818703020f240018011018a026c1de8cee879316f42e7907b08d50f162638226851f01ec111843300d20a3c1dec187030a099c17583e321261f6402e402d805a2cda1d2c02d0ed50e6e0168bdc870f00b44314385805a43121c1c02d082d0e0601688a286f700b48974379805a2db21b7c02d16c50d8e0168c6486c300b469a435f805a45221aec02d0fbd0d6e0168c1886b300b43a94357805a29ca1aac02d20e90d4e016884086a300b441e434b805a105219cc02d20f90cd601687f4866700b485b432f805a4222195c02d10290ca6016839a864f00b4564430b805a1d8a183c02d0b190c16016887a85fb00b43ae42eb805a1d62174c02d0ec10b9e01690e485cb00b43b942e3805a4252170c02d10dd0b7e016887285bb00b42ea42d9805a2b92000c02d00010b160169076855f00b485c42ad88be0f82147c239051d0a4e16184f913010a3e1768cee82a319f4538407b841e08e42198151085208fc31b863100f5098e0168ade80f700b4111839f030e06040c1839907460e44147807b18ba33bc09c821701961f04643407b805a088c147807b18b2098c3e08c8084c7061c0c08ba104c501ee11181870302060c4158139042e032c149839f07320e8c1c8895b06f201ec3c286f70dda1f1c40f8bbd10ca064c1db8d6b1a76075c1f18cd4852700b46aa8c790f823142147cc2d105630ec6aa8c2484c733cc6168a5519dd083e1d881e38b9e171455941518302060c09d8239044610cc0c386370c6205445d08c2d07460e7c10785cf0762172c201839103c6187c13188090bba0b5c15082a719de065c3e587cd17f1078e10281e30516225467741e39a4e078c69f428b83ca078468d4287805a1f020a8c15109d9098e2e5839f0b9e098a134c43304cf00b443e42638bf2100c43a4251875a41ea118c02d0ed1089e01690d4840b0fa41f58c3e83f7119406341ef88ca032a06ec02d01b9) (q (ReplayFast.packedGroup 6 0xb62146c2ef0442109410f428985120a3445045a78bb6169a2d7c2390092169e10f821d0362307c13b856080672aa4019440187d222d202ac05b00aa1244200436982760da409f431b89ca25ac1dc4085941615345968325010a04fa189c21f043a0c6c18985a68b5b115c571835a8b5343dc3e6897107b916762ec854b0b3a12c22d3c253030d1696346859f8dd60b822cec5d90a96010c257458d895a14dc06c4585957a010c069456b81e60a8c44c803e891b19ec8a980a509c10dde13c8cbc86e30ddc246433b85e2061a18cc3190e3e0dc4152414f8ad60cec0a740ed84f203b22a1c5f30cde150a2c1c42f1ac10f561eb83d5079d0d0e1a181868aa316542a840298052063a294c2ff030d13d618e818681ff0a1430c848e81f7019419740f981f2290c07d8b1881f303fc07c8a4686d30da40ba448d8b4605c2041c48d01050c06294830109e915be33a84fd0961158619e8367030d078e5ac85ef13e6078c2814549a0fe153c19288568a73120c20444e98a6a22ba1ccc4d30731135e243809689ab1c2c17144979ef213bc7bb44798a6a0f7223bc2d920de0de420983dc88bb14d41ef44539a56065a218c7dd1fe2401c2638f2080a71614237805282430be4090442586da00fa205c5970b3a2af2203d0650e0604421ecc2d718e90f2e1fa83d2878b19bc1dec4d3038507161d781c483df17a41e9844d03dd0ed6298832e87530fa41da41c3875212b2014c0290385032601480c8875300a484843a380523032021c02900850e7e0148b6a873300a488843918052430a052c0290149038601480e0871300a4386432d8052356a176c02911590b5e0148c36851f00a4402428b80521352134c02912b90906014824084cf00a464c424580520912130c02911ad094601489a6848700a4624422d80522eba109c029187108460148bac840b00a462d41fb80522cfa01fc029007d07be014883883db00a429c40d9805203620f1c029168d067e01485d0830f00a41d4418380ca00020c0c281091d03a644180e91801020e04184d68073006c01c826b0bd6293c89186310c3e14cc2fc85210d2e0bec27a416184860a1401c409b8776023684082e080f703b42748b6080cf0eac2f989d4808f17dc3af402985da0cb42de85c50052019c2ab807b0b96141c0238abd060611dc68a8d0f19f6340429885a880cf01ec68780670306061c0f685bd072201ec01484310b96141c196839f030234542d7816101362e8416b808c82c301ec2d7806704c20b12014c07b00ce061c0c1802903da05842d7819f0c0a15220cfc02900f616bc0338183030e07b40b08d0100023c92062c01504a100a6033802900321144062402980f60cb40b08d0f19f613e41628459005101ce1d58072805300a464041618052026a03dc07b0422019c049c3ab011317bc665407b811218d42de85c50aaa0cb468084f100f60b1422a8457140101ee68a86271a0216f42e2855502c2024c03d81fb19f6085c00180631a4231620b0c32d09da11540a5c5351aad0226044867700ce0eac2de839f030e060c1cc85cf01ee052c0698abd09a613940b0819f0bf21b1415082bf0c06006c0f1907b08d6026c27682c508be31ba0f1c06700360e7c1d182130091067e033818587562e620b0c06702a70eac0a8c5fd1731052e03385bd0b8a155c22080890b7a17142ab814b0cee182403385cf07460a642e48399079e134c1e690a48297019c00a85bd0b8a155c07b8251092d024e67d8065190102262f78066810300141e5407b8b7a061c0c085cf03dd019e176806680d3004c040406780ce052c049843300d234141f4826680d3052c049806900ce10cc0c3818501120e2403d81ff08f2017203dc14b012601ec36740898296019c0cf815280d3179404485bd030e06042e7846b17420cb42e585bd073e0e440148d1508d20542033c0890296024c219832d0b9616f41cf818703020e440348067013613b422a8029174234542348a951a0a17940a8c2990a0e343c16b85af011b1cdc2d640678126052c03d806707b22994690408982a201a40468ca503c60544034808d185a052c2e285cf0126114c145808908660cb408a8cc319dd05462e280890296078c2e7809308a6019c03d84331a420f140b08c2481130bb40f18093029601ec2e285cf08a6117403385cb073e061c0c183a30c0634841168151040a442c607840b042a170c6bc84e3080e0222102c02915a60e8c1c88583040a17ec12e41518b8a173c0498453030e060c301814b00f611742e585bd0aae09a406984b309c617b40a88cef03c6024c0a58433077620744129067219e30b45c88cf284d333ec0a5809308660e7c1cc83a30722345465288cb0a621692116c6711a11078e2e785c50126114c1ec814a82a7052c1348092811b024c2e585bd030e06040c185cf0b8a114c0f18153000a0232107c4e51579024e049814a818b061c0c1808e8127031404985bd0b9e10b4014846a829313c41624093830e060c0a48093029203141cf818103060e641d18391041e2cc4116856e841f06040c18b31051d052610780c5029210d467d818103062cc42cf828e841f01a403185a719f505260628029018a000442181490b1a33ec296862908490526033818103062cb41928b31044604e405982391a4a083c1de8c3a827b17b442e40c5818a) (ReplayFast.packedGroup 6 0x166c7178d3d0f36261421983211cee0dbc2aa842f1ccd1a2e160812f00da17641508589054a0cf40c685d70d161b3408dce750586046c711468b8cfe16ce17d82be8b1313c471741b98372111c71b45698b5218122b1c62b213906e6160806d0bb2077c2b181b90f8a1a2a0dcd06703721bcc83783e911420f722b1c2c108df077c03685d90bde0a9415082a7032a424c170832108dd156e2f78d8e8a171efc65087b488df189c7324411904a20c41f483dd07be185420883b90b1211bc2ad85630a1616ca289c06508b2103a23ac5d703ae07940e980211b1110de03685db00262c4208dc4bd05521f0c1b08ce10f7e076c0ee847510961e5c84986eb0206040431188c10ad20cdc289811b0f521d9c39f872b06de10da450c64d0c1d227641886ce912b17b42f78e608f5b17b46ca413f875e0692043c00506461eb4806854f010e04fa447c02304b207345fa822d062e14420c4c0d301ea225c0c4813e88ff13bc260847e910313bc792487d8bb201b42e5487b888e38fa261c4c307ce0ee243ac629217d1a76160868b95fa0652280c7cb0fae2e42008c01118e904be097844780da176469882d486870a9c345828885f301b42ec85d7026304c415042f386ce0d0a141c2f105ee0992068c5190a01032e1c782828107087404180ca815b01b42ec82f305f20a82055c3f101a102a634e82a0814f029c203811116de1bfc05582e6814f029c41883e1015a02a422340a7a1de27bc0539064882b1b5420a86b490e7117c393486f8592061a433c4570e4d15464d78139028215cc2a848638902218c217486588c6067a254c4cf09f612a2431c445033d0a0e14180de90bb18ac19c436196021f44438418383060d82227c44f07a12146242842c909f158410f48499b0243aa423c62910832c14172483d84620d6a41dc2e70df2427a41cc4ed028e04dc288481f8a6e067a40ac6d30a65203e16081be898b019412784c4826304c4152480987de07843798a8884f309d413c8d38900f0fa41d4897d07bd1ec60f281948a9b1a5405b40a381460c72042c54d0109056e31487b081fb19f40ad40f981f203f205cc2d3017110e621c87a4900b189c8bd43198cf60c622dec0f50b7904ce057813281ff17dc07f469d85ee1a72400c0f322a9148e33585228a87134c2a145d1802a17422d7c5f10b5d08d6006823487b309841ec47fd8bde42920b0c01b02c1071e00981c68ff7004c55147f78bce44722cec0f50b391fd62b88c948fe717ec5ec45a38b4645aa2cdc6cd0b361b22248c5f9080903fe44684510492241407f863e80a3124402891708873006c2fb81250872190a019c3ef03c200cc41447f189e20d4a3bac01b0eea293a017d06f005e0f7a087c2991e7900be83387a1021e00bc0dd47e984f2312a3f2c4bf0735125e24b84f909e240b23f0c4b3065507b60f688848fbf0dd41b387188fb71c742ca87188d4b0d9c01f45bb98fe16ea34ec27d22010c763528d650cda17b4397869d05f60c721a2c2810b910c761a28233030e0c7438c822106ea00fa3eccf8908b23a6a3e3c45f0f83189c29a83e08b2f14542cb473d98120b4c2fe873c8f63115c428885e8b2f099433e8abd151e165c36885f913ed1e362c885070b7e155a2b5c5b1014a2e4a16ac31f078e15ac10f42cd85aa0b340c342b785660adc0c34733888217bc281851f07ad1ab633a84b08d1f0f1c3568b1286fb1a3c1be8b350c4509061f483570e660b72100c187048208040d447878be22e523c2c43518f511e61f784788f0703cc33b831f0b951a8641290cf103a419c0dd819505821a823bac04901fe32423b9c063086a0c123b8cd7f16562c020c0c4f9022a0fbc5f187e6807308241fe8038827b1cbc2f983d3027a060431d43c58be60f12042c3af010a0c94378800f028202f41b98bb68edf3c142778efe8ed714d43f343479fc20fa47f34087868e021a3b4c73d05411d8e2dc85c70a011d8630a8a87105d0c2e031830a8ebf03641e9475d8552205c0ef8d7d11391d66031833883df00640f7475387d22eaa3a8c3e90b011a9633685ed0d491d360ef8ab48e9714844fb8a6b0541165e54585150d95164e00185930b2e03323a3c66d18d91d0e22f81b68e83099439ec13115151c562a085848e1b134c887470b8f660a2c2308b588e0343dc1ad46f787d21f9a37ac6cd0d920dac57041318262075468185608dcf13440cf459f8b3e205a347c4c105521a3a047c08f1496024236ec5d70bba1a8a36ccc0905a60a9428a80b88d9f01b42ec86c587d20c6c41746c388c210b2358c5a10d5b030c63040818be6134c33783cf0102448a1dac62b07691a9e3158459076902ee24380ba8d430a9c54046978166379a331c5fd191d19862c885568cbb0fa423c417985a605e232ac0f70051192e10181ac815f0b240574637856200fa30cc065046105962cb86190aaa156406181648c6b01943148bce8c33165c50746098cf6173a302c62705b9038619e80e08c0717ac1c4910c835f0d940d881af05e208422e8c5f71545148e2fc90fe88ff11fc24d40e987fa0054074886082b7056c2918ab90255173e19085cb85460a3415245c595a6459c5bc8a9c8b8719d425784ad0a6e13ec0cf45bd8a96110c21d843f099a067c09d84258b4220aa09dc14102760d0461540bb81763132177c6d51556)))) (q (q (ReplayFast.packedGroup 6 0x14a44dc7b71c691eb6272845c87f70fec3d64895a0f63a7a319c45f0c65222622b877290ff33d40a0487d9d5a11647e4487b8cea12bc02186ac90d70fbc8738b228c2f185c2a6486985f22e62432c4bd0b49213e21b87fa906f1b1c87186d0869f2d642f780c3170e053a11dc34f04750b1e2ba82c7030d20ce0048608873f190c1cf86408b8719d42e18541095d1d7e2428b58873f17945bc40d98be6134c44480d9079d025600c8094869b17bc3fe89f3069a18fa047c4d10ebe0e7c367808f090e10b21cfc4cd09a20e7c55e475f8a96167455e875f10d5096e1e883d70906096a410c46110c918ee31f863b069b0d34388481f93c22d6240dc6cf085d205e33e84f68a3f147c28c8a8e87a7001403683d28b0714dc2c1842a8f1708e421c451b833e146c290878a842319f4108471f8cfa03dc2e546e78a3e136a367c4cd0d1912ae25884ab0cde31f22bdc3210e3d04ee22180f502750e8e00183a28a87145c37344a781ea1b3a108c0f70422172a109c06d094d0846141830d062e084410943f78456061a02bc015003e0fdc0738056889f17cc33790d90af615c42a14409833e1fe422785e90811113e00c84d1089d1fe626887f88edb229c3b691648fdb1c7433487168f7f0bec41b47ad87ee067a3d4c00500da448a095cab90256048a297c52f079d049e22583f7002a049a01bc03702e11e6e2a585848ecf006c2d7474f865620cc274473f89e60aa42608c1510e11cb616085b08e5708e43d2434989a60c72144cccd0b620d2414446d9a2ca435c43846cf8a960e4235cc4bf1e310cf6152833d05411a362a0881e8d17111421e819e8c970b0c42c88bb0d71181e0308e1a876f02341db4529898e026a0f8c64b030d05660f881f3030d053e220873313e60f5c303870b09b905360ac814d029d09f613e85288d0b0c5c0c346479a8a20cc663458d81ee0a3a232c4ef0f25096e03685d90c22119412d858d095d184603685d917d9096e5e2851f033d00fe12a825b007e213a205c40b21c118360328e0e81cb061c12880e48b13077c23440e5803e039406f457f89f20d4a2bac2530ab70c340c344eb897a226c3df44bb8bb6175c2ec8acd006b00d42238e34896f15d4417446fa19e43bc23744a1903a209483390cf08df01b42ec81df0d3a0e82234c2e105ca424c20cd0ef032a06ec15382c104c910463968196866318ac17240ed864221f201ac0b9006a39bc0979071097a179471781b709e21e6c22a832b06962c7c7334035817200d4076833115f638ac278841105a617bc731441180da176417c82a100420a9c2ad83ed8f62058e0b18828866302e42f683311ce238c47128d46866303b405c803500da17641988c6b18ce39cc16982f9054200841538d930f62424c867841105c10cc61f48601097a35dc03685d91c660b4c17c82a100420a9c19840ed817200d4076889515f61b54277817b1c56156c01082f905821ed445390bb2106418a0e8c01518e903b605c80350bda0fa40768a851c5a1b541f48d7709f21f9c0bd882d1b26206401083ed0d6d03b61f48e7109de38c43b087f106aa3c7421984190a5a10bc73440b9806a01b42ec85d7017207442f68469025e39e41f48e3109f20c6c3b089ed0f9621fc21984b3095a12bc2c885070b8e03bc28c846f03ae07943d680ed152d11be03685d9032a064c30782a70446197c15187f50c8111a605c8469088e390a234c5e503a200d4234846f1c5d0c6e03685d921ee1f3418d83de88df0fa423790f70f9a0f7c23ac3b909ca15fa237c3e90daa21fc45382dd0c22182c0f28d8b00420be416086450d6911a62f2887b03a200d436a84f907d220bc4f68827105a131c37488190c221ed4160847487db0b0417c41d1817200d444a8e2b0bde398c2f28e5f09f21b540bd8d8f00420be416087b5114e43dc3f383e3113e1bac374881b082e01b42ec85d707da075c0e88469102e12cc25684af0b22141c2e380ef01db017450680ec88d30aa470f43ed8bca17bc72f8647140905ee0f2817a8373008439e40b9806a01b42ec82d31812055c15281b904da15bc2d880b8866338bc6918d8a817300d42f685d900da0b4c15285d71a6211a437a80b905f6185c0c38253028509b625082298a2a08920dcc0350bca176403684af0bda01b42ec86d8806b00d40dc85ef0bda39541148e511c9e0fa472a85d90bae3874263875305522074410845320de1bf4111916d0d1a395c369882f09ca2a3c3638c7d043a15ac61342299c9e0fa425e8abb1c51046e1868b41030d00d60dc811b07421f5c87b87cd006a1b3c0dc811b07421f3c84981df112a2c048314035823606e42c48afb0372046c1d087d7217600d46638e2a806b06e408d83a120ce0b6444a874d0f9e1ba43eb90f703be1a1430680350c8e0f8201ac11b03722adc1d087cf0dd2077c3a688950d0a1834136874f0c220fbc1f684b709760cc4275846f04521fb44348035183516261d087cf0dd2424c3eb87cd21de077c2f683e9032a0ee430786110e9e1a14639841105c906e62f2887a823706e4729806d05821764150812f0bae179408d8589151e27dc366868a8b1317942c4868b9cea0b0c71745898bca01b416085d9054219fc05b82a50bae16c437a411b8bca17bc72f806d0582176415082a5025e19fc2eb8e6f097a162434580b70236) (ReplayFast.packedGroup 6 0x44c7e38fc3009a2a3c25980e71f6e3c3c154812d1f8a2d9c3d8412d902e3f0a073cfc3009a2a3c25980e682273f0c0268a8f0966434c1d790ed1f6e3d6427c89ed07d23f142fd8f4c81cf0fac02bc9ed09f23d6202acf9d1f923eac0268fc3151e12cc02b8fc700aa228c7e240559f3a3f247d580571f8e3f0c0268a8f0cfa434c02a80e71f6e133400a83fd1e1e0aa408981d7041a2ad416089fd04c9044e7e480551f863d6409582c309f2016e02d80a71151039e7d58fc900ae0ec40268fc3157a2a3c63e856b14c5015e7e1804d151e12cc86990ed1f6e015c06dcfc503be0fa435083b880af3f0c02a88b500ae075c106820b156a0a9c132889706ca156a02bc055116a434c7e1804d21da3edc54784cf09663d6409584f913da029c1f18ea500ba039c0f687fe80ab37340ee88b503761f5c3e787cd212601347e18a8f09662f7c7db84d307f501367e184e500ae04b40dc804d0bfa13ec7ac81731f8a036c6e6801303ea00842e880551f6e044c5f1882e81b705cc7e28f59025a139441486f91059013606d8fc7009a0d0c7e2404d83720a247db801b0bee036c02b85fb03ee14341358c0b0f7e18741408057009a0b3c43740db8372015c06d801303ea012206dcdcd1f9204b406d8f591e1e06047e241b980ae13947e183af1f3a05cc7e284170bfa06e47db831907da373400a821316210c661538c08837306e47e381731f8a139423d41b9882e015c0dc80671f6d06e67e184170cea05cc7e28f9d00ae13941f4882f104e42041dc84b3063206e46e643198bda0c6220bc1731f8a12dc7e3834389ca04b47e487b5113e1bac20b8fc30686013225bc2891f6e05cc7e28f9d09ca3f0c33784d30be60c646e68399802a0ef218cc17b0fde0fb2144cfc902e63f1409684e5051212dc7e3428989ca05cc7e283e91f8627b425980d3063a1e320e7c601215d04b6160804c81d3230c4f18194809b015c2728fc30cfa03dc1328a8b054e0134057818f1f8e3c3c0748fc5025a3edc2fb801b038612cc0b18dcd1052209c3cb909f1eb1058e0fa802115621a940e6412d89ca0fa43ce875281d3073c3528aae809b3f0c13282a701ee015c27283af1f3a058c7db812d009a3f141f687e31b9901367e1826501ee19f407485fb0bd237343b48003009a070a096ca8b0cfa0e642f984d30e7a13dc09641639f3a3f0c13282a700ae13940b18fc702e63f141f68dcd00421cf47e486d5064e16c20b9cfc30cfa015c30085fb06323f0a0b1cfc304ca0a9c545805709ca036c7e283ed1b9a008417c873d1f8a0fa47e1867d0cd204b42598b2f0d320ee438b87cd229a0b72096c67d01a643642c885712231036e02b85fb0bcd015e0b1812d1f8a3eac2728fc30cfa03dc0b98fc909f613f47ac80db1f3a0a243968fb70bee070c787812b0a8600cc6e68057014e3a92396cfc3051219547e3847b87d220bc413908117563c3a06dcfc309ca3eac0968fc502c6077c8c483a101b63edc3e783ef2126373400a83bd07f73f1c1f8cb011e1d0ef61d78399153d05ce7e180f70cfa05cc7ce82890caa3f1c25b87b51f6e227c2fb86eb038606bc25988228513004c00d8dcd1f6e0fc40f080da82e73f0c07b867d03be46241d080db1f6e1f541f788191b9a1ed400a8fc70be60ef20b1c12d1f8a3eac2728fc30582434c33e8265067a2a2c1448fb702c617dc00d82b103863c3c26884cd08f63f2427e8f59025600cc6e683fb02e61a12019c115006511ee45a8faa82c713947d5812d1f8a0b047e190d304ca0a247db83af1f3a077c0b18fc71e1e2c043e2906f20ce20a456e8dcd0df63a920b1cfc304ca0a9c33e85f309a6070c00a819502c63732144c2a7105e209c849908120d23e740c78fc70ea63c3a096cfab08f63edc41a85e9025a13947e1867d01ee3c3c39685f90512006c0d781c3054e12cc41a84e5007237347ac802fa13e00bc3cc42899f923f0c1bd8fcb05122e4a41acfc30cfa1df445c472d9f86128e33e883488f73eac25184e51f861cb423d85f911623f222b2d06f20ce0f7c2b281ba8e5b3f0c07b812d1f8e13941d78f0f098e27b439683eb1f9637343e3801320f63a9223dcfc30cfa17ac23d44a39f563e7425185f91f9213947e188b1025a3f242728fc3058209943df872d1f96453439b845d05b211a41f1878f03ae06d467b86588e5b1cb47e148a9803e3a92109c3af042515ee1bd81c51f95128e7e1867d0c020c661d790af0bc504b62f385f91f9213944548b2f1f86128c33788b906f63f2c18c812d0af522e67e488b585863d62454cfc311520b04458c37b0ad63f2a454c0d30a5a2a2c18183070b6316c47e545e78bce22a47e148ad83ae461a454c66f08f51ade8c286b6914b006c07b8a8f035e12cc26682a70b3e45340f6844b0ee9228e3ae8f0e86873f248a6834317251be637f86f8914319f41d780b48ed319f43b4483b98fa298a3ffc37b1f951be68b28f0e809b12cc0138fc71e1e0a9c7e183af21a63e747ac909f10761be43e4800f0c46008c1118ea500c238ec65682bf009a0e743ff41af84ca06bc44b485d875a0692273c62905c642d427388711e11139e2788f52893b10342f68fa31f4e18ac24e8f9f03d20d7a24ec62b0cba0b743e682d920de01b42ec8807082621721d4c2dd0f9a0b8c85a84bd065612741d4865d09ce)) (q (ReplayFast.packedGroup 6 0x37340c281f71f8a0fbc16e90f71a8a3d620c2c02f0052013c01c80550bfa17446e6801b0bee011c0e982231eb2008c2788ea5102210cc14382371c75019e014804f00ce015602a8fc880af0fbc2744055805e00e4027801b09de17dc3a7404f9f6e00bc0278fc705c642d484d8f58809f00e402780290bfa17d43fd8056809f00bc7e4803909de013c1a98fc4809f00a40178aa100aa373201cc02f00723f1c17190b51eb2420c78740398052013c033803883030eac4f440d18bfa1b24366859b184e07543b180d1074505de00a8180809f05dc7e3802f009e3f220bbc02f1f9200e42f984ef02ee3f1416e90f71052373400a874e830313bc3a7417782ee00e20bfd12d105905de01485fb02ed05f63b68bd082f717cc1d589ea82ef0eac7a640399f3a3edc01c8029005e05dc0eb817b1f8e12f45678fc503fe37343b88f0e826319dc169813082f717b4335817703ae05ec7e283e905ca0b8457c90cf0dd212cc836819482f705dc0eb802903fe37341f582e515f2433c2598195054e1fda0bbc02f1eb205dc7e384f1070905de7ac817b02ee3f120bdc7f1005d05de01485fd1eb200bc27885ed0dbe18840b6c3e308b900e67ce802f1f9200e47e3804f85c642d45298f0e807300e47e5816d009e37320b9c2b70141013e01781731f8a013c5674173805200bc44182c109de0dea0b6c0391f9600bc277860521ee1faa01cc02f063a00ce259839a805300a43b380331f8e3eac7ce80391f8a077c0178f591e1e0d843dc82a902122ad2019c02f1eb2012c01983e30a6a3512019c04b1eb200bc01480330be613c400a87e1224500ce7ac80391f8a37347d5802f1e1e13c40194039807200a4096c5e90bf20612089c3ab034900e609681131f9200a47d5802f1eb213cc1618f0f00723f140b6817f1f8d05b62fb801505721ca460981d702fa264c0bb87d709661e9a096cf9d005e3f247d5812d1f8a077c7ac84f305862eec3de804b1f8d05361b08f0e827f2fc4457412d822600bc7e48fab0052218425984ef227a2bdc42690f11eb20b0c4e98b888227044c3b3802882273eac6e68fc9005e3e740ee8f0f0226046c7e38fab03ba42c40258110823713041548b0106c22ad43e486af1839044e27982c322ca1c0c4c941118f7a0b9416090cf023a2a02053c03f0441016e13483170235014e277817a80533eac02d80531f6e00bc7878111002602cc24a80291f8e137c08980a71eb1044e01780b30cee12fc16081bf054a0ac40898fc51a923d62089c06904121a94089892b036a245a088c02f1f6e3e7409f8fc7097a3c3c1548b5d1f8a17e408884f11eb1044601784bd05522d747e2812d08e1029e01784bd213613c405381b7109a3a9422a87a120ce007c58a8110827f19fc0178f0f097e04fc1608f591a9213c47e287650bf21b7c2b2884d198d04fe0178f0f097e19ac33f80b3037e0a941538b5d1f8a1d942fc86df0d9a1b24272836b056e082c32d8620825b0f8c09640539f92016c7db802f022a3f1c029813f171a3f1209fc02f1f8e12f47e481e71e1e0a9c2778a5308fe0e6c3e1884b0f2e1bac08188c100de189c0a64053822a3f1c7e48f9d00a600bc7db8f9d1f8a3eac25e88a280a73edc08a8fc71f923c3c0178a8507ce13bc30084bd19f233f43e1839b15ee42bc219837d0c4e014a096c601005e0aa41b084eb03ae42bc8c241159f923edc0178f0f097e012c1cd40fd9af63d6202dcfb700af3d646e6802f19b6013c017405589de0fac406804f897e3c3a026c3eb1509012e338802f092a453419080a2805f01540268fc3005e004c02b819b01ce0b4402585f7035e0ad40e3818680973c3c02b8fc3009a039c16880550336013c7e2802f002619547e38a8f157a15b48698fb718fa138c3a98a630a3e2074188906f030e27c40258ea480af013c7e280551f8600bc00986551f8e01347e480570bee229202bcfc91eb213e47e1804f1f8a013454784b302da3eda027c0551f8600bc0098655009a2a3c55e856d21a62a842f582091f563d6407e803918fa31dc27180570a360ffc0278fc880af0b0c27c84e307fe016a017cfc3009a2a3c55e8dcd005e039c02b8f5905823eac08a8fc5110e1f5c3aa87ab1e1d04560178fc300aa19f41d781138bd6068a017cdcd009a3f0c547867d21a601547e4802f1f8a1d2c1f781131f8e1b540968fab015e04fc2eb88a51e1e27ec2028a5b022a3d6209fcdcd1f8a0fbc7e1804d151e19f41d78f5909f22ec420283c30bc504b66e683ef116a11b2089c67d01b70ae453f402f9f8619f402a86031f8601542f58f0f1f9237340268a8f09663eac45a80db1f8e044c7db801b005d044e1f58d7f0226068440e86530db500be0d78f59054e13e40174113811a35fa06dc8b51b9a434c0268fc321da3c3c7db83eb1eb213e43f3877f22c9015602a8f9d009a3f0c5478abd00ae3eac06d8fc701ce0b040898fc503be0e843e7909307e1044e7e180550cea044c3be8fb6822701542fc8fc3009a036c5478abd076231f40e28a6281cf2af42cb8a8a81b73f0c02a90d3009a2a3c55e80571f5612cc7ce90ed1f6e04fc06d405785a609b4545405580aa3f247ce8fc3075e434c0738dcd00ae1f8c7db40579f923f0c0268a8f0966044c7e283e900ad044e7e480e71b9a3f0c2fd888305823d6427c857a81cf) (q (ReplayFast.packedGroup 6 0x3c2a08dc02f02363e64027826b032a372400a81d51f623ebc7d980291f6a18ac33e80f71e160aa42cf84b30bde070a0eac1d51f6506567d981951f6207562f981d4832b00a47d78fb50662433c0f28b011e15046e0178fb3009e00a408d8fad108a06747da411b805e046c0ca41d580523ed431582dd21ee02041f181d4832b3ecc7da802902ef18ac16e90f710ce3d5208dc269009d00be014827302363f7c3158fa5009e05ec7ed802f1fae077c185402f805218ac1a58fd102ee14c431581dd109244cc17282e3005e433c40982c1032a0a9c14e8303055e1c221a5cf1705520d0c6ea83fd10c212cc17285a5219e1b4c1bf8194868703dc33e828682ef375443084b316c905b61ac913e823709cc0b68343009e00a40bb817b023618ac19882e3219e43bc85a834b03be264c1b5434b9e26294c7ea411b9fb2077c08d417782da0d0c139804f00520d2c1c181770c5614c41f683e71ba50fb610d886082ef17a40148dd71fba218427784b31e3205dc23f841d15ed0e0e0ce838287cf0d446d8438383ba046e7ee811b1e3105de0bb8dd682db0d0c027827302da0d2c01483191fa63f347e7833103be0e0a1e1c01505ba0eac83d83a38c323aa21b5cf5d1ebe361c77b434b82f6013a0c8c0f706210206269808113b60f3c2c8819082db00a41a5862b02da128c19890cf1f9e0b7484382d920de17a41d5886721520dac6e780150f3e41ec753436b83ba0daa0b6c34b005218ac2f483ab0ce205b41d18dcf002a0b6416e906f210e1e7c753907b10ce42a21d1c62b050e00bc16190a882db19c4014862b0bd203dc269870d21da16442728557169205b41e74383a19e0dae5808f108697128c7e9434384e6013c0148fa7068614c4315817b1f460d447844343809e3e7c18cc67d00e50c4626990ed0e1a113c330430b85ca433c5808f16814b19ec2f180a500710a266e8828785ca433c0ee869d005d09ce027826d8cf601ca135c67900e509a62f48b06809f00a4044804f1f7e3f04315826b009e3ea40448fc1005218ac7cd8fb904d23eec0ef83310f7a433c160811d04c909a60de8fb8809f00a40278269027d09ae277916305b909a6044804f0052089e0ce8212843712cc1b742139e32083e25f81148417125401481e91f4e18ac17190b50f763c220e7c62b06bd013e044804f1f4a073c7e8420987d211dc1ab41f5875e068c3db8e42839f00a47ef862b1f6606f42c48fd6809f0224014804f1f6a18ac0e78faf05b241bc1f481d58fce3d520e7c04f037a3eb205ac3af0f6e068c71b404f811200a402782c1016a3f4c315833121de075205ac089005202d40de82c1005207d43158fd9039e1f5c1f48b8083eb00a407b82c105b2419c1d7867d0346178c25d889115a507b63db8ea881d3034c3c68a8e816b06f47d083e90b59013e044802903da013c7cf8fcd1fa6077c19890ef13263d6a027c1f50052013c3158fd907d2077c1d782650cfa0a9c05a80e91fb9013e17290cf05b2419c1d780f70cfa178c0d180b915a6092c027906483ff0e846e841f580523e841d7867d093a178a0f6c089005206f47e9862b05b241bc4338f5a83ab4194125845715a61dcc71e41bd875e06f20e7c3a11fb1013e161804f1eb906ee296820e837306e4160867b06420a8c153874c837302cc7ea84bd058219ec190818505461d6c15384bb086a0eec573881d0446419c448821a811302240c280890bb2029603680a4834710d4185899b164d0616884867b0149059e25e8114814b0c8405282a2829b0c747ed413f822a12fc78b411587060d2c113841f171d032627780c881fb13bc1c340c99ada0b62044c039001a175202acea91c7e1edc6e8405383be1ef2027c16704c9012e8348f128073175403690c8805f07743de4029805e00a401c804b009e175c2fd85fd1f8a3f24277914d158208e45818b731b9a1cbc1f788291f8e04fc41381d72102011c1398fb6809f012c01480c9009e014c01480c9009e3d64017804b0ce6180c7e28d491e1d014e7db83ab0bee332a027c04b009e3edc1d585f72191013e0178fc9009e01547e2404f809600a40178aa1071221b46e680fd1f8d012e01c802900a6013c02581c921f64532027c039229a00a4049804e809702247e28fc900963f1c7ce802f1eb21cfc7874089829a013a029c04f075600a406480891f923e740c28fc500963f1c01780c9022a177427786d500a63734014802f111e0c8475282a508be436c2608af6822b012c7e381851f8a3f2436a8f9d005200bc27780531b9a008408a4185809e00a42fd814d908a032208ac1d303ae0532064d14d0071013e0148fb7009e03247e3818505a604520c2cfb7005e03247e384bd1f8a351c7ac4115805e00a444180fd1b990326027802905a6013c01485fd0192002c4f440c9809e00a42fe80c910d1013e0178fb700523f2402782c1022a3f1c25e84ef150a013489e850b07c637344268fc503fe073c87885fb0d6d019e259831c809f3edc014802f009e012c7e38a85009a0fa46e681ff1f89015627780548097012c01c404f805200bc0278fc7150a01341f48dcd11063f12027c02f09de013c7e280558ea23c3a027c0290bf6074c0058f4c807300a4027803900aa17f42e88dcd005e019c7e3818505823d6427886d91e1d06160178029009e00e402a85fd0ba2) (ReplayFast.packedGroup 6 0x173c59982c30f21033e01785f90bf600a42b580cf1f6605dc7da40cf83a600bc2b581b50052342c2fc85df01ee033c1a183791baa019409a41b58052342c2fc85dd01ee033c7df82871baa03dc2ee82dd03ea186475640cf8052115c685837900ca018c07b85df0bba0b8c16e82df050e11a440c90f70ef204240eb83dd019e1cdc1f181b50cae1ad432f881483ab093c06740a780b6029c44b41d38ad600bc2fc80291f4e3e9430290f710ce3d4a0e2cdd50c3204d600a907b1d59039e0318e38806b14d46b3402f805e00d40e281fb03aa039c068c3ab05a6034401082f902a10346169867703fe0024036813503a6034417f821483ff0b4c33b81bf054a02e417d831703fb15d4116814283f700d401781c502a717a40a941ed83da3e920fcceaf033a3a9a0e2c0e7005e00a40ea8157038907b67d3819d1f3d075618c8034838b068c7568fdf1ec23f440dec4f10f8d068e685814d85b241bc22b885f0e4e13bc7ad40fb89f20cd2074d0f7210e1e7a073c26d006902260118692806b00d4044802f00522e5c0c18ea2806b00d407380b3011200bc33b82d3001606fc19e80b90bda16ca005c13100160542073c089006a02cc074802e811300d424a802901ce03ec7df84ef011201dc7e0849f0c5642d417140fb805200bc0a682271fbe18ac298815700523ab443e80fa82af008c12c8567067e2e940fd414d805e00a40ab8629005205347eb833900ca07f4756414d9a2234343778acf075212cc0a64181816618220abc62909de0e6c1c2835909660c747af40e7806a00bc0148f9b1f4a039c0ce8fa681cf07142778b9b09363e8442681fd20de119474f4039897e39ea01ac02f005200d401c8fb91f3e039c7e683e90a262e5c75340e781ce00a47e98b971d4e01942b140e78ce6442c0058bc104e225840c382cd195d02de07b8156807300e401a8181075e00bc1698c0901ee039c05c908f016d055e1698157151602e418b86e1030e15d40fc8142807300bc01a83af05a600e20c0c1b90069046e1d78ccb00da03a616985d4806b00a408d80351f723f347e886290afe3d6a01ac11b0ad600d47d28fbf1fae00a47ef862b159e12cc07440358ad600a401a8fc10c560b7487b8194806b00a4017811b0ad606f41d7867d01ee03a425985e303aa07b431581a315f2060401a86d7080107567ec862b03a907b66318f6283ab0ebc7ae84f913da0b7420081a321ee38fc3c981ec837b3e6c7d3862b1f420b7487b86f71ea50606010840106360b7208dc02f0052046c0de8fd11f7206047e9419590ce3d5a0c0c62b05ba43dc22b83290ee6359c12587f315a6363208dc5e50cf608d408d410b8c320b7205ac53510cd012e160837a805f00a4017804b03aa02d40858fb503023ec4298862b0329042e05a804b005e042c7d640b58052012c0ea8fb51f3200bc0ff80b51f5218ac1048ace816b3ea40148fb50c563eb433a82131f620fa456782d9098e41bc86383c9016a3a82109c3af13d107fe025802903aa07fc7da83f31ea9082e22b83b4841312fc78541ff80963ebc01781b91f590756017867300e607fc025802f1f5202cc0ea41ff809615ac7d640b587d20b641708acf016a1bcc8498b771b91037624a80291f4e07a422b836f01ba16b4259843310f104467ec853108ae0ccc06e84b30221073e2738fa2830b19d42df85b70aae12a20bdc595106d059e1e18028809700bc025867700e5044621983cf07c611da085c67500e5042675781851bad02e633b86f50549012e104817b017212542ac802f0052012c7cd80771f823eec31582e3216a0b6483386771eae0e8456582c10212042c27286d10d9a0dc45468a30809700bc10480b902f600a4025811102ce18ac1394111892a00a47d381e9039e3e8a025c209017202cc017867702f600a410582130c5614c414382e105b20b8c16e909320ce42d43dd804b037e447c16082cb05a2044430c81ff03be3aa418680e480970a9c025421381663f640ef83e90d421ae41dc420982f602e424a802f0052082403b8fc10c5609a41098fbc84d309a47e0421386a23c32104c17b017200bc014821302ce00a4298862b05ba42ec3dd82088427084c134c62b05ba0b7c85d90f906de2b2c25984e5148a148c39087350e0908261af8f1482cf059c7ee411d80ca1a9a05cc0b9005e05ec7cd82091f76077c0148fc10c563ee407b82e50f7a433c160811d037d08260dc8fb88377115c32e41858f6e39120b7c1bb084d02e60bd802f005205bc05c8fd31f9a18ac10440b982f600bc01483af0cea178c1348029030a18ac05c41859fb211bc0c240b980da19d41d7828708d20b740d181df01723744157c7b7074509a624e8fa082df05bc0dcc3af061105ee017817b037209a4157830b9f1e3eea157c5e5228a046a135c04f05b1075633985ce837309ac0bd8269005206e418e84b303a909ce05982e305c242d4849827303be41a43de82a7101d09ce7ea909b1eb906e605981b90ba909ae0bd85e50166046a134cf9b038a075608a8028838b12cc25e831d1f4505ee014817b0ad63ee47cf8fcd07d22c1458b8831104a08c41ee84130c290616250889c82f700a40e28fb902df1794314845705b21dcc0278b851c79046e0c285d4809f1e3c25a402f8052013c017811b1f5a09cc7da816f0c5605ec7d8819586a2))))) (q (q (q (ReplayFast.packedGroup 6 0xdba22dc2d71a5d0d9615c889701ee063c1b2837e889f197c32c443fa2620b9a21dc2b3054105f6161817c88630b0c1bd44278c52456a20fc6290c4e40a220ec6272041105e7b183071ec1105616b828e84c701841314413802619521bfc0af06fd0ff636a832687e31c7c1f8858487f70c0c38f43f1860614b418343ed8c4e42721f3cabd10762a3a1e9c23902090f2600985ae850b006c11c877500924574142848a877302341dc43c385aa04d21d1c40d07450ed60318e10875329e416e43a38c56445a1d0c37b1e510e0e16782c906ff2b040c382b5061a225a1bec31f1626091c67a437989661a221bbc24b189d02160428ea0861716d4185417784a605da05bc5fb016d02062f98080811f0064047434d88820d32065c277019509e61cb827886eb176425c414f8bde053a005c5fd00150dae21d852e86b7095c2ba413b8a9604ea086c437021904c62fe81308697110428e4343887e160a19ec0630c190cc600385a6864b15cc84c4309831a0c22191c4c106f90c6e33e82d5930a0b541b683c686330b044c2430b81ee14ec069857906d1021607a80848613021c051c60901e6028a0e9c1d31c3d0c16031883c82db20c442184570a1205b41ee42ff8c5222220dcc5f903710be61d586fa85b718841f1845285a313bc2788f82859b092c2af426b849e117c13542af89660c74584428993ce19a43a3427384ea09741b9887e84d314d42324085810a259a116c6190fad089e22b84d8842b116c314915083db43dc41441cf89f20b0c5b740e981d20b720e2c3770121059e2f783ce828b17a41e740dd88be093c02740cf86422da2043c08701ee0a3c04340bf9d6e093c22f886b01da3772043c0bf010e084c7cf40bf8426163404383ad0c1243ec6b28f5b00da092c1118aff1f9a05140e28fd0810f04440438167019d021e05f8087019f02fc06782131c69033e10980bf019e42140da4087810e06047cd40cf842602fc24a8e9f1f3638d403081ec817f03740b380be810f03cc04340bf8426033a043c54f20fe0eb40438323017e132a067c0cf03020c2a067c1cf030218247df906109de0b0c06742138a9e403419286f1165a18e42a483750e350826062801500da053a055c1e1015507b600081ed182d07ee16e81f9a17643dc2778b9c83eb0fac2d441ed89660c7421841d38f6e36d20e7c5f900a9071616184f9019f19ec87d80cf049615f20ddd0f7217606520b3c10702cd06d60008855106206562f7844113e62d6429684550ab9059e02a86090bae00140a7413f93e62d64296845521bd03760d980dc822329b42248a9d0eb62b4c11f8713073d037633d80dc81db00540f140dd8642359487d827504ba0e2c1c68ba50fbe0a7c39782be819f0c846b290fb0c721d1202ac0ed219500f605180cf005e175c0148629007a115c02a80dd0a6206740b3835b21ee421c85d83dd0842311432e83e3086612cc1e7813e81bb3ed42fe80fd1fbd015601e80290c52028c067802f0bbe175c06e88410c523f6402a80b302223eea02ac62905b20b841059067212601940318b9100a90646031832e81bb033c017802908ae00f431480a30bae3e8432e80dd1f3500f60148629014604d4067802f0bae3e7c7e68fd308ae06447d685fd1fa20b7439b847906520b7c87b90871b9e092c3bc90f90cae197c5698e3d00c61dcc1828fb90866005401e879f0e4207e429387068323211c7e641778bba072412b82b7053d059e7d785fd1fad04fe7d485fd1f7d028e09a802f0052059c051813f0bba18a41908d6521f6088c0bb81c9053e0a9c06b41778c523eb41ac914282cf059c7c780a3805200bc09a83210bba3e7c05181ce82cf04fc09a80cf00523f3484b814d8c520d6209fc177005d04d609a80f70ad600a40178d0b0bfa059c2ef814d05ba162409f81a3036a3ea20a6c0f70ad600a40178d0b02ce177c0dd8f9b05ba068c30c8dc70df63a7a09ac0f7005200bc2b58d0b02ce04d42ef82dd029a04fc7df81a30389053607b8167026a15ac067802f00520b8416f82d90dd620fc837813f032a06440e981a30bba175c16c906f05be20fc17086eb2126177c0a68db11602374a0e9c56b019e064409a8167005e00a40f285dd0bae03dc2ef81d3029b00540e184b30f3e41ec0a641d390ce36fa09ac56b1f4e3e94014862b02ce033c01785dd01ee04d47cc82db08ae06ec7cd81911f4610540d183290582371c1258265067a2fd415f413581ee15ac7d38fa5005218ac0b3802f0bbe17742eb81351f360b7c16e82d9107e43dc4048dc7002a1e7c44a41358c56197416e82d908b243dc3e688091d3e04d444d8dc682cf033c01781ed0bfa3ebc0e98fbb005215ac7ec862b1f42177407b8167051107b606780291fae15ac7ec862b05ba43dc4338f5c83a7033c2b5802f0bbe00a422b8fd90c560b643b9906f1c7e0f7420082dd01ee0aba0dac6191b921bec75041a387de16b20b6c43307c60f4a0a6ce7b21663aaa09fc3e90bba0b7456790f7096612b4272885a826b10d440340cf805e00a42fd85f9019e04d47d980fd1f5904d601785f9019e00a42ee85fb026a053468581a31fbe3f441f9813f227e3efc1f682871ba905362fc8029029a3f44314816d02ed05360a6802882ef17742e7414d8c52053209acf991f4a3e7c0f684ef10be20b485a88190642) (ReplayFast.packedGroup 6 0x182433b85cb081a03342648126819b19dc00582d30bfa06fc37a82a70da61a54432814b1ed902fe04c8609017e189c2118f70817f182422f80bf05aa0f1c338824b019a052c7b740cd89de0e145339014817f026419c8bc906d10276044809d017e3aec3c18e9e817f182475e862709de0e1475c867105aa3a7a04ec40d00fa049c264807d0c12022404e845508c602fc3138f71202e3fb427881b7058612fc1d040bf88aa18240788fa50c1213bc57b83e1097e20b485a8ef9019a02fc79440f185aa1a3c338852d06be03c204ec07d0c12022421684ed086614b404e867118f603c204ec6090b960b54181824d1f4a02747d3424d9ee23c047b740f19eda404c80a80bf1fd101f61158023049a096441c821d078e0cfc06f846104fe01f4078825f030d108e5e481491c990da68428e34863329b411f844915a61fa45df422d886a108a0e7c48300b9032680180c9202d05fe07584ec811302240bf80f31f3505fe07980b183c600f2044c0891fe202c47f786091ff20fcc7b340b181123fc43048ff91ece13c40bf80b10f8e3aca0bfcfe1017e3fdc3c18f9a817f0b0c0fc88a706d102c612c83c71f35022630480b1017e3fec7b580891d6e05fc7f28293201200f433b8985058208b4851417f81120e4c0ff8f6b1ff6115c80590090a0a13e439b8bdb007a0c7c2a840899ed63fec01e900b08ae02247f2815f0f0640220afc4f9058605fc3934089972e02248048e4b09f2139a05fc0b12016189c206815f039e3adc18c80bf1fca17a4149829920110c660ff8eb708be402c80484b704960f1c7cf41cf82be1034058900b0c4e073c05f8fe50bd20a64804826b89f210c20e7c1a704b228342fd83c708e1057e7b580b189ee109c28684f10a3a02c433b815f04d60fcc7f68ebd007a0c644c0415f89ee1434058867709e20be40af83f310be378441686ff007a261416091651e51057e05886770a3a1df409340b18a3a13dc286847f01620be4215852308ae0fcc86f8fed007a14b40e7815f1625148e801817d9fc605f478f451d89ee143428e8b970cee0b4c274898503d22e2a28ec50d09ee1474058c50508fe13c40a6839309d202c4801852d03d21cdc58985a317b5147612c83c70079143627b850d0a3719dc28bc2d5007909ae093826b1fc5143626c84f789ee10341d5850d0a2e049c2f485aa8a2f07fc286c13f1edd142e33882d489ef2d6422a84f71715071600c8451111a08fc0e28ad284d717e42f4826b1d6914265ac87b30a070d343af846a87170e2c1cb825d067d13de29689f2816b18a405a44e988ae43a223fd01707e64002162c4ff058a115c75a40b1816211fa26cc4d91ed5139e03182c489b33dbc7b8819d1ed111fe23f8eb489a30fa425c44cf800242b225dc3eb09730b6483783df12fa0ee2144c679110a12bc14487ed0aee344a25bc4f914cd12d601184b1200213e43f58353105a3ff440c84b48963008c39e4043808612c225acbd10bf60b043a04131804204c215bc2b7150112a622b87011acd10ae6ee842b1bc1033678d8feb097e44f201bc0030b2600dc06644a387ea150a0bec4f902f9128633a832f15060b1223fc19d1d7900ae2fd802a880f057c203442b9bb606746ef414988be01840a4436989de2f420eac45f03a90c3e1838fa683ff17f40ff430b88be27920f1c00503c50a0640f8281072e1c441a54189a0de42d40ca40d988820d0c06c415d81ee152c0e8808f01a62af40c4830b0b7a0c3c0ae842b0b320da2237c67d08fd049e2378127084e127633d849b85aa00a2237c46f024d11fe2f684cf05661b8c351443b88761d6a23dc3e9097e202a1cfca9d15a6112411f839e88df11bc3138fed091a3e62237c08708de19c416a84778c4e3e9a238c44113e61ecc2aa85bf0b822f141ea446f810e11ec238847508ee11fc3c1846e88ff189c8058ff9171a405a23dc627202111de3cd846f8c4e11ba23ac34d0ebe2d0a238c6272029119e58d809a88772a742248ad314da08fc166c7f5073d096e16e90bb09e2119c0a541e1859610ea06cc0d916b1049e23880bf024e00a47fe81e11fde0fa42748783200107860798ffd075607846ed801520f63ad47b4845f029507860f082cd078d049e0938fa1024e02fc12d847488df021c7d3425b892a096c6e38b5908aa11e2093c471024e02fa12dc01503c7053c0f14127810e096c80881271fe61e0c80783c709de092c53384551aaa3c8a12dc087024e1e0c16a86710fba11fc7fc8ff704b63fd21fec4bf0771096e27783fc824f021c4de83c705aa09d4338881f069902fe2388127063602fa0e8c54b01a62af428b84d10b7a11ba05fcffb200a074475b845f017e19747f841d1a00a07441208ff083a303cc0628ddd07de07843c1900905aa0bbc3389006824f049c014408f88860064047825b1619049e7cf81d108e1049600a8441024e206c09241d19f4203dc23d847703a23d4c6e38f0905b21bb43d5447f87d20ee223ec8210d1610b223dc00308ee078c23b801f00062d6439985390a0511de7d0847584823e6a236c3eb08d911c67f18fe7075a3e64079879b1fca11c40078475002a37641f7878309d23faa23ac3471fc20ee425f8f1a88e33f947f3800308e23f840f18003029d11c63f88f6488df2084215446d8b520b72175c2eb08fa420423a4465897e)) (q (ReplayFast.packedGroup 6 0x3a4a074c05502ee17ec7408ed31d261cfc76840018002015e02b809385a619dc2fe822b046a02e40df82a505f607f202bc5fd00a9000602b800111060b2416787f304a60b1a000c003012603a400180930001015e001809300ae03a679f8f3d08be13bc53390791e19015e001809300ae17ec1d68f4d05a23c9486780e9137a0f1c111824b0c46411c8228f8108be12da074c8770e863d5a02bc0011e7e3cf46da8f3b0c4e015a000c00101d226f416a82d1044619c479290cf04b6188c7c040e983f605f2000c00100c2189c141400185fa0b9c000906f216a22040ca4093800619ec19080551aca0884168822303923c9414f90cf0f2900c62728178800700c404981a300063b64773845701463ba401e83c71d2e092c25b40038346024c2f780a3015207140669175078e09c412b818705922004681800302a603a47c341538152054c074904a838b00f40d1c5ef0742142414581d082a70b7487b8872813f13bc74d40318062005401083ab099600f40768031812600c42fd826d013e054c0d18ef51dbe0fcc74d41a38bf609b40e2818320aa098c73541538062027c0a985fb04da0c3c16e90f709de0f8485d83ab093e0ce4847841b1dba21c41a541538062027c2fd81c504da068c0a98f8a834713bc19a82dd067243dc030830a82a713bc19a814903c903463e38e00813f17ec13683848123027c12d8dc4806303440518153006236ac77681a31dbd00c60e2803109e20cfc032809082a7054c187832500ae36b40ce8da2864b0c9476d415389de0714018c33509fe01846c88e6703ca00c2068c3a103a1024e04985fd02a603421d0c1e30c110e161d68f4d0a11074611581e30a120744138831f02e50da6164835a812f1ff43af809682ef0154190817721f50d8e41288310d890d7e07485d900da04ea1aec0e90bb204ea185c30b1cd50d2e7468e83033a3a2a1a2c3e908a50c3e1d1830e867f13c42778f88865f018471c43259dde0674771430f8c4e3b82162cda5058a3b3a09dc4590275089e1c38a83044d09fe1858f8883cb09fc72d403185ba43dc3aa8030832b189c0ca9048813f189c705403183ca0fbc018809f07b905b62f4816c858b07a477440919f2a37143ec83a48087152c021405180a20242021c66f0086443a14ac443161d0a2e1d685fb0bc61ecc5ac846b06d60fd43af86910c350a0e73285c50bda10ea13fc627038a39b212fc6270c52380211dc0611c79073611d90a1064a1c720c4c52d06450556336831d0e5e1f6c145414789e20b7419590f7028d025e1a583450ff90106171818905b1008e02080f304b2008c04b41478966451c3d440978456088410e80df067e0a5413f818702aa2fd45698096819313bc2788e32812f096401180df09ae025c064814682af3df40ce8f82815318a4313904c80830964011804102ae17742fd8511043a0cfc18b80df04fe061c1648bf501520732126c4f908e6214c21f422588ae359a0ffc3ef08b907be8289055207611ec7a2417d9fae3efc0be8f1683a317bc238417d897e2b3a0b8c4ef0d6505761f483eb1bf5049e2dc846313fd03362ee82d4819712fc1b1401180420042064c5b902e1012e00a83c48017012c07b86090016012c206807d863604d2005c00b024e01f480180c90372012a064cf691fc609ac800407d8016049c02581b900f902de29086c6814f16142a0853708fa11bc053407d809616142a58fa500961c7c18185850a5a0c1c02585850a963e9a005c0c900fa012c0058fef084e13a433e83af0cba143c7fe400b809603dc2c2871f0a9614b4181851503a217f405b82d318120894005854d017101f602580f701322e5c03e90011fde109c8018f6909f212d41a985d28193012c07b8609009619f406580c902ba0194066817d1d3d0576025867d02ba3ad4030803d1c9205f60be80f082bb012c047879b06d103c618f84e111323372064c0cb0192012c33e80f08193057409380cb009619f43be80c920063f8c274900102be3da20aec04b02ba03dc0ff415d81960574274900108e63da20aec04b0b0a1c7c0ae852d060607467d383071f49032e025867d0196103428b417d80320ef2065c0cb009619f4093817d03a21df480041d18bd20a640f7417d8196093402580f705f20744801817d1bb5074602581d10b0a1c7c2968303061d09360258f6903a23d4a0f7c04b013a4002065c04b01ee0be406582c9014d032e01182590cfa26140e682830196449202fc43500bd07a61f5856882db19d400c80f5038613340b686ad0a8a10240d3c44d079505b627e84a303dd03c6000816d0c52115c20680f1058904ee032833501e32a0c19740cd80ca0ed2064c04b017f0364284409d81b227cc3d9844108ea14dc23e84cd07f2059a044c0f50a9620ac587848108d610942cc813b0955012e044804b016642aa025c04b013a3dac05f851b201102fe7fd84570c12402c25b907900790276025809d0f063e7a04ec04b1ed6182480590090a0a13e43e0804b0c12402c04e84f90e6e115422f842d09da3adc075807d0b2a3f94325824b0c9a08743188bfc813b13e439b82d5078e17741258a670c96117c7f281a71d6d012e304809d0112109c28d84d909e211fc02581e906b9012e1c2804b033a0322025c31f20063ffc338804b05490276044809d017e117c304878308ee) (q (ReplayFast.packedGroup 6 0xc1c7ed405f82a2039c0a58d0b00be05f43eb90f7210e08946c684570459017e6e98e4108ae0fac031805e82a317ac073815100521c7c2c282990a5a05bc78c8dd71fbe131c1f589ed09f23d8a0b7c30303d20c1c6ea41518cfe10341f384e5070d039e33e8dcb01ce3eec1f7815101b63ef20a8c0e71f8219fc0a8802902f216120a8c40d0c561eb41f340e79f82052c2f5862702a23ef415c817d112e1f5c3e9830321ee421c87c80e70052161414c852d157e3efa073c0e708ae05bc42f41519f8217ac313867f031e00a438f85850532091c181852d0e2205447df418f8cfa03dc0738226830309ec2b041518e6e2afc45b8239189e1e3c0a8915c82fb03dc0c782c106ee41920bdc0f70cfa17ac0f381c7056a0ac4696818682f3091c38882390be223fc0bbc63d087a2d0a0a8c24b089d02ae1b187770155052e33e814b002e111c18f8247182226140f5815106da061a0a5c01701ee06cc0a5871f046e087460282b1062e094413c825c816f350c05b84e282eb1104102417380360f120abd041227a41220a9c46d1b49054611781ad04ee08620a5ccff046e35042ec85eb03522d2c10e82a105e208046734143867a00a202ccb7f0b92122c2e0805911fd04e62db859102f504c61978ea282370b4424f410b9db212f476640e9848a07c2068c7371165032e11d8ea681931884180805c816b0f1c18f824b043e088c44540a5812e123c1cb83cc813f0b6417190b520de191a04ac0f306f9024e33581e081232bac00040739fca01b6011800080af1f5c448404d93de2154875403b88ce0cca01cc5ef003211443ad823f07ae0254321857906820f32010c62b0275000e16e84f903d9000600580010cfa00841698985004217f416980010cfa2a2c00186f51812013417d835b0286185c1e081348043000418d80010042000c01c81351d360fc474e4039800204d401080390076000433e80f7075e161438f822b0a5a14dc2a08303061a09c40c382c904ca0adc15380590a1e3ab402b806d0866209c216909308d61214208406d8e4e2cec02bc4f9060e3b5c3b08eee807716340004039800219f401c8011026900e62c680be8043000418d80010042013427282d31516302415380f70bfa046c05c82fb06b6050c0eb8b210559008601e8021000200e42728abd0a5a163438f8303082d00e600080210b1a0ab487b86051ec50086010803b007101361698a8b04522af201dc00105a619f44c24039807a000401080f7051e024a010c001063600f4000879b0072000402684e5151e12cc01d871f08be06841f483eb1fae00846ea403b800200e42c6803b0001013600080390b1a1f1c7ef403b817e3efa01cc0010cfa0f0c000858d0f3613e43e38bc908be3914030847280431fcc1b488828023033403940038ad6000600180011d2e000400180111db202d477382d30cee261475340018022000c0108001007202a4085403981d2412a000c0010022000c01c803b1f0e02a422c8f93065222241258ad31c5900ee008800300723e1c33d80010c1208d428985fb07d23e3201cc003002221cc87b802101520b72010c0110145000e0008021007200ec00180fd1d3a18ac059804d0262366c22b8034809b1194745403b829a00e601080111d2a008400080b3002200e476f81311b4635d47414039804200440018001061e032c74140218306004407480210022000c7c481bd20a9008601086a90022000c7c5826905b241bc13f40218002004427780a3066a0084068803d0072220c3f982cf0592094c8ba8186807313bc1d887c709de0cd435481ee8043000400880b309de0cd402683eb06aa3c74030852d04e200f4589831f078e0dcc0b9875b1cd100460088001004200ec0498e9700723b9a01dc3ad014a05dc6b28e850bf63b941118b3d1dc60aa41a2403989f20ec4774862706f60b141a982c111063b8a010c02100220eb401d803900760084008860901263e4201dc021002242a401080110002182422f8f930c4e0ca4236865d0496370c3f98f8c807301b40a88f9080430044000803900ae024404980f3075a416431380fb063e0f1c2a3853f18c211b409c8be91c0a1e04010803a8123015c0498fd080af0eb4109860900da05447e8403980ae02440798057012221cc4139093045600e2048c87321ee18147e940578cf6084c02a83211aca43ec2fd822303920a7c1538197219e41cc7e6403981f60f1c4de854704a631841118be90295004600180010022024c02b8039013e054a01ccead22ae00e41cd405789e2096c0a991568023000c04980010006055c0308057016605d42778f97019207a4008809082eb117c3e390dd0a5a13b4240846b0b422c4c7b141578006015c27f84ef07da3e5a0a9c0b304560f1c4de80fb04a6088c2968547093e05d44258be92126052e0c3819705920526153880081f70f1c58986b109d9015e22f814900ae13c486e852d09da120423585a11625015e22f814b17924562001c1810003000c02b8ecf000203ec33b82d3130a3ee207dd03f1efe03ec81c40578002000c02b8ecd0c52115c0a58e9280af015c00080e985a619dc4c2803c80af000c00080a300ae055c7c2405789e20cd43e3903a8003000c0008ecf00ae03a481f90410f8e13e47bf40e984263ee2000c003000203a402b8ed481d303a476b862704b6) (ReplayFast.packedGroup 6 0xf1c18f89bd22ea1d6c1394057800e028402b80a90cfa041a02bc0a10c4e019c0368007075a02ac00581010f6e015c817800700b60e547e98783078e0c7c7c99059049621fc16184f9080d015e2c2852d0e3e0c0c1d680c50f36007c003805b014e060433e814f05420a9c33e86270132001c0848fc1229e3d8c0bc84c71fb206e47ef80570586038c092414f8c4e026400382c1059604247e0914f082e3f7c15484c701c6015c092c799103a41aa080c0071c0e1e6c8a540ab8142189c0038f4b0f363c62050c0ab01420b5431380071e3102ae05082d5024a189c033806d000e002c05584bf1aaa115408081b71ef5040625f80071126295c7ec84c91fbd02ae16a8007015603148a540ab85aa001c3138fc08143049424a862700ce001c2ec86770ce20284080800b054e0a4410f8223032e1f2c3e690bb0536053c260816902ad0286092862700ce001c0508dbd018a02aa050c0070c4e04943388f4f0cee189c00380a11ea1040609285dd0ce219dc2ec862700ce01b4003800b020240dc6f79035018a13bc0d682a9204216041b084eb115a40c2080c05b071a0efc33886770bb2125431380070202053c15484c102d2412426f84ef16ae193c57b416993e611040c4414f9c12031482341018ce219dc24a8099000e0ec40c784bf1aaa137c1118c17043a087c3bd90cf01860a5c0a782a916022d5c0818101154e2d3c0ec8749066e163c0b4418f897e305c8678623029f295c82e4125892a189c314806700da001c12f841f084e0be481d8f45097e049433b867120aa414c26f875d055241440a7818f00b7016c10f8221047a09420c7c6290c4e19dc82a838d077e2d5c3288b891f15053e33885d90bba301414882bf043e083417d822305b50496003810785aa453201fc05b044200fc151406781ee03cc03380070c4e3f4c3138005000e02cc0a78fc080cf4534003c00700da001c05780479582011a003c00700ce021e026808680cf001c08886ab0426019c0518609064219ec2b590fb1aca073400580751aca088c87d82750ad619ec02a832101462f0463f818704ba03b40d487db0a7a122423e858b0d7e1b0435d811f04de137c14f852b054e0f8c2298fa881db18e4387842e80eb044438c872f0c7218bc13784df085a263c076864515222f1c03a8a0681db2f2c5498a0900eb01d471b40a381da04941044067800e1aac6ec80671bc6041c22085ef13e6379c5e9852d031e0c840aa819480cf18242b58696800f028c0de80a31582001c023c1c504cd001e05181f303860244560826104720b5c2f885af189e087c0d58047000e090c681866316e61c4c14486291be237fc0338df8838b0c5427a4091886e04345ca80908387028c0e18259189d070e05181bd809a0f243148de4822f0ebc2fc811682bb19f40bc40679bf605745c6880b00ce37f20dacb8b1ef5056600d8803048a011c3d282bd02b106c60088028835b13040d641af80c206d208ad05b20ae3cc408a8a57209d06b61548c1514a506a6276871b18fe215a0d1c42f196a10b20d0cce9085d066e81a81a52061038e27c906f21e2462c393409d96b21ecc08380d9013a140a05dcad3073e11245368a9d0ae22efc18c80e3017506566d983231bd5063e22085ef0b8e1d7c1b5917d09b906063138fb482fb3a840308e3682f7424c029417981ee077c1b190cf0831014e0ef869d00a505be4f9834d09920a020b0c47d0a6e218a02bc2c30462015c12640e98612036e026800a81ab004c1ec40ab8c4e3cfa028c017120a0924228805111190136355804c814313bc57a4095974a0cea026c04d05720254055823905ae041451e80a1040e1a1204ac04d0ce2036a02fc447012901360d982390be2013410e821f062e017c03481ab00ef09dc12e40698be20ac40c08b7e80bf091c11c821d0be2095412882b10356081c53f83751686122c361404d80d208e44de878700be05bc02680770052083c78c8f151c3614c43c24077828602a419c40698be208e400981c700d201640d8404d82de05e411c89bd0f0e050c2f8805f0366013400d872b008e058460f82b503ae03a418b855301a9013603b8f0d009a3ef20bcc05f047226f40bc41618be208e4395804716fe058445541798be208e40148ea71f7210e4395843316fe197c262416f847226f42f8896d043a016c12582b10356075c0148d0b0abd02565ca809482a33f4442c8f5a812b071c18f8095048e0f1c10f83730c6e304c0c3414b9b6a37d45298df682371eec08d405f8cfa0b5402f40e78cfa03dc07381c2827304e42b7405f8ad6017a073c5850782161c367405f80be006c2fb81af0caa19f41d78239159a1e2c0248b7f02c2184c24540ab845e080c082405f8ad6052c07b83af00be004c83d841302f602ac1ec80e702de0fa47ea40e7805203dc33e815107d23f640108ea8815703dc33e8fc11d4600841ec802880bf039c02f817902fa17c438f8317048e08440a580f70cfa06cc1e085ff0336061c1178105043a06ac01f8dd31c823f540558eaa82fb17c40bc805f0cfe1c7c18b8247042219f40d983c10bfe066c0c3822f043a06ac13d8b7e82f3039c02f8401029619f40a880db02df00a4720806305d50546014867f07ce13941ef882721022eac6298e1a80bf17ac0a8805f00521c7c2c2821105320c0c1e9852d1fba)))) (q (q (ReplayFast.packedGroup 6 0xc40098059000100ae00383b68037001c16c401380aa006c009802b00660fac1f48dab010a3bb2019c007055e0ee2015c2af000e0e6a009c00700023b9c0288ee30056005c009835702a6385421a8ed88057001c0288ee307d200042f882e10dd200ac0eb82ef0c1e011c32f8357086645f2015c0490001006e00d8ecf1dce0eac01580070066011c0008ee30daa0b8c37e80671db2110404b83790f5d019e00382dd21ee219c74b403380ce000200dc03300363b52033c66d0e5e180c142401b800e000400d85f1013e3a6a028c0010be202fa019c0010be202fc00384ef000200cc76881ff01223682019c001003600cc023815901c6200c1c781c48067001c00084ef0066014400d85f10f5e046422083e300ce385c76d80630f45019e00382dd0daa0b8c16c90f710321bcc1ed8aef0c92182a02ac0010be2332c2fe8cb30712213c1d58405072601546d08ecd00ce115c4ab4055800e0eac20283931842255c22b86331b460ea4259810b063a011a020ce7f018a3afc0208ec100aa3b0c25f808b01ad03160458ecb018a17cc0208ec100aa3b0c076801908a2086c1eb40ed9c26001c02087591d81022e062804100aa3b0c18e84b3011606dc74840c581da011a020c0c5000e01540208ec281e305f401340c5818a3afa076ce7f000e015476182e3216a420c74840e9a126039e00382e081af0dbc76540d5800e0b72062c0551d8639fc25f800700aa00ec76140b5800e2c72055c00717dd029633e80a381ee089a042caa10001014e0c3869f056d012e06c8080806300c433e80aa806319f407b808500aa00c4003804d00160a1c170817b1b4d00c600380a3010a0154026800b006219f407b804b008e0b848498b0100a63a1a051c08500aa013400580310cfa03dc0ef8d33009603c4754408581aa0002018c08500aa000405780a5008e02d41328a8b02c600c461080070cfa03dc25d83b9098e3662018c007010a015405a8a8b000202bc132816302663b446d081ff0062028a05ac08500aa0e0c00040a586ca0002042c007010a3b4402680b4810b19f416a804d0016057475440118cde0042033c3eb07de3b42023c0470002019c7554047810a03fc0234085800e02143ac8e18810b3b74042800100163b1c0628eeb000e029477280470bd22fbc6d4801501cd031676e8007010a000476380b59082002a042c175008f02d476980471de63a6404280011d8e03141358ef0818b002c0008ec70cea05e40dc8eea810b001c74c8ed3018a3bac1f4876b1de2013476385fd0cea0212062c007009a3b1c5508da907d61dac77886750976001400482ec817f07dc5608239043e2abc07081aa816b3b94052ce99000e0b742788359174e3b72051ced5000e3b441f7876b1d2501d600380d680ab19f4013800700aa0ebc05180751d7e090476285e50bc6129c21d817c8147015445084a7017605f203ac047017e015600380551d920b7487b8ec110ce3a4202ac05501ea3a8202ac075004a0ebc02a8ebf1cfe028c249800a8147028c76380751b3e3a4467581b91d89028e0038075004a015475f86931c261c3406c852d1d82022c0c8407580ea3afc02ac1b91d8a19d402a4075808e00541e280a300723b04894883c808f029403a8001071a011a052c07506fe0002042c23500a901d6074808480ab001c26840278672001e3148107016a0294003802700da031410980550222182433d8321106615ac5e08d6521f642340f1823300ea31fc1b880ed030e0974093871d0b7614f416584910d7e1aec2c5847d053e137c090852a818b02d40838105016a041c03680a51cba03144f98b590a5a115431381b4818b041c03680a5016a1074062850b0f0603ec084852d014a397400384970d350316083806d0189042605286272069041e16b823901aa18244de80c5814a060205ac0b5093a029406a841e816b1274052806d083d02963148627014a036c18481071e89029606d8309009a02d406280db016a001c28090f706122d6422a83dd07c60294092407786ce01da083c04d001604f408481070612001c28087cd2176053c14d862703763e120a7c6271f2504f61848107021202d400381dd0a021d545f983e3024a0134062413581960a6c098412593e61ecc2208555178a059a084c629016a00a2083c107009a02d409a410786120134082c79b018a029606c834d0ebe27cc22080d906861b3c346834d02ce0fe4052410184422d0434240c5818a001c0c0800b0a02189c00381f51f8103be11c831281c704f4225815481ab2b0412380af07ed02d605a80068157180c00040578c461f44529400781c6015c00380ab083d015e02b80e30156001c3138dee80af035402b40e3800e03160368059958208e42f8821d043e090c06282f303e606ac15d8058818b17c411c8b7111fd01a60d5810500d102ae02680568153161403d808981121a32050c2cd043d022633e821101ee147c077805c80af189c02b806d000e022403381808113022402b806d000e0284054806100ce3912054c00700ae01b403391568143028403680ba8113028402b806d000e02ec044809d014636b46cb81af1c0d022605080570016001c055808922ae02a47b140ab80ae0284036800700ce3c647e083811fa502a6003879b1f8205741498fd903723f7a050c00700da015c8a6806781e6) (ReplayFast.packedGroup 6 0x1642174061800a087c1c880590fea05da02cc42d0142087202bc00500260274025828f000601442ec8069095a12cc04d84330bca04641a3806100b201942e380570092433c5a1871f0a5a015418187f50c82088c311806b860e3cca034c005002602742ec806100b20194296805700aa01441478003017e204c02584e5001601a438f84330606038c0a9806781221a040334069800a004c030805909ca02742ec80650a5a171c02b85e500aa0a3c00180bf10260124867804b00162d0c38f83030fea0244320822300ea188c3418067864e3cca032c0050b7e347a030c5410c2213b202cc59d002610ec0b080f080af00142ce85e50bb2175c009809d08760a3c43d81390a6e3234008847d01e1004600285370bb2175c2e3801080a3004c04e879b1f51012e058804b0472087c10e85f1042201a2025c239043e0c7c01d80131f5900ee025801380da004c2468058802701b401d80128097039c840804b01aa42ec14d808d1df5012e025800b00a23ea44de87830a16088c80f805500ae3caa02fc9bd0a16088c311805480a306ec06a403f800a142c3388609088227cc0d085c10ada1cc40d188c9007d012e0ba804b011a3dca025c13d01aa02343e690bb05363c2c02f8dc080070014001902100a2012c0148f7b00c23964070804100ca116417e906f0e4e048481b4003800a000c02883af009600a4066801520f60102001cfb51e6a000c81b8051009600a46f784a920423dec013801b00c61bb472c816d2062356407f8fec8007012c0148def095240847bd800301a50146817806700a10186025815880a340bc79a90210096083c014404b800a014472c83ad011e40840258433085e01e47f6802700c201c4037806b1f6a01048ba8d2f047232446768a99137501e60288e59011e40840258f350166015426382a901aa1d5c081807900e902ce04790211e6a02cc81b8155205e19bc05b408f813a019c8174051811e4084002813d00a237ba047c067011e40ba028cf7b005e01040b18873206e001401780411ef6117c6ab902f055a1394356854b1f69012e1d8805107763cd4025867d016d0386002802f095237ba041c08308590366026803c81af001414e406780ce3dea066c005019a40c422c814f020e00546f740678bde035c6f7801500cd035e27880d7093e14b44f9803081af2134837882901a740c4066cfb501a6033401440d381a640bc2f483ab0c021d9c7f68f3502d2066c09f903681a703343cd8028819b03341828e58819b00642f481a7019a0a542e687f90052067c0a38041063e0502066d02f01fe3fb479a80cd075604b47a689bd206e01541118056816f0b547da40b38f063ed2058c0050c1100c60a68028801b03fc728806302b9001e061816509d90016003800d0166418405b8005031a03cc01e400d800e42a2004cdb702a6380a003c007001203cc07b8fad009a00f400380f701e600247d6804d1f3e0c247e9800d016e3ee401887891f9a06941358fd0806303dc07980091f5a01347cf8f111f9e0aa421d8e3d02a600c40388074800f001c16b80b3001203cc07b80b11f51001e099804d016603cc003800b06123efc7e084f3058600f45e881f9114d001e059804d001a002c06980f3034a001c7dd40d3826602cc06980f31f79034e06b84c101a5035e059813301e63c32069c4f101ad00e65e18038816f03dc0f14099800e036a004c00900da2b04057832d048e061c18b82cf04ae2b6414f81990431012e81784bf2041004e11c8d85002500ee02c84150be22e540ba804b004e08ec30384bf00750206070828c809717c45ca80990262009a008c0b70b85001616b800a80030364008800509a6034c5478591073203dc00086ef062202042ab81850315001600086ef0cde012c08984d301a62ea454740018cde134c1a4800501ee1c3425681730b2200040b58506800312c4000400582ce001406c8028800b059c1a4866f09a603d400280190e1a12b472c852d09ca018c0ad40f582ce0d241e280f51f6905ae337804b8a3e0b540254167809a0364008803c82c741bc00d415d88ae103c17483e3107e35c45274159860a00a209bc029086a1e1c72840bd817a04dc1104157854e01d20a0c0f50a8a05ac0a04007800e21020aac0070fc900ee003803a82a7001c294414f800e0d720a3c00706bd04f6003846c8277001c09d4133800e051a093c0070971037600380dc824b001c25d4121800e128208cc0070771013e003804e8223001c143410b800e11a2084c0070cb9041e0038478820b001c26a409b800e026a07dc007230103b6003835081c7001c59340d7800e0caa062c007158d02fe00382e2816b001c16f409f800e1082048c0070e11022e2ec802080ab3ec4246903500aa00a4045902b033a1e0c819408b86363ec202ac055011640aa046c00704b5022e24a808b0c1202345ac89f302de115429690df2065023680e84951f6209bc4de8239016a3fa2045d02b0166078c80e40558f363ec201ac007006900a601490230cfa126a014c029203201540038f2d204a130419584f11ee9021600383fc80cf001c04f40558ce206c2028c0070119012600382e48053001c0148a0307361e0c813402f8f6e176c5ca802e808f001c5344031800e4272017c3ad0bbe00c401740338596061a018c5e105a9000e00380028027)) (q (ReplayFast.packedGroup 6 0x6cc1c5800d0446008c080820d005900e602e8123151a02b4299863d044600b201ac003010e17042dc85c7090210f42aa842d042204ac24381ce806300c421e88508063000c0d981a3168618c43338c4b043900be00180870a1206cc05d804d004b0074012804a805b039c84986230326077c7ea4029841a0322011c233000601340d9821704ba2e9402880d68043000c0d9838b017626f418f83c70466328c0594019937a0f1c111824b01ce011c84982c10292065a004c0bf216a039c84080190536002200cc14b1be5005e3728532802b000c043846b02fd004e08a9042801f0034001801b20ce02fc85a80e721020544046829b1ead00360018015001a013400583091e8a003c28d8f42801f000c1358efc801b000c026800b001a003c0098f1704d63bda009c0170005003e001804d00160c24006801b20ce142c1e3824b002621640078f0680270064006808d1e09003e12580030032006c83380bf103242d406290f900260ca442c845509da14b4402876f1e0605c43408498801b1e0c0068f13000619dc02b830d062e1e0c1d68019009a002c18481a5003601948338021057e017c16090a31cf6039400740218bf20b2c370807080330054009800d1e8e3d0426480131e92004c001804d0016000c1848f4b04d63bfa00ac013000601340058309002a00647a58f4908ae057c77f40198006003400a804d00160084011819d00323cf2011c0030612008a010c00306120084011c0fd1ea10086001801b20ce039c84980c5107e14c431a8875033a3a2c713802f172236ea00ac015001a008c01080198a62115c10580b50036018c41f906f06de027c1ee84b308660f8c1e881450032388a010c015004614c422b8003009a002c01480b5003620fc837836f013e0f741d980211b6900a600a80230a62115c105811d016a006c031883f20de0dbc04f83dd07663a040178e1e8047004c001804d001600347a385f90006039c00d909320ce008c79c85e901ba3a1403a8b911b6d008e00d906f08ae359c17f8db71c4200bc0c18e84804319dc032401580060134005830900263d2c0a68f06802700a40098003009a002c184801507e23d3c0018f070526029c7464015802600542c2854b1e2a152c1d781a51e2d00562c2854b001a3c4a009c003009a002c0098015075e003418480231e763cfc0168f3700423a0403c8063014900b600a8003009a002c1848f3f001a3cec05a90f90b0a1c7c2968303219a2afc087402188ae006c1278021011617740274023804600a633e8003009a145a011c003009a002c33e809307ca042c0ed81d901ce420426180b521f200342c2871f0a5a0c0c0118abf0122041407d87230e4a1cec39c83a7197e132466440238f36000c026800b002f0c2478c40158cfa000c026800b001a005c00a802900ca36e200bc01700060ebc026800b004600b40218129086602740dc8309016a20fc3bc80311c1a01fc7414031842a3d140ea8f42805b005c0118003009a002c014c01b20ce039c8498003061200a45c88dbc805317a400d9067017e206407390930006045c5c88dbb01a236ba011c003001a013400580e70036424c833802300ea2e446dc4023801a0354711802d1d0d005e00080388027000c026800b0156000a007c08d1b5d003604c8003804e000c0368003002600340078a0d0f0e050a007c003158200a40868023046e005c5858cff066202840078cad0382061c18b81ea8047000c00680130046050a014c0af0005003600180af01de000e018800d002600a43388035008245bc15c912b016e082c0014035801a142c009803c806300d4006867105aa3eb2006c03500623eb402a8031006a00340398049219e3cbc0e58622801b00c401a8013005201f4006901a80ff018c267407d806a00c4009802908ae04dc35e83c91bcd00c60188013005205347aa4031891a00c40018055002600a429880ed1df500c6009803080a703a431140418572138201ac01300fa19f40098029006a018c00980a3005100d6009802908ae00d406a90f7210e0e1c1ee84e507c62b44296809f0866293c3c38e4e806b0ebc009802900a619d406a80350c320102029c3af002600a402980350162010201ac0130052115c22d80351bda0e1c27c8dc080a70ebc009802908ae01fc05881090082116c2528de8800b0014029408b800a022a05bc005019d02ce002887e8043001401040b1800a04ea050c00522e5026e00282b681270014093408f800a024a03fc005024901e600281d280eb001417c4071800a02e2037c0050b8501ae002887a80cb0014088405f800a06fa02bc0050b950146002807e8097001463a402f800a00ba021c00520f5003e002800e8077001415040138076004c0218fad0092433c01d804b008601cc009805f1e5d010e002801300a202ec02180a701e1014603280570096002c03a82a700a2045c33a83c100c208cc11e80338e3e0c5c019826480a300140328013051e000c02a80510096002c03a80bf102601ac21684ed086614b404d868707f60242035c005051e0194009800300aa0124867804b0016188c037842f0a5a1c7c181806a80df10a42c240698c7610ba033c43d0cca18ec2404065800a004c02a8051051e000c05f88130446087c1818059086610f404d81530966170c33e84ad095e1394296806680b3) (q (ReplayFast.packedGroup 5 0x1c7c3cd840b000e088c10b800908aa00dc00e40078006087402c824b0866001a004c0531fb63d7c06a90f70e4d001e02380071eae0b0c7df400781c6006c26390671fb621647af4005802a000402d8395073a0e340018011010e0eb40d980070bda19c4285908f0566026c00280090bfe0bd439886dd0342136c373862d002d001e00a8003001a001c2238049219e003c11180530326077c097400f843a092c0074009872a0e7404a82f70075001e00a800100b60e54001800d002206cc05d8087000e10bc2768433088a2df461588210012047c0098223043a30f44c783ff041a0172009c053023e137c02490cf032e064c15381d703be03e4318801307fe005a004c0030156002200ec0430105001e00383c7043a088c2968015001a004402980d52176046c7e74007801a000c0d980bb0002004400a800700b6021c026802100ae007c2ee842d0d8601a4060898f1686012c014801c8043092c00a831f001f0044007401f8006087c02b82230c621774029801f0092433c0c981df0025007e1ca838d0c3e09f430d400780b60e546768003010e01340108221000e0074202804b00ce02f40608403016616dc0754007843e088c029822107c6001c31280c3085a10cc06a802b21ee4114457903c800f0eb40218045003e000c043821f0446088412583e3000e031c22a8ac30582055c06b402180b60e340018087075a0c7c0108d510806007c02180450046111402c821701bd008e6a885551042357a00ac00100b60e54001800d002206cc05d8087013a27cc5ac87b3088217bc01f852d19da1c4422a8059012e088c0298015079e0fe423e853f1f9e437c7ed401593e6000c04382ab063e0d3c1e340118002000c04380110f66323400a816e80230004008808f00b5004600084c9002201248678003010e016c33b878300ae0b2c010803b16860a9c17d81970dea088c2eb8b7e8023000c04383ad00d619d42a08c8d02c2171c27d801100de178c29080610d9608cc11e8081006500565ac84610bde11041d689e910ba1c2c4c883cf07aa18fc28c852504661b7404086ca800300542f68001007e008a010c5c1087a0682000c003036602ec0268001004a000c0d980bb0152008401a4023800606cc010800d0176039c06a8027210242ec09a4015805e008400181b3017600d403d802d09da022400181b30716021c010802f006a068c5be8433017601ec2848031001a00542db802300720f8c013802b026100b600181b30716021c010802f006a068c5be80bb00f61424018800d08d616dc38a802300720f8c01380cb010a04c2011c0030366008c10e8077043d008e01780030042) (ReplayFast.packedGroup 1 0x28001000e0064001400781b2000a002c0db00050006001804d001600340008011075a005400280a70b0a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36780 : (runProg 6 (evenMask 217) (s36780,get4 s36780 0) p36780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h35 h50 h51 h55 h57 h69 h74 h75 h85 h89 h99 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have good : Claims4 f s36780 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3577,Z7544,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z1027,Z4878,Z1027,Z1027⟩,⟨(R Z1865 u99 99),Z5861,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2628,Z6862,Z2628,Z2628⟩⟩,⟨⟨Z288,Z3800,Z288,Z288⟩,⟨(R u96 Z1242 96),Z5117,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2058 112),(R Z6110 u13 13),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2958,(R Z7043 u74 74),Z2958,Z2958⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4209,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1458 96),Z5404,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R (R Z2237 u75 75) u99 99),(R Z6322 u13 13),(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,⟨Z3121,(R (R Z7182 u74 74) u75 75),Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4681,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1634 32),Z5713,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2401,Z6704,Z2401,Z2401⟩,⟨Z3357,(R Z7359 u75 75),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3637,Z7596,(R u65 Z117 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4918,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1892 u33 33),Z5958,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2678,(R Z6910 u74 74),Z2678,Z2678⟩⟩,⟨⟨Z308,Z3852,Z308,Z308⟩,⟨(R u89 (R Z1304 u81 81) 89),Z5225,(R u89 (R Z1304 u81 81) 89),(R u89 (R Z1304 u81 81) 89)⟩,⟨Z2110,(R (R Z6170 u74 74) u75 75),Z2110,Z2110⟩,⟨Z2995,(R Z7069 u13 13),Z2995,Z2995⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4341,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5513,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2280 112),Z6362,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3158,(R Z7208 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z924,Z4735,Z924,Z924⟩,⟨(R u96 Z1654 96),Z5752,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2436 112),Z6738,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3424,(R Z7405 u13 13),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z178,Z3668,Z7753,Z178⟩,⟨Z1133,Z4946,Z1133,Z1133⟩,⟨(R u118 Z1956 118),Z6008,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z6943 u13 13),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z345,Z3874,Z345,Z345⟩,⟨Z1360,Z5311,Z1360,Z1360⟩,⟨Z2146,(R Z6210 u74 74),Z2146,Z2146⟩,⟨Z3043,Z7099,Z3043,Z3043⟩⟩,⟨⟨(R Z670 u69 69),Z4485,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1548 96),Z5573,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2332,Z6428,Z2332,Z2332⟩,⟨Z3260,(R Z7265 u74 74),Z3260,Z3260⟩⟩,⟨⟨Z968,Z4769,Z968,Z968⟩,⟨Z1751,Z5788,Z1751,Z1751⟩,⟨(R u112 Z2478 112),(R Z6766 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3467,(R Z7452 u13 13),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3758,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1203 32),Z5022,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2007,Z6050,Z2007,Z2007⟩,⟨(R u55 Z2847 55),Z6998,(R u55 Z2847 55),(R u55 Z2847 55)⟩⟩,⟨⟨Z379,Z4052,Z379,Z379⟩,⟨(R u32 Z1420 32),Z5360,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2187 u74 74),(R Z6268 u75 75),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3087,Z7151,Z3087,Z3087⟩⟩,⟨⟨Z741,Z4617,Z741,Z741⟩,⟨(R u32 Z1581 32),Z5651,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2352 48),Z6608,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3321,(R (R Z7305 u13 13) u75 75),Z3321,Z3321⟩⟩,⟨⟨Z999,Z4816,Z999,Z999⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),Z5831,(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51)⟩,⟨(R u113 Z2518 113),Z6805,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3514,Z7491,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,Z7550,(R u65 Z25 65)⟩,⟨Z1031,Z4888,Z1031,Z1031⟩,⟨(R Z1869 u99 99),Z5865,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2648,Z6882,Z2648,Z2648⟩⟩,⟨⟨Z292,Z3824,Z292,Z292⟩,⟨(R u89 Z1281 89),Z5148,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2067 112),Z6116,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7050 u74 74),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z522,Z4228,Z522,Z522⟩,⟨(R (R Z1489 u13 13) u25 25),Z5408,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨(R (R Z2241 u75 75) u99 99),(R Z6338 u13 13),(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,⟨(R Z3130 u57 57),(R (R Z7188 u13 13) u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4697,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1642 32),Z5727,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2406 48),(R Z6714 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3385,(R Z7375 u75 75),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z158,Z3644,Z7611,Z158⟩,⟨(R (R Z1119 u21 21) u54 54),Z4924,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1899,(R Z5966 u75 75),Z1899,Z1899⟩,⟨(R u55 (R u49 Z2693 49) 55),(R Z6919 u75 75),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩⟩,⟨⟨Z315,Z3858,Z315,Z315⟩,⟨Z1327,Z5246,Z1327,Z1327⟩,⟨Z2130,(R Z6178 u74 74),Z2130,Z2130⟩,⟨Z2999,(R Z7076 u13 13),Z2999,Z2999⟩⟩,⟨⟨Z645,Z4389,Z645,Z645⟩,⟨(R u32 Z1520 32),Z5529,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),Z6380,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3181,(R Z7214 u74 74),Z3181,Z3181⟩⟩,⟨⟨(R Z930 u81 81),Z4742,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u96 Z1658 96),Z5766,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2462 48),Z6745,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3433,(R Z7413 u13 13),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z182,Z3677,Z7768,Z182⟩,⟨(R u118 Z1140 118),Z4969,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1960 118),Z6024,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u55 Z2795 55),Z6951,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨(R Z349 u69 69),Z3878,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u89 Z1388 89),Z5332,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2159,(R Z6225 u74 74),Z2159,Z2159⟩,⟨Z3047,Z7105,Z3047,Z3047⟩⟩,⟨⟨(R Z692 u13 13),Z4505,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u96 Z1558 96),Z5583,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2338,Z6448,Z2338,Z2338⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7276 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z980,Z4776,Z980,Z980⟩,⟨Z1755,Z5799,Z1755,Z1755⟩,⟨(R u112 Z2482 112),(R Z6780 u13 13),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3493,(R Z7466 u13 13),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z249,Z3762,Z249,Z249⟩,⟨(R u32 Z1212 32),Z5055,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2026 u99 99) u119 119),Z6074,(R (R Z2026 u99 99) u119 119),(R (R Z2026 u99 99) u119 119)⟩,⟨(R Z2891 u119 119),Z7013,(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z391,Z4093,Z391,Z391⟩,⟨(R u32 Z1430 32),Z5370,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2193,(R Z6286 u75 75),Z2193,Z2193⟩,⟨Z3101,Z7157,Z3101,Z3101⟩⟩,⟨⟨Z749,Z4629,Z749,Z749⟩,⟨(R u96 Z1601 96),Z5671,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2363 48),Z6629,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3325,(R Z7312 u75 75),Z3325,Z3325⟩⟩,⟨⟨Z1011,Z4843,Z1011,Z1011⟩,⟨(R u35 Z1821 35),Z5837,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u113 Z2551 113),Z6812,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3530,Z7498,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3616,Z7556,(R u65 Z62 65)⟩,⟨Z1037,Z4904,Z1037,Z1037⟩,⟨Z1874,Z5870,Z1874,Z1874⟩,⟨(R (R Z2652 u50 50) u51 51),Z6887,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z296 u69 69),Z3829,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u89 Z1287 89),Z5174,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u112 Z2074 112),Z6140,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2975,(R Z7055 u75 75),Z2975,Z2975⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4249,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u89 Z1499 89),Z5414,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2259 48),(R Z6343 u13 13),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3138,(R (R Z7195 u13 13) u74 74),Z3138,Z3138⟩⟩,⟨⟨(R Z904 u2 2),Z4717,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u96 Z1646 96),Z5739,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2428 112),Z6723,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3395,(R Z7381 u75 75),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3651,Z7622,(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1124 85),Z4932,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5978,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u118 Z2776 118),(R Z6929 u75 75),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z331,Z3862,Z331,Z331⟩,⟨(R u89 Z1335 89),Z5278,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2135,(R Z6193 u74 74),Z2135,Z2135⟩,⟨Z3018,Z7082,Z3018,Z3018⟩⟩,⟨⟨Z651,Z4405,Z651,Z651⟩,⟨(R u32 Z1530 32),Z5548,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2312,Z6398,Z2312,Z2312⟩,⟨(R u118 Z3201 118),(R Z7224 u74 74),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R Z934 u81 81),Z4746,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1712,Z5776,Z1712,Z1712⟩,⟨(R u48 Z2469 48),(R (R Z6749 u13 13) u74 74),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3439,(R Z7420 u13 13),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z186,Z3703,Z7807,Z186⟩,⟨(R Z1169 u21 21),Z5002,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u118 Z1969 118),(R Z6034 u74 74),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u55 Z2802 55),Z6964,(R u55 Z2802 55),(R u55 Z2802 55)⟩⟩,⟨⟨Z354,Z3977,Z354,Z354⟩,⟨(R u89 Z1399 89),Z5337,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2167,(R (R Z6236 u13 13) u75 75),Z2167,Z2167⟩,⟨Z3051,Z7131,Z3051,Z3051⟩⟩,⟨⟨Z697,Z4533,Z697,Z697⟩,⟨(R u32 Z1573 32),Z5597,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2342,Z6548,Z2342,Z2342⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7292 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z985 u81 81),Z4781,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1760,Z5816,Z1760,Z1760⟩,⟨(R u112 Z2487 112),(R Z6787 u13 13),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3500,(R Z7472 u13 13),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z257,Z3767,Z257,Z257⟩,⟨(R u32 Z1219 32),Z5067,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2035 48),Z6080,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 (R u89 Z2928 89) 113),Z7019,(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨Z405,Z4117,Z405,Z405⟩,⟨(R u96 Z1444 96),Z5378,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u35 Z2204 35),(R Z6295 u13 13),(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3107,Z7170,Z3107,Z3107⟩⟩,⟨⟨(R Z773 u75 75),Z4649,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1605 96),Z5692,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2377 112),Z6644,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3331,(R Z7319 u75 75),Z3331,Z3331⟩⟩,⟨⟨Z1016,Z4860,Z1016,Z1016⟩,⟨Z1834,Z5852,Z1834,Z1834⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6840,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3538,Z7524,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3620,Z7589,(R u65 Z68 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4908,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1881,(R Z5895 u13 13),Z1881,Z1881⟩,⟨Z2673,Z6898,Z2673,Z2673⟩⟩,⟨⟨Z300,Z3847,Z300,Z300⟩,⟨(R u89 Z1296 89),Z5198,(R u89 Z1296 89),(R u89 Z1296 89)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6148,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2991,(R Z7065 u75 75),Z2991,Z2991⟩⟩,⟨⟨Z588,Z4289,Z588,Z588⟩,⟨(R u89 Z1505 89),Z5436,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2273 112),Z6349,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3153 u117 117),(R (R Z7201 u13 13) u74 74),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z920,Z4729,Z920,Z920⟩,⟨(R u96 Z1650 96),Z5745,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),(R Z6731 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3413,(R Z7398 u13 13),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z174,Z3656,Z7741,Z174⟩,⟨(R u118 (R u85 Z1128 85) 118),Z4936,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R Z1950 u54 54),Z6000,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2780 118),(R Z6936 u13 13),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z335,Z3868,Z335,Z335⟩,⟨(R u89 Z1342 89),Z5292,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2141,(R Z6205 u74 74),Z2141,Z2141⟩,⟨(R (R Z3025 u51 51) u57 57),Z7092,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4449,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1534 32),Z5562,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2327,Z6420,Z2327,Z2327⟩,⟨(R u55 Z3225 55),(R Z7250 u74 74),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4751,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5782,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),(R Z6758 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3455,(R Z7446 u13 13),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z190,Z3733,Z7832,Z190⟩,⟨(R u85 Z1186 85),Z5015,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u35 Z1990 35),(R Z6042 u13 13),(R u35 Z1990 35),(R u35 Z1990 35)⟩,⟨(R u55 (R Z2809 u51 51) 55),Z6970,(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩⟩,⟨⟨Z374,Z4017,Z374,Z374⟩,⟨Z1413,Z5345,Z1413,Z1413⟩,⟨Z2183,(R Z6244 u75 75),Z2183,Z2183⟩,⟨Z3075,Z7145,Z3075,Z3075⟩⟩,⟨⟨(R Z720 u74 74),Z4569,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1577 32),Z5642,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2346,Z6564,Z2346,Z2346⟩,⟨Z3317,(R (R Z7299 u13 13) u75 75),Z3317,Z3317⟩⟩,⟨⟨Z990,Z4793,Z990,Z990⟩,⟨(R u35 Z1770 35),Z5826,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u113 Z2508 113),Z6793,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3506,(R Z7478 u13 13),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z267,Z3774,Z267,Z267⟩,⟨(R u96 Z1235 96),Z5083,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2045 48),(R Z6102 u74 74),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2936 113),Z7034,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z471,Z4169,Z471,Z471⟩,⟨(R u96 Z1451 96),Z5393,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u35 Z2209 35),(R Z6317 u13 13),(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3114,(R (R Z7174 u74 74) u75 75),Z3114,Z3114⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4669,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1629 32),Z5702,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2387 112),Z6662,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3339,(R Z7330 u75 75),Z3339,Z3339⟩⟩,⟨⟨Z1022,Z4866,Z1022,Z1022⟩,⟨Z1858,Z5856,Z1858,Z1858⟩,⟨(R u113 Z2603 113),Z6856,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3564,Z7530,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z7545,(R u65 Z19 65)⟩,⟨Z1028,Z4879,Z1028,Z1028⟩,⟨(R Z1866 u99 99),Z5862,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2645,Z6866,Z2645,Z2645⟩⟩,⟨⟨Z289,Z3820,Z289,Z289⟩,⟨(R u96 Z1244 96),Z5128,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2061 112),(R Z6112 u13 13),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2959,(R Z7045 u74 74),Z2959,Z2959⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4213,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1466,Z5405,Z1466,Z1466⟩,⟨(R Z2238 u75 75),(R Z6324 u13 13),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3125,(R (R Z7185 u74 74) u75 75),Z3125,Z3125⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4689,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1636 32),Z5714,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2402 48),Z6705,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3359,(R Z7360 u75 75),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,Z7605,(R u65 Z126 65)⟩,⟨Z1095,Z4920,Z1095,Z1095⟩,⟨(R Z1894 u33 33),Z5960,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2679,(R Z6911 u74 74),Z2679,Z2679⟩⟩,⟨⟨Z309,Z3854,Z309,Z309⟩,⟨(R u89 (R Z1305 u81 81) 89),Z5234,(R u89 (R Z1305 u81 81) 89),(R u89 (R Z1305 u81 81) 89)⟩,⟨Z2113,(R (R Z6172 u74 74) u75 75),Z2113,Z2113⟩,⟨Z2996,(R Z7072 u13 13),Z2996,Z2996⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4345,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u89 Z1511 89),Z5520,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2281 112),Z6372,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3164,(R Z7209 u74 74),Z3164,Z3164⟩⟩,⟨⟨Z926,Z4736,Z926,Z926⟩,⟨(R u96 Z1655 96),Z5760,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2437 112),Z6740,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3427,(R Z7408 u13 13),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z179,Z3670,Z7756,Z179⟩,⟨(R u118 Z1134 118),Z4953,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1957,Z6018,Z1957,Z1957⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z6944 u13 13),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z346,Z3875,Z346,Z346⟩,⟨Z1380,Z5312,Z1380,Z1380⟩,⟨Z2150,(R Z6212 u74 74),Z2150,Z2150⟩,⟨Z3044,Z7100,Z3044,Z3044⟩⟩,⟨⟨Z671,Z4489,Z671,Z671⟩,⟨(R u96 Z1549 96),Z5574,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2333,Z6440,Z2333,Z2333⟩,⟨(R Z3261 u119 119),(R Z7270 u74 74),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z971,Z4771,Z971,Z971⟩,⟨Z1752,Z5791,Z1752,Z1752⟩,⟨(R u112 Z2479 112),(R Z6772 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3488,(R Z7461 u13 13),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3759,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1206 32),Z5036,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2018,Z6062,Z2018,Z2018⟩,⟨(R Z2866 u54 54),Z6999,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z380,Z4053,Z380,Z380⟩,⟨(R u32 Z1424 32),Z5362,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2188 u74 74),(R Z6270 u75 75),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3094,Z7152,Z3094,Z3094⟩⟩,⟨⟨Z742,Z4621,Z742,Z742⟩,⟨(R u32 Z1582 32),Z5652,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2359 48),Z6617,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3322,(R (R Z7306 u13 13) u75 75),Z3322,Z3322⟩⟩,⟨⟨Z1001,Z4828,Z1001,Z1001⟩,⟨Z1818,Z5832,Z1818,Z1818⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u117 117),Z6808,(R (R u113 (R Z2521 u81 81) 113) u117 117),(R (R u113 (R Z2521 u81 81) 113) u117 117)⟩,⟨Z3515,Z7493,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,Z7551,(R u65 Z27 65)⟩,⟨Z1034,Z4900,Z1034,Z1034⟩,⟨Z1870,Z5867,Z1870,Z1870⟩,⟨(R (R Z2649 u50 50) u51 51),Z6883,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z293,Z3825,Z293,Z293⟩,⟨(R u89 Z1283 89),Z5151,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u112 Z2070 112),Z6119,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z7051 u74 74),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z531,Z4229,Z531,Z531⟩,⟨(R (R Z1490 u13 13) u21 21),Z5409,(R (R Z1490 u13 13) u21 21),(R (R Z1490 u13 13) u21 21)⟩,⟨(R u48 Z2243 48),(R Z6340 u13 13),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3131 u57 57),(R (R Z7189 u13 13) u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4701,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1643 96),Z5730,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2408 48),(R Z6715 u75 75),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3392,(R Z7376 u75 75),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z159,Z3645,Z7615,Z159⟩,⟨(R (R Z1120 u21 21) u54 54),Z4926,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨(R Z1919 u69 69),(R Z5968 u75 75),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u49 Z2698 49),(R Z6922 u75 75),(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z316,Z3859,Z316,Z316⟩,⟨(R Z1328 u25 25),Z5252,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨Z2131,(R Z6180 u74 74),Z2131,Z2131⟩,⟨Z3005,(R Z7079 u13 13),Z3005,Z3005⟩⟩,⟨⟨Z647,Z4396,Z647,Z647⟩,⟨(R u32 Z1521 32),Z5531,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2292,Z6392,Z2292,Z2292⟩,⟨(R Z3182 u54 54),(R Z7217 u74 74),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z931 u81 81),Z4743,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5767,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2464 48),Z6746,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3434,(R Z7415 u13 13),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z183,Z3697,Z7801,Z183⟩,⟨Z1148,Z4981,Z1148,Z1148⟩,⟨(R u118 Z1962 118),Z6028,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u55 Z2796 55),Z6952,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨(R Z350 u69 69),Z3881,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u89 Z1390 89),Z5334,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2162,(R Z6228 u74 74),Z2162,Z2162⟩,⟨Z3048,Z7106,Z3048,Z3048⟩⟩,⟨⟨(R Z693 u13 13),Z4509,(R Z693 u13 13),(R Z693 u13 13)⟩,⟨(R u96 Z1559 96),Z5585,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2339,Z6541,Z2339,Z2339⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7277 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z982,Z4777,Z982,Z982⟩,⟨Z1756,Z5801,Z1756,Z1756⟩,⟨(R u112 Z2483 112),(R Z6783 u13 13),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3495,(R Z7467 u13 13),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z251,Z3763,Z251,Z251⟩,⟨(R u32 Z1215 32),Z5056,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2028 u99 99) u119 119),Z6075,(R (R Z2028 u99 99) u119 119),(R (R Z2028 u99 99) u119 119)⟩,⟨(R u113 Z2921 113),Z7014,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z400,Z4097,Z400,Z400⟩,⟨(R u32 Z1431 32),Z5374,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u35 Z2200 35),(R Z6288 u75 75),(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3103,Z7160,Z3103,Z3103⟩⟩,⟨⟨Z765,Z4632,Z765,Z765⟩,⟨(R u96 Z1602 96),Z5681,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2364 48),Z6630,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3326,(R Z7313 u75 75),Z3326,Z3326⟩⟩,⟨⟨Z1012,Z4848,Z1012,Z1012⟩,⟨(R u35 Z1822 35),Z5842,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u113 Z2552 113),Z6815,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3531,Z7499,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3617,Z7564,(R u65 Z64 65)⟩,⟨Z1040,Z4905,Z1040,Z1040⟩,⟨Z1875,Z5871,Z1875,Z1875⟩,⟨Z2661,Z6888,Z2661,Z2661⟩⟩,⟨⟨(R Z297 u69 69),Z3830,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u89 Z1290 89),Z5177,(R u89 Z1290 89),(R u89 Z1290 89)⟩,⟨(R u112 Z2076 112),Z6142,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2982,(R Z7058 u75 75),Z2982,Z2982⟩⟩,⟨⟨Z565,Z4281,Z565,Z565⟩,⟨(R u85 Z1500 85),Z5416,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2260 48),(R Z6344 u13 13),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3141,(R (R Z7196 u13 13) u74 74),Z3141,Z3141⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4720,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1647 96),Z5740,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2429 112),Z6724,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3397,(R Z7382 u75 75),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3652,Z7630,(R (R Z165 u2 2) u3 3)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z4933,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1924,Z5980,Z1924,Z1924⟩,⟨(R u118 Z2777 118),(R Z6930 u75 75),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z332,Z3863,Z332,Z332⟩,⟨(R u89 Z1337 89),Z5286,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2136,(R Z6194 u74 74),Z2136,Z2136⟩,⟨(R (R Z3020 u51 51) u57 57),Z7085,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z654,Z4417,Z654,Z654⟩,⟨(R u32 Z1531 32),Z5550,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2318 u13 13),Z6400,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3207,(R Z7225 u74 74),Z3207,Z3207⟩⟩,⟨⟨Z936,Z4747,Z936,Z936⟩,⟨Z1723,Z5777,Z1723,Z1723⟩,⟨(R u48 Z2471 48),(R Z6751 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3451,(R Z7421 u13 13),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z187,Z3704,Z7816,Z187⟩,⟨(R u85 Z1175 85),Z5012,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1972,(R Z6036 u74 74),Z1972,Z1972⟩,⟨(R u55 Z2803 55),Z6965,(R u55 Z2803 55),(R u55 Z2803 55)⟩⟩,⟨⟨Z356,Z3981,Z356,Z356⟩,⟨(R u89 Z1401 89),Z5338,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2170,(R Z6238 u75 75),Z2170,Z2170⟩,⟨Z3052,Z7134,Z3052,Z3052⟩⟩,⟨⟨Z706,Z4537,Z706,Z706⟩,⟨(R u32 Z1574 32),Z5624,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2343,Z6557,Z2343,Z2343⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7293 u13 13) u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z986 u81 81),Z4783,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1761,Z5823,Z1761,Z1761⟩,⟨(R u49 Z2501 49),(R Z6790 u13 13),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3501,(R Z7473 u13 13),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z261,Z3769,Z261,Z261⟩,⟨(R u32 Z1221 32),Z5072,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),Z6089,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2930 113),Z7020,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4121,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u96 Z1445 96),Z5379,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2205,(R Z6298 u13 13),Z2205,Z2205⟩,⟨Z3108,Z7171,Z3108,Z3108⟩⟩,⟨⟨Z774,Z4653,Z774,Z774⟩,⟨(R u96 Z1606 96),Z5694,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2378 112),Z6646,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3333,(R Z7322 u75 75),Z3333,Z3333⟩⟩,⟨⟨Z1017,Z4861,Z1017,Z1017⟩,⟨Z1844,Z5853,Z1844,Z1844⟩,⟨(R u113 Z2556 113),Z6841,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3539,Z7525,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3632,Z7590,(R u65 Z71 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4911,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1886,Z5953,Z1886,Z1886⟩,⟨Z2675,(R (R Z6902 u13 13) u74 74),Z2675,Z2675⟩⟩,⟨⟨Z302,Z3848,Z302,Z302⟩,⟨(R u89 Z1299 89),Z5200,(R u89 Z1299 89),(R u89 Z1299 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6160,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2992,(R Z7066 u75 75),Z2992,Z2992⟩⟩,⟨⟨Z590,Z4293,Z590,Z590⟩,⟨(R u85 Z1506 85),Z5483,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2274 112),Z6350,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3155 u117 117),(R Z7202 u74 74),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z921,Z4732,Z921,Z921⟩,⟨(R u96 Z1651 96),Z5746,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),(R Z6732 u75 75),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3417,(R Z7401 u13 13),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z175,Z3660,Z7747,Z175⟩,⟨(R u85 Z1129 85),Z4939,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1951,Z6002,Z1951,Z1951⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z6938 u13 13),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z336,Z3869,Z336,Z336⟩,⟨Z1348,Z5297,Z1348,Z1348⟩,⟨Z2142,(R Z6206 u74 74),Z2142,Z2142⟩,⟨Z3030,Z7093,Z3030,Z3030⟩⟩,⟨⟨(R Z666 u69 69),Z4457,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1535 32),Z5563,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2328,Z6422,Z2328,Z2328⟩,⟨(R u55 Z3226 55),(R Z7251 u74 74),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4753,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5784,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2475 112),(R Z6762 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3456,(R Z7447 u13 13),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z191,Z3735,Z7840,Z191⟩,⟨(R u85 Z1188 85),Z5018,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u55 Z1993 55),(R Z6044 u13 13),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u55 (R Z2810 u51 51) 55),Z6993,(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩⟩,⟨⟨Z375,Z4021,Z375,Z375⟩,⟨(R u32 Z1414 32),Z5353,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2184 u74 74),(R Z6254 u75 75),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3077,Z7146,Z3077,Z3077⟩⟩,⟨⟨Z721,Z4572,Z721,Z721⟩,⟨(R u32 Z1578 32),Z5643,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2347,Z6568,Z2347,Z2347⟩,⟨Z3318,(R (R Z7300 u13 13) u75 75),Z3318,Z3318⟩⟩,⟨⟨Z991,Z4794,Z991,Z991⟩,⟨(R u35 (R (R Z1787 u3 3) u33 33) 35),Z5827,(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u35 (R (R Z1787 u3 3) u33 33) 35)⟩,⟨(R u113 Z2509 113),Z6798,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3508,(R Z7486 u13 13),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3793,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u96 Z1236 96),Z5089,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2047 48),(R Z6104 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 (R u89 Z2937 89) 113),(R (R Z7038 u13 13) u74 74),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z472,Z4181,Z472,Z472⟩,⟨(R u96 Z1452 96),Z5394,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2218,(R Z6318 u13 13),Z2218,Z2218⟩,⟨Z3115,(R (R Z7175 u74 74) u75 75),Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4673,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1630 32),Z5704,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2388 112),Z6664,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3341,(R Z7331 u75 75),Z3341,Z3341⟩⟩,⟨⟨Z1023,Z4867,Z1023,Z1023⟩,⟨Z1859,Z5857,Z1859,Z1859⟩,⟨(R u113 Z2605 113),Z6857,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3572,Z7539,Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3591,Z7546,(R u65 Z21 65)⟩,⟨Z1029,Z4880,Z1029,Z1029⟩,⟨(R Z1867 u99 99),Z5863,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2646,Z6867,Z2646,Z2646⟩⟩,⟨⟨Z290,Z3821,Z290,Z290⟩,⟨(R u96 Z1245 96),Z5132,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2064 112),Z6113,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2962,(R Z7046 u74 74),Z2962,Z2962⟩⟩,⟨⟨Z518,Z4221,Z518,Z518⟩,⟨(R (R (R Z1487 u13 13) u21 21) u25 25),Z5406,(R (R (R Z1487 u13 13) u21 21) u25 25),(R (R (R Z1487 u13 13) u21 21) u25 25)⟩,⟨(R (R Z2239 u75 75) u99 99),(R Z6326 u13 13),(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,⟨(R Z3126 u57 57),(R (R Z7186 u74 74) u75 75),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4692,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1637 32),Z5718,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2403 48),Z6708,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3373,(R Z7361 u75 75),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),Z3641,Z7609,(R (R Z139 u75 75) u99 99)⟩,⟨(R Z1116 u21 21),Z4921,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z1896 u33 33),(R Z5962 u74 74),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨Z2680,(R Z6914 u74 74),Z2680,Z2680⟩⟩,⟨⟨Z310,Z3855,Z310,Z310⟩,⟨(R u89 (R Z1306 u81 81) 89),Z5237,(R u89 (R Z1306 u81 81) 89),(R u89 (R Z1306 u81 81) 89)⟩,⟨Z2116,(R (R Z6174 u13 13) u74 74),Z2116,Z2116⟩,⟨Z2997,(R Z7074 u13 13),Z2997,Z2997⟩⟩,⟨⟨(R Z616 u75 75),Z4349,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u85 Z1512 85),Z5524,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2285 112),Z6374,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3165,(R Z7212 u74 74),Z3165,Z3165⟩⟩,⟨⟨Z927,Z4738,Z927,Z927⟩,⟨(R u96 Z1656 96),Z5764,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2457 48),Z6741,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3428,(R Z7409 u13 13),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z180,Z3672,Z7766,Z180⟩,⟨Z1138,Z4956,Z1138,Z1138⟩,⟨(R u118 Z1958 118),Z6020,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u55 Z2789 55),(R Z6945 u13 13),(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨(R Z347 u69 69),Z3876,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1381 u25 25),Z5317,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2154,(R Z6221 u74 74),Z2154,Z2154⟩,⟨Z3045,Z7101,Z3045,Z3045⟩⟩,⟨⟨Z689,Z4493,Z689,Z689⟩,⟨(R u96 Z1556 96),Z5576,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2334,Z6442,Z2334,Z2334⟩,⟨(R Z3262 u119 119),(R Z7271 u74 74),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z972,Z4774,Z972,Z972⟩,⟨Z1753,Z5797,Z1753,Z1753⟩,⟨(R u112 Z2480 112),(R Z6777 u75 75),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3489,(R Z7462 u13 13),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3760,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1209 32),Z5046,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2024 u99 99) u119 119),Z6064,(R (R Z2024 u99 99) u119 119),(R (R Z2024 u99 99) u119 119)⟩,⟨(R u118 Z2878 118),Z7000,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z385,Z4056,Z385,Z385⟩,⟨(R u32 Z1425 32),Z5363,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2189,(R Z6272 u75 75),Z2189,Z2189⟩,⟨Z3098,Z7155,Z3098,Z3098⟩⟩,⟨⟨(R Z747 u13 13),Z4625,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u96 Z1599 96),Z5668,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2361 48),Z6624,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3323,(R Z7307 u75 75),Z3323,Z3323⟩⟩,⟨⟨Z1005,Z4837,Z1005,Z1005⟩,⟨(R u35 Z1819 35),Z5834,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6810,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3527,Z7494,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3614,Z7554,(R u65 Z32 65)⟩,⟨Z1035,Z4902,Z1035,Z1035⟩,⟨Z1871,Z5868,Z1871,Z1871⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6884 u74 74),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R Z294 u69 69),Z3827,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u89 Z1284 89),Z5158,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u112 Z2071 112),Z6130,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7052 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4233,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5412,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u48 Z2248 48),(R Z6341 u13 13),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3132,(R (R Z7192 u13 13) u74 74),Z3132,Z3132⟩⟩,⟨⟨Z883,Z4705,Z883,Z883⟩,⟨(R u96 Z1644 96),Z5731,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2410 48),(R Z6716 u13 13),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3393,(R Z7377 u75 75),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z160,Z3647,Z7616,Z160⟩,⟨(R Z1121 u54 54),Z4927,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z5970 u13 13),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u118 Z2774 118),(R Z6925 u75 75),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z320,Z3860,Z320,Z320⟩,⟨(R Z1329 u25 25),Z5269,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2133,(R Z6182 u74 74),Z2133,Z2133⟩,⟨Z3006,(R Z7080 u13 13),Z3006,Z3006⟩⟩,⟨⟨Z648,Z4397,Z648,Z648⟩,⟨(R u32 Z1522 32),Z5543,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,Z6394,Z2295,Z2295⟩,⟨(R Z3184 u54 54),(R Z7219 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R Z932 u81 81),Z4744,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5774,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2465 48),Z6747,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3436,(R Z7416 u13 13),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z184,Z3699,Z7802,Z184⟩,⟨(R u55 Z1155 55),Z4992,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨Z1963,Z6030,Z1963,Z1963⟩,⟨(R u55 Z2797 55),Z6958,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨(R Z352 u69 69),Z3954,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1395,Z5335,Z1395,Z1395⟩,⟨Z2164,(R Z6230 u74 74),Z2164,Z2164⟩,⟨Z3049,Z7129,Z3049,Z3049⟩⟩,⟨⟨(R Z694 u13 13),Z4512,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1560 96),Z5586,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2340,Z6545,Z2340,Z2340⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7280 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z983 u81 81),Z4778,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1757,Z5813,Z1757,Z1757⟩,⟨(R u112 Z2484 112),(R Z6785 u13 13),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3496,(R Z7468 u13 13),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z255,Z3764,Z255,Z255⟩,⟨(R u32 Z1216 32),Z5063,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2029 u99 99) u119 119),Z6076,(R (R Z2029 u99 99) u119 119),(R (R Z2029 u99 99) u119 119)⟩,⟨(R u113 Z2924 113),Z7015,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z403,Z4101,Z403,Z403⟩,⟨(R u32 Z1432 32),Z5376,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2202,(R Z6292 u75 75),Z2202,Z2202⟩,⟨Z3104,Z7161,Z3104,Z3104⟩⟩,⟨⟨(R Z771 u75 75),Z4633,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1603 96),Z5684,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2375 112),Z6632,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3327,(R Z7317 u75 75),Z3327,Z3327⟩⟩,⟨⟨Z1014,Z4849,Z1014,Z1014⟩,⟨(R u35 Z1824 35),Z5849,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6816,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3533,Z7500,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3618,Z7565,(R u65 Z65 65)⟩,⟨Z1041,Z4906,Z1041,Z1041⟩,⟨Z1879,Z5872,Z1879,Z1879⟩,⟨Z2664,Z6894,Z2664,Z2664⟩⟩,⟨⟨(R Z298 u69 69),Z3832,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u89 Z1292 89),Z5189,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨Z2083,Z6144,Z2083,Z2083⟩,⟨Z2987,(R Z7060 u75 75),Z2987,Z2987⟩⟩,⟨⟨Z567,Z4285,Z567,Z567⟩,⟨(R u85 Z1501 85),Z5417,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2261 48),(R Z6346 u13 13),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3147,(R (R Z7199 u13 13) u74 74),Z3147,Z3147⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4721,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1648 96),Z5741,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2430 112),Z6728,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3399,(R Z7386 u75 75),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z172,Z3653,Z7631,Z172⟩,⟨(R u85 Z1126 85),Z4934,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1931,Z5990,Z1931,Z1931⟩,⟨(R u118 Z2778 118),(R Z6932 u13 13),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z333,Z3866,Z333,Z333⟩,⟨(R u89 Z1338 89),Z5288,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2138,(R Z6196 u74 74),Z2138,Z2138⟩,⟨(R (R Z3021 u51 51) u57 57),Z7087,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z656,Z4441,Z656,Z656⟩,⟨(R u32 Z1532 32),Z5560,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2319 u13 13),Z6410,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3211,(R Z7226 u74 74),Z3211,Z3211⟩⟩,⟨⟨Z941,Z4748,Z941,Z941⟩,⟨(R (R Z1734 u2 2) u33 33),Z5778,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2472 112),(R Z6754 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3452,(R Z7422 u13 13),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z188,Z3706,Z7817,Z188⟩,⟨(R u85 Z1177 85),Z5013,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1977,(R Z6038 u75 75),Z1977,Z1977⟩,⟨(R u55 Z2807 55),Z6968,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z357,Z3984,Z357,Z357⟩,⟨Z1404,Z5339,Z1404,Z1404⟩,⟨Z2176,(R Z6240 u75 75),Z2176,Z2176⟩,⟨Z3054,Z7135,Z3054,Z3054⟩⟩,⟨⟨(R Z718 u74 74),Z4549,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1575 32),Z5635,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2344,Z6560,Z2344,Z2344⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7294 u13 13) u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z988 u81 81),Z4786,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1762,Z5824,Z1762,Z1762⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R Z6791 u13 13),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3503,(R Z7476 u13 13),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z262,Z3771,Z262,Z262⟩,⟨(R u96 Z1229 96),Z5075,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),Z6090,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2933 113),Z7025,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4124,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1446 96),Z5381,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u35 Z2207 35),(R Z6300 u13 13),(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3109,Z7172,Z3109,Z3109⟩⟩,⟨⟨(R Z775 u75 75),Z4661,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1607 96),Z5695,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2385 112),Z6648,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3335,(R Z7324 u75 75),Z3335,Z3335⟩⟩,⟨⟨Z1018,Z4862,Z1018,Z1018⟩,⟨Z1856,Z5854,Z1856,Z1856⟩,⟨(R u113 Z2557 113),Z6845,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3540,Z7528,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3633,Z7594,(R Z87 u74 74)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4913,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1887,Z5954,Z1887,Z1887⟩,⟨Z2676,(R Z6904 u74 74),Z2676,Z2676⟩⟩,⟨⟨Z303,Z3849,Z303,Z303⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5207,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6164,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2993,(R Z7067 u75 75),Z2993,Z2993⟩⟩,⟨⟨Z591,Z4309,Z591,Z591⟩,⟨(R u85 Z1507 85),Z5505,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2275 112),Z6351,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3156 u117 117),(R Z7205 u74 74),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z922,Z4733,Z922,Z922⟩,⟨(R u96 Z1652 96),Z5747,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),Z6734,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3418,(R Z7403 u13 13),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z176,Z3663,Z7751,Z176⟩,⟨(R u118 (R u85 Z1130 85) 118),Z4942,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u118 Z1953 118),Z6004,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R Z6939 u13 13),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z343,Z3870,Z343,Z343⟩,⟨Z1351,Z5302,Z1351,Z1351⟩,⟨Z2144,(R Z6208 u74 74),Z2144,Z2144⟩,⟨Z3041,Z7094,Z3041,Z3041⟩⟩,⟨⟨(R Z668 u69 69),Z4461,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1546 96),Z5564,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2329,Z6424,Z2329,Z2329⟩,⟨(R Z3258 u119 119),(R Z7255 u74 74),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4758,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨Z1749,Z5785,Z1749,Z1749⟩,⟨(R u112 Z2476 112),(R Z6763 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3460,(R Z7450 u13 13),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z192,Z3741,Z7852,Z192⟩,⟨(R Z1199 u119 119),Z5019,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u55 (R u35 Z1994 35) 55),Z6046,(R u55 (R u35 Z1994 35) 55),(R u55 (R u35 Z1994 35) 55)⟩,⟨(R u55 (R Z2813 u51 51) 55),Z6994,(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩⟩,⟨⟨Z377,Z4029,Z377,Z377⟩,⟨(R u32 Z1418 32),Z5357,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2185 u74 74),(R Z6264 u75 75),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3078,Z7149,Z3078,Z3078⟩⟩,⟨⟨(R Z723 u74 74),Z4596,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1579 32),Z5646,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2350 48),Z6602,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3319,(R (R Z7301 u13 13) u75 75),Z3319,Z3319⟩⟩,⟨⟨Z992,Z4798,Z992,Z992⟩,⟨(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),Z5828,(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51)⟩,⟨(R u113 Z2512 113),Z6799,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3510,(R Z7487 u13 13),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z285,Z3794,Z285,Z285⟩,⟨(R u96 Z1238 96),Z5095,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2048 48),(R Z6106 u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z7039 u74 74),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z475,Z4193,Z475,Z475⟩,⟨(R u96 Z1456 96),Z5395,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2227,(R Z6319 u13 13),Z2227,Z2227⟩,⟨Z3119,(R (R Z7180 u74 74) u75 75),Z3119,Z3119⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4676,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1631 32),Z5706,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2389 112),Z6668,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3351,(R Z7354 u75 75),Z3351,Z3351⟩⟩,⟨⟨Z1024,Z4869,Z1024,Z1024⟩,⟨Z1860,Z5859,Z1860,Z1860⟩,⟨(R u113 Z2616 113),Z6860,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3574,Z7540,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3594,Z7549,(R u65 Z23 65)⟩,⟨Z1030,Z4885,Z1030,Z1030⟩,⟨(R Z1868 u99 99),Z5864,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2647,Z6868,Z2647,Z2647⟩⟩,⟨⟨Z291,Z3823,Z291,Z291⟩,⟨(R u96 Z1247 96),Z5137,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2065 112),Z6114,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2965,(R Z7047 u74 74),Z2965,Z2965⟩⟩,⟨⟨Z519,Z4225,Z519,Z519⟩,⟨(R (R Z1488 u21 21) u25 25),Z5407,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R (R Z2240 u75 75) u99 99),(R Z6328 u13 13),(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,⟨(R Z3127 u57 57),(R (R Z7187 u74 74) u75 75),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4693,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1639 32),Z5726,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2405 48),Z6712,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3375,(R Z7370 u75 75),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3642,Z7610,Z141⟩,⟨(R (R Z1117 u21 21) u54 54),Z4922,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R Z1897 u33 33),(R Z5964 u74 74),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u55 (R u49 Z2692 49) 55),(R Z6915 u74 74),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩⟩,⟨⟨Z314,Z3856,Z314,Z314⟩,⟨Z1307,Z5240,Z1307,Z1307⟩,⟨Z2125,(R (R Z6176 u13 13) u74 74),Z2125,Z2125⟩,⟨Z2998,(R Z7075 u13 13),Z2998,Z2998⟩⟩,⟨⟨(R Z617 u74 74),Z4365,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1519,Z5526,Z1519,Z1519⟩,⟨(R u112 Z2286 112),Z6378,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3177,(R Z7213 u74 74),Z3177,Z3177⟩⟩,⟨⟨Z928,Z4741,Z928,Z928⟩,⟨(R u96 Z1657 96),Z5765,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2458 48),Z6742,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3430,(R Z7410 u13 13),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z181,Z3675,Z7767,Z181⟩,⟨(R u118 Z1139 118),Z4959,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1959,Z6022,Z1959,Z1959⟩,⟨(R u55 Z2790 55),Z6946,(R u55 Z2790 55),(R u55 Z2790 55)⟩⟩,⟨⟨(R Z348 u69 69),Z3877,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1382 u25 25),Z5330,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2156,(R Z6224 u74 74),Z2156,Z2156⟩,⟨Z3046,Z7104,Z3046,Z3046⟩⟩,⟨⟨Z690,Z4501,Z690,Z690⟩,⟨(R u96 Z1557 96),Z5581,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2336,Z6444,Z2336,Z2336⟩,⟨Z3264,(R Z7272 u74 74),Z3264,Z3264⟩⟩,⟨⟨Z979,Z4775,Z979,Z979⟩,⟨Z1754,Z5798,Z1754,Z1754⟩,⟨(R u112 Z2481 112),(R Z6779 u13 13),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3491,(R Z7465 u13 13),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z247,Z3761,Z247,Z247⟩,⟨(R u32 Z1210 32),Z5053,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R Z2025 u99 99),Z6073,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u118 Z2879 118),Z7010,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z386,Z4089,Z386,Z386⟩,⟨(R u32 Z1426 32),Z5369,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u35 Z2191 35),(R Z6284 u75 75),(R u35 Z2191 35),(R u35 Z2191 35)⟩,⟨Z3100,Z7156,Z3100,Z3100⟩⟩,⟨⟨(R Z748 u13 13),Z4628,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨(R u96 Z1600 96),Z5669,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2362 48),Z6628,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3324,(R Z7310 u75 75),Z3324,Z3324⟩⟩,⟨⟨Z1010,Z4839,Z1010,Z1010⟩,⟨(R u35 Z1820 35),Z5836,(R u35 Z1820 35),(R u35 Z1820 35)⟩,⟨(R u113 Z2550 113),Z6811,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3528,Z7495,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3615,Z7555,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1036,Z4903,Z1036,Z1036⟩,⟨Z1873,Z5869,Z1873,Z1873⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6886 u13 13),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R Z295 u69 69),Z3828,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u89 Z1286 89),Z5167,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u112 Z2073 112),Z6132,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7054 u75 75),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4245,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1498 89),Z5413,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2254 48),(R Z6342 u13 13),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3134,(R (R Z7194 u13 13) u74 74),Z3134,Z3134⟩⟩,⟨⟨Z894,Z4713,Z894,Z894⟩,⟨(R u96 Z1645 96),Z5738,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2411 48),Z6721,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3394,(R Z7380 u75 75),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z161,Z3649,Z7617,Z161⟩,⟨(R u85 Z1122 85),Z4928,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5974,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u118 Z2775 118),(R Z6926 u75 75),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R Z321 u3 3),Z3861,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1333,Z5272,Z1333,Z1333⟩,⟨Z2134,(R Z6184 u74 74),Z2134,Z2134⟩,⟨Z3009,(R Z7081 u13 13),Z3009,Z3009⟩⟩,⟨⟨Z650,Z4401,Z650,Z650⟩,⟨(R u32 Z1523 32),Z5547,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2300,Z6396,Z2300,Z2300⟩,⟨(R u118 Z3189 118),(R Z7220 u74 74),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z933 u81 81),Z4745,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5775,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2467 48),(R (R Z6748 u74 74) u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3437,(R Z7417 u13 13),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z185,Z3701,Z7805,Z185⟩,⟨(R u55 Z1167 55),Z5001,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z1968,Z6032,Z1968,Z1968⟩,⟨(R u55 Z2801 55),Z6961,(R u55 Z2801 55),(R u55 Z2801 55)⟩⟩,⟨⟨Z353,Z3973,Z353,Z353⟩,⟨(R u89 Z1397 89),Z5336,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2165,(R (R Z6234 u13 13) u75 75),Z2165,Z2165⟩,⟨Z3050,Z7130,Z3050,Z3050⟩⟩,⟨⟨(R Z695 u13 13),Z4525,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1561 96),Z5591,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2341,Z6546,Z2341,Z2341⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7291 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z984 u81 81),Z4779,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1759,Z5815,Z1759,Z1759⟩,⟨(R u112 Z2485 112),(R Z6786 u13 13),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3498,(R Z7471 u13 13),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z256,Z3765,Z256,Z256⟩,⟨(R u32 Z1218 32),Z5066,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2032 48),Z6078,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2927 113),Z7016,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z404,Z4113,Z404,Z404⟩,⟨(R u96 Z1440 96),Z5377,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u35 Z2203 35),(R Z6294 u13 13),(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z3105,Z7162,Z3105,Z3105⟩⟩,⟨⟨(R Z772 u75 75),Z4645,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1604 96),Z5687,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2376 112),Z6641,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3328,(R Z7318 u75 75),Z3328,Z3328⟩⟩,⟨⟨Z1015,Z4859,Z1015,Z1015⟩,⟨(R u35 Z1828 35),Z5851,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6817,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3536,Z7523,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3619,Z7566,(R u65 Z67 65)⟩,⟨(R u85 Z1070 85),Z4907,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1880,(R Z5887 u74 74),Z1880,Z1880⟩,⟨Z2669,Z6895,Z2669,Z2669⟩⟩,⟨⟨Z299,Z3842,Z299,Z299⟩,⟨(R u89 Z1293 89),Z5192,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2084,Z6146,Z2084,Z2084⟩,⟨Z2988,(R Z7061 u75 75),Z2988,Z2988⟩⟩,⟨⟨Z573,Z4288,Z573,Z573⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5430,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u112 Z2269 112),(R Z6348 u13 13),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3152 u117 117),(R (R Z7200 u13 13) u74 74),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4725,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1649 96),Z5742,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),Z6730,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3412,(R Z7397 u75 75),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z173,Z3654,Z7632,Z173⟩,⟨(R u85 Z1127 85),Z4935,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z1948 u54 54),Z5992,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 Z2779 118),(R Z6933 u13 13),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z334,Z3867,Z334,Z334⟩,⟨(R u89 Z1340 89),Z5289,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2139,(R Z6202 u74 74),Z2139,Z2139⟩,⟨(R (R Z3023 u51 51) u57 57),Z7088,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z660,Z4445,Z660,Z660⟩,⟨(R u32 Z1533 32),Z5561,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2326,Z6412,Z2326,Z2326⟩,⟨(R u55 Z3222 55),(R Z7249 u74 74),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R Z958 u51 51),Z4749,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5779,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2473 112),(R Z6757 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3454,(R Z7445 u13 13),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z189,Z3710,Z7820,Z189⟩,⟨(R u85 Z1185 85),Z5014,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u55 (R u35 Z1989 35) 55),(R Z6040 u75 75),(R u55 (R u35 Z1989 35) 55),(R u55 (R u35 Z1989 35) 55)⟩,⟨(R u55 (R Z2808 u51 51) 55),Z6969,(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩⟩,⟨⟨Z366,Z3993,Z366,Z366⟩,⟨(R Z1411 u75 75),Z5342,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2179,(R Z6242 u75 75),Z2179,Z2179⟩,⟨Z3074,Z7136,Z3074,Z3074⟩⟩,⟨⟨(R Z719 u74 74),Z4560,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1576 32),Z5637,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2345,Z6562,Z2345,Z2345⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7297 u13 13) u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z989,Z4789,Z989,Z989⟩,⟨Z1763,Z5825,Z1763,Z1763⟩,⟨(R u113 Z2506 113),(R Z6792 u13 13),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3505,(R Z7477 u13 13),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z263,Z3773,Z263,Z263⟩,⟨(R u96 Z1232 96),Z5078,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),Z6094,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 (R u89 Z2934 89) 113),Z7026,(R u113 (R u89 Z2934 89) 113),(R u113 (R u89 Z2934 89) 113)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4161,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u96 Z1450 96),Z5391,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2208,(R Z6310 u13 13),Z2208,Z2208⟩,⟨Z3113,(R (R (R Z7173 u13 13) u74 74) u75 75),Z3113,Z3113⟩⟩,⟨⟨Z777,Z4665,Z777,Z777⟩,⟨(R u96 Z1608 96),Z5697,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2386 112),Z6652,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3337,(R Z7325 u75 75),Z3337,Z3337⟩⟩,⟨⟨Z1019,Z4865,Z1019,Z1019⟩,⟨Z1857,Z5855,Z1857,Z1857⟩,⟨(R u113 Z2558 113),Z6846,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3542,Z7529,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3635,Z7595,(R u65 Z115 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4915,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1891,Z5956,Z1891,Z1891⟩,⟨Z2677,(R Z6907 u74 74),Z2677,Z2677⟩⟩,⟨⟨Z304,Z3850,Z304,Z304⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5221,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6168,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2994,(R Z7068 u13 13),Z2994,Z2994⟩⟩,⟨⟨Z611,Z4337,Z611,Z611⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5508,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R u112 Z2279 112),Z6352,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3157 u117 117),(R Z7207 u74 74),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z923,Z4734,Z923,Z923⟩,⟨(R u96 Z1653 96),Z5749,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2435 112),Z6735,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3420,(R Z7404 u13 13),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z177,Z3665,Z7752,Z177⟩,⟨(R u118 (R u85 Z1131 85) 118),Z4944,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1955,Z6006,Z1955,Z1955⟩,⟨(R u118 (R Z2783 u117 117) 118),(R Z6940 u13 13),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z344,Z3873,Z344,Z344⟩,⟨(R Z1359 u74 74),Z5309,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2145,(R Z6209 u74 74),Z2145,Z2145⟩,⟨Z3042,Z7097,Z3042,Z3042⟩⟩,⟨⟨(R Z669 u69 69),Z4465,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u96 Z1547 96),Z5565,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2330,Z6426,Z2330,Z2330⟩,⟨(R Z3259 u119 119),(R Z7256 u74 74),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z967,Z4768,Z967,Z967⟩,⟨Z1750,Z5787,Z1750,Z1750⟩,⟨(R u112 Z2477 112),(R (R Z6764 u13 13) u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3465,(R Z7451 u13 13),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z193,Z3756,Z193,Z193⟩,⟨Z1201,Z5020,Z1201,Z1201⟩,⟨(R u55 (R u35 Z1996 35) 55),Z6048,(R u55 (R u35 Z1996 35) 55),(R u55 (R u35 Z1996 35) 55)⟩,⟨Z2840,Z6995,Z2840,Z2840⟩⟩,⟨⟨Z378,Z4045,Z378,Z378⟩,⟨(R u32 Z1419 32),Z5359,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2186 u74 74),(R Z6266 u75 75),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3080,Z7150,Z3080,Z3080⟩⟩,⟨⟨Z724,Z4601,Z724,Z724⟩,⟨(R u32 Z1580 32),Z5649,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),Z6604,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3320,(R (R Z7304 u13 13) u75 75),Z3320,Z3320⟩⟩,⟨⟨Z993,Z4812,Z993,Z993⟩,⟨(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),Z5830,(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51)⟩,⟨(R u113 Z2513 113),Z6804,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3512,(R Z7488 u13 13),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z287,Z3799,Z287,Z287⟩,⟨(R u96 Z1241 96),Z5105,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2050 48),(R Z6108 u75 75),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2946,(R Z7040 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z478,Z4197,Z478,Z478⟩,⟨(R u96 Z1457 96),Z5403,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2236 u99 99),(R Z6320 u13 13),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3120,(R (R Z7181 u74 74) u75 75),Z3120,Z3120⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4677,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1633 32),Z5707,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2390 112),Z6672,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3352,(R Z7355 u75 75),Z3352,Z3352⟩⟩,⟨⟨Z1025,Z4877,Z1025,Z1025⟩,⟨Z1864,Z5860,Z1864,Z1864⟩,⟨(R (R Z2626 u99 99) u119 119),Z6861,(R (R Z2626 u99 99) u119 119),(R (R Z2626 u99 99) u119 119)⟩,⟨Z3575,Z7543,Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36780 ok36780)
