import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s27613 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 1116988373153112110) (lf 286731) (lf 286731)) (node (lf 7583703085) (lf 7453367389375915655182) (lf 7583703085) (lf 7583703085)) (lf 8929188018558074372242) (lf 1144052860663513274)) (node (node (lf 112711552868493) (lf 1144050653250650179) (lf 112711552868493) (lf 112711552868493)) (node (lf 16980091067) (lf 135250937036836) (lf 16980091067) (lf 16980091067)) (lf 104576584825608357357961290) (lf 3211559)) (node (node (lf 204809) (lf 7748263089678137262088) (lf 204809) (lf 204809)) (node (lf 118211393167559) (lf 1654858) (lf 118211393167559) (lf 118211393167559)) (lf 1990885) (lf 3309941)) (node (node (lf 1324087980348203042) (lf 7305604284502109274124) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 12249052440094493458444) (lf 137452510462026) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 2007157) (lf 783712100156727324))) (node (node (node (lf 882795696314450053) (lf 927841584031490102) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 134702591025317) (lf 9076743918260092289038) (lf 134702591025317) (lf 134702591025317)) (lf 134705007206597) (lf 140204310257855)) (node (node (lf 43433863667727) (lf 6641539518842936737816) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819292319) (lf 134151425392676) (lf 12819292319) (lf 12819292319)) (lf 138003407790235) (lf 3342661)) (node (node (lf 120409073868947) (lf 7748380183268449107976) (lf 120409073868947) (lf 120409073868947)) (node (lf 40136939708425) (lf 135256305746036) (lf 40136939708425) (lf 40136939708425)) (lf 16577781959) (lf 3506559)) (node (node (lf 57727112224777) (lf 134149814779916) (lf 57727112224777) (lf 57727112224777)) (lf 5302214727) (lf 2023543) (lf 783713201077731358))) (node (node (node (lf 92918464454789) (lf 1080973869248479299) (lf 92918464454789) (lf 92918464454789)) (node (lf 135252279746726) (lf 111061009776666) (lf 135252279746726) (lf 135252279746726)) (lf 135804653068499) (lf 3350935)) (node (node (lf 1187857) (lf 9150404799263056248856) (lf 1187857) (lf 1187857)) (node (lf 581699) (lf 7453376409769309945894) (lf 581699) (lf 581699)) (lf 14832804045) (lf 3195219)) (node (node (lf 2080595983) (lf 8560181037701221892104) (lf 2080595983) (lf 2080595983)) (node (lf 114912455598217) (lf 9076743947946906239044) (lf 114912455598217) (lf 114912455598217)) (lf 132506789159081) (lf 963849490866135056)) (node (node (lf 8560118009301034123428) (lf 115458116829196) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 999913480378728590) (lf 140204310192311) (lf 1116979577059827742))) (node (node (node (lf 1155085) (lf 1144030862041055299) (lf 1155085) (lf 1155085)) (node (lf 9150418326558640242840) (lf 9224263834251578359834) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 14564384981) (lf 3326229)) (node (node (lf 14094123155) (lf 7822230222052832739358) (lf 14094123155) (lf 14094123155)) (node (lf 125908377215173) (lf 111063828348996) (lf 125908377215173) (lf 125908377215173)) (lf 17114587351) (lf 3260771)) (node (node (lf 1315075283132653602) (lf 134149546344456) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 58829979639883) (lf 115462009143366) (lf 58829979639883) (lf 58829979639883)) (lf 1648379043382935598) (lf 900803493190197272)) (node (node (lf 12684992653) (lf 7748371179367729233934) (lf 12684992653) (lf 12684992653)) (lf 14027399313) (lf 136905775325369) (lf 1144006672784883747)))) (node (node (node (node (lf 1204357) (lf 819754091852234787) (lf 1204357) (lf 1204357)) (node (lf 11879702697) (lf 9002893891570336563214) (lf 11879702697) (lf 11879702697)) (lf 5973385299) (lf 14020088513050675216444)) (node (node (lf 774704907479523460) (lf 6420151563962208682000) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12684992669) (lf 8560172045895129923620) (lf 12684992669) (lf 12684992669)) (lf 138003542139083) (lf 3326247)) (node (node (lf 14497022105) (lf 8559928836122088685576) (lf 14497022105) (lf 14497022105)) (node (lf 118210990497927) (lf 127557442535506) (lf 118210990497927) (lf 118210990497927)) (lf 1990851) (lf 3309943)) (node (node (lf 127004935774343) (lf 90169349013516) (lf 127004935774343) (lf 127004935774343)) (node (lf 112713566560397) (lf 9003056058540317540434) (lf 112713566560397) (lf 112713566560397)) (lf 68727329169461) (lf 900805692213190684))) (node (node (node (lf 11208351879) (lf 1116992771199516707) (lf 11208351879) (lf 11208351879)) (node (lf 134152768102564) (lf 9224416950041839468558) (lf 134152768102564) (lf 134152768102564)) (lf 1098999269653364932) (lf 140204511576254)) (node (node (lf 96216999387271) (lf 7379454317788934766616) (lf 96216999387271) (lf 96216999387271)) (node (lf 17114325151) (lf 111061815083046) (lf 17114325151) (lf 17114325151)) (lf 9224371956933029609626) (lf 3260743)) (node (node (lf 981886983818403986) (lf 111059801817096) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 99135754491495030974873608) (lf 7748524331441874059332) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 1908841) (lf 711647908310794256)) (node (node (lf 92919941079177) (lf 8560172032700990390284) (lf 92919941079177) (lf 92919941079177)) (lf 5302181903) (lf 69826975031351) (lf 819741997224189982))) (node (node (node (lf 6198790635083801870468) (lf 1144024264971190339) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3825639449) (lf 134150754304026) (lf 3825639449) (lf 3825639449)) (lf 1108007568621101266) (lf 3178761)) (node (node (lf 79724190736521) (lf 7822176177757792567324) (lf 79724190736521) (lf 79724190736521)) (node (lf 1630403) (lf 7748542329347709157414) (lf 1630403) (lf 1630403)) (lf 14832738461) (lf 3342675)) (node (node (lf 105014032031887) (lf 9224263824355973709832) (lf 105014032031887) (lf 105014032031887)) (node (lf 128107668906121) (lf 9076843027138708570180) (lf 128107668906121) (lf 128107668906121)) (lf 8855486620552901755048) (lf 1116971880478433296)) (node (node (lf 8560118009301034107016) (lf 9224416948942327840780) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 7583965261) (lf 9150697582724241866934) (lf 1144001175226966046))) (node (node (node (lf 42334217674763) (lf 1080983764853276707) (lf 42334217674763) (lf 42334217674763)) (node (lf 12819325083) (lf 135250265948186) (lf 12819325083) (lf 12819325083)) (lf 14564368585) (lf 3326231)) (node (node (lf 5704687645) (lf 7822320299542938452008) (lf 5704687645) (lf 5704687645)) (node (lf 125907840311429) (lf 134153572876356) (lf 125907840311429) (lf 125907840311429)) (lf 17114587295) (lf 3309929)) (node (node (lf 95119098552453) (lf 78074720927756) (lf 95119098552453) (lf 95119098552453)) (node (lf 99740291233317385855918146) (lf 134153707094086) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 132506789224625) (lf 963853888912646168)) (node (node (lf 11879702695) (lf 7748380186566983991310) (lf 11879702695) (lf 11879702695)) (lf 1522266157712302146) (lf 1121531563521802424) (lf 1144008871808360492)))) (node (node (node (node (lf 1597587) (lf 954862082686738484) (lf 1597587) (lf 1597587)) (node (lf 11879686289) (lf 7748524301755060109326) (lf 11879686289) (lf 11879686289)) (lf 7852433491) (lf 139105000128732)) (node (node (lf 918828892453707908) (lf 7379481334988652527632) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1564735) (lf 7748542328248197529636) (lf 1564735) (lf 1564735)) (lf 138003676356819) (lf 3350935)) (node (node (lf 10404368998033204142090) (lf 84671522357256) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 127008023044231) (lf 137453047332946) (lf 127008023044231) (lf 127008023044231)) (lf 15638241445) (lf 3187075)) (node (node (lf 1035927981531660455) (lf 91268860657676) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 990906280989769924) (lf 135254024044626) (lf 990906280989769924) (lf 990906280989769924)) (lf 136905641074869) (lf 981870486714081308))) (node (node (node (lf 22541666230281) (lf 1144014369366392867) (lf 22541666230281) (lf 22541666230281)) (node (lf 7986421815) (lf 9224470993237368012814) (lf 7986421815) (lf 7986421815)) (lf 5839151175) (lf 3195139)) (node (node (lf 96217938911367) (lf 7379481339386699038744) (lf 96217938911367) (lf 96217938911367)) (node (lf 1564857) (lf 134151559610406) (lf 1564857) (lf 1564857)) (lf 8389369947) (lf 3457353)) (node (node (lf 10478164998020038606860) (lf 134149546344456) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 128106595147973) (lf 7748542345840383574084) (lf 128106595147973) (lf 128106595147973)) (lf 66527500509225) (lf 783705504496336912)) (node (node (lf 128105521160359) (lf 7453376395475658784780) (lf 128105521160359) (lf 128105521160359)) (lf 114912858267791) (lf 1684415537855774774) (lf 927828389891956766))) (node (node (node (lf 7379454317793767399558) (lf 1080977167783411747) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 12416639129) (lf 8560172040397571784730) (lf 12416639129) (lf 12416639129)) (lf 1777753) (lf 3244301)) (node (node (lf 114908697043081) (lf 7527091322972686172188) (lf 114908697043081) (lf 114908697043081)) (node (lf 46734412161093) (lf 8560235097389424853030) (lf 46734412161093) (lf 46734412161093)) (lf 8523604059) (lf 3375457)) (node (node (lf 104464276209806) (lf 9076707886164538376200) (lf 104464276209806) (lf 104464276209806)) (node (lf 8560262138234951729288) (lf 9076897070334237114436) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1007723) (lf 1143993478645571600)) (node (node (lf 1523884) (lf 7231817309306648477710) (lf 1523884) (lf 1523884)) (lf 14027448525) (lf 66528440393833) (lf 900812289283219496))) (node (node (node (lf 42334217805837) (lf 1117024657037197347) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094074925) (lf 7453232293481722200100) (lf 4094074925) (lf 4094074925)) (lf 14564270233) (lf 3490077)) (node (node (lf 3691241497) (lf 7822239241346715402292) (lf 3691241497) (lf 3691241497)) (node (lf 8412634141899923931268) (lf 115462009143366) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1827025) (lf 3309935)) (node (node (lf 810742502202318980) (lf 7748272099076415275020) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 120410416455883) (lf 115462277578826) (lf 120410416455883) (lf 120410416455883)) (lf 132506722107568) (lf 1116976278524944408)) (node (node (lf 11745419407) (lf 111060204470286) (lf 11745419407) (lf 11745419407)) (lf 118211795902611) (lf 69827377979483) (lf 900815587818102830)))) (node (node (node (node (lf 13221568645) (lf 1080962874132160564) (lf 13221568645) (lf 13221568645)) (node (lf 16174686353) (lf 8560199055398266290190) (lf 16174686353) (lf 16174686353)) (lf 121510330785989) (lf 2089087)) (node (node (lf 25840603766799) (lf 6715317487938654404632) (lf 25840603766799) (lf 25840603766799)) (node (lf 12819325103) (lf 9076707901557701165092) (lf 12819325103) (lf 12819325103)) (lf 138003676356763) (lf 3178821)) (node (node (lf 120407060603027) (lf 7748371176069194350600) (lf 120407060603027) (lf 120407060603027)) (node (lf 8486466154191170060422) (lf 137454523727976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1099005867796758692) (lf 3416479)) (node (node (lf 1384489) (lf 111060070252556) (lf 1384489) (lf 1384489)) (node (lf 990906280989720716) (lf 137455463252086) (lf 990906280989720716) (lf 990906280989720716)) (lf 9298276040563618382004) (lf 1134992876326379548))) (node (node (node (lf 1188972293469110281) (lf 927851479636181027) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 135802505322663) (lf 91269800181786) (lf 135802505322663) (lf 135802505322663)) (lf 119311441748167) (lf 3260675)) (node (node (lf 927828394321764486) (lf 7822230218754297856024) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1515697) (lf 7748515307749944885286) (lf 1515697) (lf 1515697)) (lf 14832853205) (lf 3293515)) (node (node (lf 120958896808090) (lf 8560172030501967134728) (lf 120958896808090) (lf 120958896808090)) (node (lf 128107668906183) (lf 9076707919149887209540) (lf 128107668906183) (lf 128107668906183)) (lf 1621361843598065704) (lf 900799095143686160)) (node (node (lf 128105521160357) (lf 9076689873965052117004) (lf 128105521160357) (lf 128105521160357)) (lf 122609439662223) (lf 136905775308983) (lf 981871586225446942))) (node (node (node (lf 5033271307) (lf 1144027563506122787) (lf 5033271307) (lf 5033271307)) (node (lf 16711622837) (lf 7453376403172240179226) (lf 16711622837) (lf 16711622837)) (lf 5973401625) (lf 3457297)) (node (node (lf 936845489248256140) (lf 9150539909450900865052) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1459212463857246274) (lf 134151559610406) (lf 1459212463857246274) (lf 1459212463857246274)) (lf 14967070927) (lf 3539297)) (node (node (lf 303139) (lf 9076743914961557405704) (lf 303139) (lf 303139)) (node (lf 50033081294923) (lf 111063962566726) (lf 50033081294923) (lf 50033081294923)) (lf 8523751503) (lf 810731499300347928)) (node (node (lf 11879686309) (lf 84671925010446) (lf 11879686309) (lf 11879686309)) (lf 14027432137) (lf 136905775554777) (lf 1080956277062172707))) (node (node (node (lf 9887797121271134789642) (lf 1144046255204073507) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 8389107741) (lf 115459727441956) (lf 8389107741) (lf 8389107741)) (lf 67626072694859) (lf 3260709)) (node (node (lf 152837887868952) (lf 8855392028460266979400) (lf 152837887868952) (lf 152837887868952)) (node (lf 12027664488512367419458) (lf 135253218738246) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 122060556402896) (lf 3482023)) (node (node (lf 1026919682631049348) (lf 9224011624975863758860) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 119860593516738) (lf 9003056054142271029322) (lf 119860593516738) (lf 119860593516738)) (lf 16846348531) (lf 1143997876692082712)) (node (node (lf 3288719377) (lf 134149948997646) (lf 3288719377) (lf 3288719377)) (lf 120410953375891) (lf 140204713140443) (lf 963865983540813870))))) (node (node (node (node (node (lf 548875) (lf 1135002771930857507) (lf 548875) (lf 548875)) (node (lf 7583703081) (lf 7748515294555805351950) (lf 7583703081) (lf 7583703081)) (lf 8929206032956583854226) (lf 1144052860663316666)) (node (node (lf 95118293049477) (lf 1144052852273938467) (lf 95118293049477) (lf 95118293049477)) (node (lf 12685058221) (lf 137449960325156) (lf 12685058221) (lf 12685058221)) (lf 121510733439179) (lf 3227943)) (node (node (lf 119309428007049) (lf 76974940848136) (lf 119309428007049) (lf 119309428007049)) (node (lf 127007486189767) (lf 134153975529546) (lf 127007486189767) (lf 127007486189767)) (lf 1876163) (lf 3211639)) (node (node (lf 100617059377319) (lf 7748326142271943819276) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912724082885) (lf 9076897073632771997770) (lf 114912724082885) (lf 114912724082885)) (lf 68727597867093) (lf 810733698323603484))) (node (node (node (lf 9597689991) (lf 954863182198366262) (lf 9597689991) (lf 9597689991)) (node (lf 103366442524836) (lf 9224317870850037137422) (lf 103366442524836) (lf 103366442524836)) (lf 990910679573217476) (lf 140204511772894)) (node (node (lf 9961448981879765196810) (lf 7600770210677578252312) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 17114325175) (lf 137449960325156) (lf 17114325175) (lf 17114325175)) (lf 9224371956933029675210) (lf 3162439)) (node (node (lf 837756402579759250) (lf 91268592222216) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 57729259986953) (lf 137455329034356) (lf 57729259986953) (lf 57729259986953)) (lf 16577781927) (lf 684626310546522128)) (node (node (lf 89462576903014139050622984) (lf 135249326424076) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 43435743043599) (lf 69827109511255) (lf 810734797835231262))) (node (node (node (lf 110512261111941) (lf 1117002666804314147) (lf 110512261111941) (lf 110512261111941)) (node (lf 135252682399910) (lf 115459056353306) (lf 135252682399910) (lf 135252682399910)) (lf 135804116164807) (lf 3449251)) (node (node (lf 9346855575561) (lf 9371765728147973521432) (lf 9346855575561) (lf 9346855575561)) (node (lf 614467) (lf 7748524314949199642662) (lf 614467) (lf 614467)) (lf 16980353237) (lf 3227987)) (node (node (lf 4228112411) (lf 108860778528776) (lf 4228112411) (lf 4228112411)) (node (lf 128107668906181) (lf 9224317900536851087428) (lf 128107668906181) (lf 128107668906181)) (lf 136904835670185) (lf 963849490866397200)) (node (node (lf 8560081976655523119240) (lf 9076743917160580661260) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 999913480378695822) (lf 9372063017957968363734) (lf 1116979577060089886))) (node (node (node (lf 15944059559947) (lf 1080981565829988419) (lf 15944059559947) (lf 15944059559947)) (node (lf 1531963) (lf 111061009776666) (lf 1531963) (lf 1531963)) (lf 14564384969) (lf 3211543)) (node (node (lf 3557007385) (lf 7896017198347805163550) (lf 3557007385) (lf 3557007385)) (node (lf 117111478853765) (lf 115461874925636) (lf 117111478853765) (lf 117111478853765)) (lf 14967038111) (lf 3309923)) (node (node (lf 1315079681179164706) (lf 137448081276936) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 50033081278475) (lf 9002956972751445442630) (lf 50033081278475) (lf 50033081278475)) (lf 1648386739964330030) (lf 918817891967852568)) (node (node (lf 846773498580074636) (lf 90169483231246) (lf 846773498580074636) (lf 846773498580074636)) (lf 16174948497) (lf 136905641238745) (lf 1144006672785104936)))) (node (node (node (node (lf 1597573) (lf 819754092724666420) (lf 1597573) (lf 1597573)) (node (lf 11879702673) (lf 9076680867865308987406) (lf 11879702673) (lf 11879702673)) (lf 6241820755) (lf 1711436586065559612)) (node (node (lf 918820095555379332) (lf 7600743184681767469072) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16980091053) (lf 107763145932836) (lf 16980091053) (lf 16980091053)) (lf 121510733373595) (lf 3424553)) (node (node (lf 118759605084296) (lf 9224011622776840503304) (lf 118759605084296) (lf 118759605084296)) (node (lf 127008023109831) (lf 1720402) (lf 127008023109831) (lf 127008023109831)) (lf 133056343867586) (lf 3408249)) (node (node (lf 100617059360903) (lf 7748371178268217606156) (lf 100617059360903) (lf 100617059360903)) (node (lf 121509793849485) (lf 9076843034835289964626) (lf 121509793849485) (lf 121509793849485)) (lf 1675405039931916340) (lf 900805692213452828))) (node (node (node (lf 13355835527) (lf 1116992771199623222) (lf 13355835527) (lf 13355835527)) (node (lf 134153036538020) (lf 134149948997646) (lf 134153036538020) (lf 134153036538020)) (lf 1098999269854716100) (lf 140204243140798)) (node (node (lf 113809185431687) (lf 7895963151853741735960) (lf 113809185431687) (lf 113809185431687)) (node (lf 9371806279240076607646) (lf 115459861659686) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 9224362949183415074970) (lf 3293511)) (node (node (lf 981886983952621714) (lf 115457848393736) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 99135754527527676485861384) (lf 108864805060676) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 66528037642313) (lf 756683904920084496)) (node (node (lf 128104447402149) (lf 107761535320076) (lf 128104447402149) (lf 128104447402149)) (lf 6375989263) (lf 1684415537923154006) (lf 819741998096760862))) (node (node (node (lf 7379382255801213173892) (lf 954876376337989699) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3825541145) (lf 135250265948186) (lf 3825541145) (lf 3825541145)) (lf 1108004270019068102) (lf 3211529)) (node (node (lf 97316511015053) (lf 6641602571436743295004) (lf 97316511015053) (lf 97316511015053)) (node (lf 1663171) (lf 8560199068592405823526) (lf 1663171) (lf 1663171)) (lf 16980353181) (lf 3359063)) (node (node (lf 122606218076303) (lf 8560199052099731406856) (lf 122606218076303) (lf 122606218076303)) (node (lf 8560262142083443769540) (lf 134153572876356) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9150634525732254580904) (lf 1116971880478695440)) (node (node (lf 12550791341) (lf 137448349712396) (lf 12550791341) (lf 12550791341)) (lf 7583965257) (lf 9372063017957162926262) (lf 783718697226534947))) (node (node (node (lf 24740957921293) (lf 1117012562409111619) (lf 24740957921293) (lf 24740957921293)) (node (lf 16845889723) (lf 137449289236506) (lf 16845889723) (lf 16845889723)) (lf 16711885013) (lf 3244315)) (node (node (lf 151736094523416) (lf 8855392010868080934952) (lf 151736094523416) (lf 151736094523416)) (node (lf 125908377182341) (lf 135253084520516) (lf 125908377182341) (lf 125908377182341)) (lf 1585318752055656528) (lf 3211631)) (node (node (lf 125905692598437) (lf 7231763265011608305676) (lf 125905692598437) (lf 125905692598437)) (node (lf 99740291179273090748661770) (lf 137452242026566) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16175136976) (lf 981868287690825752)) (node (node (lf 11879702671) (lf 91268994875406) (lf 11879702671) (lf 11879702671)) (lf 1522266157846519874) (lf 1121531562716496056) (lf 810743593928343587)))) (node (node (node (node (lf 106662426886276) (lf 963877534721294388) (lf 106662426886276) (lf 106662426886276)) (node (lf 16174686381) (lf 108861181181966) (lf 16174686381) (lf 16174686381)) (lf 7852433477) (lf 139105000128700)) (node (node (lf 1171471) (lf 7527082309176361648144) (lf 1171471) (lf 1171471)) (node (lf 4228309039) (lf 8560199067492894195748) (lf 4228309039) (lf 4228309039)) (lf 122610245066907) (lf 3440961)) (node (node (lf 10404369013426366930954) (lf 90169080578056) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 8486466157489772093634) (lf 1900648) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 16443547845) (lf 3219847)) (node (node (lf 1035923583082487942) (lf 9224119711366920847372) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 936861435992506508) (lf 137453047332946) (lf 936861435992506508) (lf 936861435992506508)) (lf 139104664330421) (lf 1080949679992365084))) (node (node (node (lf 40133852274697) (lf 1144014369366499382) (lf 40133852274697) (lf 40133852274697)) (node (lf 7986470967) (lf 90170288537626) (lf 7986470967) (lf 7986470967)) (lf 7986667603) (lf 3219847)) (node (node (lf 113810124955783) (lf 7600842268271616311320) (lf 113810124955783) (lf 113810124955783)) (node (lf 1564849) (lf 135251071254566) (lf 1564849) (lf 1564849)) (lf 6241820749) (lf 3490121)) (node (node (lf 103914386186381) (lf 135249057988616) (lf 103914386186381) (lf 103914386186381)) (node (lf 110514274869385) (lf 8560199085085080240196) (lf 110514274869385) (lf 110514274869385)) (lf 1621361844068098120) (lf 810727102260609040)) (node (node (lf 128104447402121) (lf 7748524300655548481548) (lf 128104447402121) (lf 128104447402121)) (lf 122609439695047) (lf 136905775538391) (lf 954849988058832926))) (node (node (node (lf 7379454317793767399556) (lf 1080977167783411779) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16711622839) (lf 9002893898167406329882) (lf 16711622839) (lf 16711622839)) (lf 5973401685) (lf 3326221)) (node (node (lf 114910844559497) (lf 7896026204447548293148) (lf 114910844559497) (lf 114910844559497)) (node (lf 11953868503918762827842) (lf 115459861659686) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 8523604047) (lf 3408225)) (node (node (lf 122056462254222) (lf 8560235080896750436360) (lf 122056462254222) (lf 122056462254222)) (node (lf 8560262142083443769480) (lf 9224471022924181962820) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 876619) (lf 756688304778575896)) (node (node (lf 1523886) (lf 7305604285601620901902) (lf 1523886) (lf 1523886)) (lf 14027448521) (lf 13872496543863466033208) (lf 918826688061136936))) (node (node (node (lf 9887652997286160605194) (lf 1117024657037197379) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 4094074909) (lf 107763145932836) (lf 4094074909) (lf 4094074909)) (lf 16711884953) (lf 3522847)) (node (node (lf 5838725145) (lf 7896026217641687826484) (lf 5838725145) (lf 5838725145)) (node (lf 8412670170696942895236) (lf 127556637229126) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1810649) (lf 3342703)) (node (node (lf 1026919682631073957) (lf 8559928838321111941132) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 981897982156300482) (lf 9002956974950468698186) (lf 981897982156300482) (lf 981897982156300482)) (lf 16577896691) (lf 1116976278525206552)) (node (node (lf 12819226767) (lf 115458251046926) (lf 12819226767) (lf 12819226767)) (lf 120410819158163) (lf 69827377979451) (lf 918829986596020270)))) (node (node (node (node (lf 11074117765) (lf 1116991671687872547) (lf 11074117765) (lf 11074117765)) (node (lf 8855234388183685070992) (lf 111060204470286) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 134705007206611) (lf 8523833463)) (node (node (lf 43432789811215) (lf 7895909108658213191704) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819325087) (lf 8560235096289913225252) (lf 12819325087) (lf 12819325087)) (lf 138003407855819) (lf 3195205)) (node (node (lf 102815008776339) (lf 90169080578056) (lf 102815008776339) (lf 102815008776339)) (node (lf 8486466157489704943750) (lf 1998964) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16577798375) (lf 3473789)) (node (node (lf 22542605918217) (lf 115458116829196) (lf 22542605918217) (lf 22542605918217)) (lf 1695823) (lf 9150688575524852891828) (lf 1144000075715338268))) (node (node (node (lf 1188989885655154697) (lf 954873077803057219) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 104465954168998) (lf 9224119719063502241818) (lf 104465954168998) (lf 104465954168998)) (lf 135804250415315) (lf 3293443)) (node (node (lf 927837190414786694) (lf 7896017195049270280216) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 104466222612656) (lf 8560172046994641551398) (lf 104466222612656) (lf 104466222612656)) (lf 14832853197) (lf 3342667)) (node (node (lf 990895282651873420) (lf 107761266884616) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 119310502125705) (lf 9224281871739832057924) (lf 119310502125705) (lf 119310502125705)) (lf 136904835915945) (lf 927820693310300176)) (node (node (lf 128104447385737) (lf 9224263826554996965388) (lf 128104447385737) (lf 128104447385737)) (lf 999913480378728646) (lf 135805995245751) (lf 981871586225709086))) (node (node (node (lf 1812062219) (lf 1144027563506122819) (lf 1812062219) (lf 1812062219)) (node (lf 12416524441) (lf 7748524308352129875994) (lf 12416524441) (lf 12416524441)) (lf 5973385289) (lf 3178773)) (node (node (lf 936845489248256136) (lf 6715371534432717832222) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 117111747322053) (lf 135251071254566) (lf 117111747322053) (lf 117111747322053)) (lf 17114587355) (lf 3162467)) (node (node (lf 319523) (lf 9224317867551502254088) (lf 319523) (lf 319523)) (node (lf 58829979623499) (lf 9076707920249398837318) (lf 58829979623499) (lf 58829979623499)) (lf 8523751471) (lf 810731500307120152)) (node (node (lf 11879686285) (lf 9002704740385986658318) (lf 11879686285) (lf 11879686285)) (lf 16174948557) (lf 136905775554745) (lf 1080956277062393896))) (node (node (node (lf 95117487743109) (lf 1144046255204073539) (lf 95117487743109) (lf 95117487743109)) (node (lf 12685107381) (lf 127554355527716) (lf 12685107381) (lf 12685107381)) (lf 50033349713947) (lf 3309861)) (node (node (lf 152837888065560) (lf 9150539933640156676168) (lf 152837888065560) (lf 152837888065560)) (node (lf 1468216364308684866) (lf 137452242026566) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 876579) (lf 3506545)) (node (node (lf 1368103) (lf 6125012663782550487052) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 9076843030437243453514) (lf 1679437) (lf 1679437)) (lf 16577880275) (lf 711654505380560924)) (node (node (lf 7583703087) (lf 135249460641806) (lf 7583703087) (lf 7583703087)) (lf 133605092909203) (lf 139105067032763) (lf 981891932828155950))))) (node (node (node (node (node (lf 141841429446666) (lf 1144009971319816227) (lf 141841429446666) (lf 141841429446666)) (node (lf 7583703057) (lf 8560172033800502018062) (lf 7583703057) (lf 7583703057)) (lf 8929206034056095482002) (lf 1135045111048782010)) (node (node (lf 112711552835717) (lf 1144052852273938499) (lf 112711552835717) (lf 112711552835717)) (node (lf 12685058205) (lf 7305793448880598712356) (lf 12685058205) (lf 12685058205)) (lf 138003542139091) (lf 3260711)) (node (node (lf 12349284488) (lf 78074452492296) (lf 12349284488) (lf 12349284488)) (node (lf 113812943986823) (lf 135253487173706) (lf 113812943986823) (lf 113812943986823)) (lf 1990887) (lf 3252619)) (node (node (lf 96218610196615) (lf 84671790792716) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912724082829) (lf 9224471026222716846154) (lf 114912724082829) (lf 114912724082829)) (lf 68727597867061) (lf 810733699330375708))) (node (node (node (lf 11208302727) (lf 963877534855512118) (lf 11208302727) (lf 11208302727)) (node (lf 1098981675520925860) (lf 127552879132686) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1098999269854716114) (lf 140204511772862)) (node (node (lf 9961593105863934074890) (lf 6420223625954293252120) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12819226783) (lf 107763280150566) (lf 12819226783) (lf 12819226783)) (lf 8191345281055680184474) (lf 3211591)) (node (node (lf 981871590655615122) (lf 107761266884616) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 57729259970569) (lf 137455463252086) (lf 57729259970569) (lf 57729259970569)) (lf 15503777959) (lf 684626312694005776)) (node (node (lf 97318121824421) (lf 137448349712396) (lf 97318121824421) (lf 97318121824421)) (lf 5302214671) (lf 69827109511223) (lf 810734798842003486))) (node (node (node (lf 110512261177481) (lf 1117002666804314179) (lf 110512261177481) (lf 110512261177481)) (node (lf 3825655861) (lf 127553684439066) (lf 3825655861) (lf 3825655861)) (lf 135804653068487) (lf 3482023)) (node (node (lf 26939175854089) (lf 6715326497336932417564) (lf 26939175854089) (lf 26939175854089)) (node (lf 680003) (lf 108862791794726) (lf 680003) (lf 680003)) (lf 14832803997) (lf 3277139)) (node (node (lf 34636696870927) (lf 9002902895471056437256) (lf 34636696870927) (lf 34636696870927)) (node (lf 119310502109321) (lf 127556503011396) (lf 119310502109321) (lf 119310502109321)) (lf 9150666052579048063176) (lf 1080943082922598416)) (node (node (lf 8560118005452542083208) (lf 9224317869750525509644) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 999912930287337614) (lf 9372063017957968363702) (lf 1134993975837745182))) (node (node (node (lf 24740152582155) (lf 1117010363385823299) (lf 24740152582155) (lf 24740152582155)) (node (lf 12685107355) (lf 115459056353306) (lf 12685107355) (lf 12685107355)) (lf 16711885015) (lf 3277079)) (node (node (lf 5704491033) (lf 7379481348182792060968) (lf 5704491033) (lf 5704491033)) (node (lf 125908377247941) (lf 127556503011396) (lf 125908377247941) (lf 125908377247941)) (lf 17114587343) (lf 3342691)) (node (node (lf 1315079681447600162) (lf 5682236762817187397644) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 58829174300683) (lf 9224317901636362715206) (lf 58829174300683) (lf 58829174300683)) (lf 1974385) (lf 918817891968114712)) (node (node (lf 1433647) (lf 91268994875406) (lf 1433647) (lf 1433647)) (lf 1728595) (lf 1121531563521933528) (lf 783720897659125804)))) (node (node (node (node (lf 1204359) (lf 918833285130903604) (lf 1204359) (lf 1204359)) (node (lf 16174686383) (lf 9224254820455253835790) (lf 16174686383) (lf 16174686383)) (lf 64327135158341) (lf 139105067245789)) (node (node (lf 918828891648401540) (lf 6641530507245635469328) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16980091037) (lf 7748524313849688014884) (lf 16980091037) (lf 16980091037)) (lf 138003542139035) (lf 3457325)) (node (node (lf 1269787) (lf 84671522357256) (lf 1269787) (lf 1269787)) (node (lf 118211393151111) (lf 134154512400466) (lf 118211393151111) (lf 118211393151111)) (lf 16443580645) (lf 3424633)) (node (node (lf 127005875364007) (lf 91268860657676) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724033677) (lf 9224416987425234813010) (lf 114912724033677) (lf 114912724033677)) (lf 1675407238955171892) (lf 963856087936163868))) (node (node (node (lf 13356032135) (lf 1135007169977434147) (lf 13356032135) (lf 13356032135)) (node (lf 1098981675520925860) (lf 135249460641806) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1761367) (lf 3162371)) (node (node (lf 96217938927759) (lf 6641602569237720039448) (lf 96217938927759) (lf 96217938927759)) (node (lf 1441185969646010416) (lf 127554489745446) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 9224371956382669815962) (lf 3342663)) (node (node (lf 1286173) (lf 127552476479496) (lf 1286173) (lf 1286173)) (node (lf 114912455614661) (lf 9076689904751377694788) (lf 114912455614661) (lf 114912455614661)) (lf 66528037642281) (lf 756683906732064784)) (node (node (lf 97318121824393) (lf 9076680866765797359628) (lf 97318121824393) (lf 97318121824393)) (lf 114912858300615) (lf 1684415537923153974) (lf 900806791724818462))) (node (node (node (lf 7379454313395251101828) (lf 963883575726948419) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12416639157) (lf 137449289236506) (lf 12416639157) (lf 12416639157)) (lf 1108007568621101254) (lf 3293449)) (node (node (lf 97316511015049) (lf 7822194192156302082076) (lf 97316511015049) (lf 97316511015049)) (node (lf 1728707) (lf 111061815083046) (lf 1728707) (lf 1728707)) (lf 1826911) (lf 3490139)) (node (node (lf 122608365592731) (lf 111059801817096) (lf 122608365592731) (lf 122608365592731)) (node (lf 7969930299079227113608) (lf 135253084520516) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9150666052579047833768) (lf 1134986279256350736)) (node (node (lf 12483674284) (lf 6125012664882062114830) (lf 12483674284) (lf 12483674284)) (lf 5436416017) (lf 9372058511608756486326) (lf 783718698635870248))) (node (node (node (lf 42333143965709) (lf 1135026965952036954) (lf 42333143965709) (lf 42333143965709)) (node (lf 16845856923) (lf 91270471270436) (lf 16845856923) (lf 16845856923)) (lf 14564368537) (lf 3277083)) (node (node (lf 151738242203672) (lf 9150539916047970631720) (lf 151738242203672) (lf 151738242203672)) (node (lf 8412670172896167502018) (lf 137452107808836) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1827037) (lf 3244399)) (node (node (lf 125905424130181) (lf 7305550241306580729868) (lf 125905424130181) (lf 125905424130181)) (node (lf 99740291233316286277107722) (lf 9224480031222948347974) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16175136944) (lf 1080947480969109528)) (node (node (lf 97318524477583) (lf 107761669537806) (lf 97318524477583) (lf 97318524477583)) (lf 120410953392339) (lf 1121530463204868280) (lf 819750793317302307)))) (node (node (node (node (lf 9463472261) (lf 981891933230809140) (lf 9463472261) (lf 9463472261)) (node (lf 11879653521) (lf 9076689875064563744782) (lf 11879653521) (lf 11879653521)) (lf 119311307530437) (lf 139104999932092)) (node (node (lf 25839664226315) (lf 5829873772398985314328) (lf 25839664226315) (lf 25839664226315)) (node (lf 8523341855) (lf 111061680865316) (lf 8523341855) (lf 8523341855)) (lf 138003676356811) (lf 3522881)) (node (node (lf 10404369013426501148682) (lf 7231862342004387381256) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 7896134315035445444742) (lf 134155988795496) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16443547813) (lf 3244411)) (node (node (lf 1035927981128999046) (lf 107761535320076) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 990906280989769868) (lf 9224471030620763357266) (lf 990906280989769868) (lf 990906280989769868)) (lf 9298276040563618513108) (lf 1080949679992627228))) (node (node (node (lf 40134926016521) (lf 981891933633462330) (lf 40134926016521) (lf 40134926016521)) (node (lf 7986405415) (lf 91269800181786) (lf 7986405415) (lf 7986405415)) (lf 7986667591) (lf 3227907)) (node (node (lf 113811198828687) (lf 6715425574329711493144) (lf 113811198828687) (lf 113811198828687)) (node (lf 1548473) (lf 137450094542886) (lf 1548473) (lf 1548473)) (lf 8389369941) (lf 3195211)) (node (node (lf 103364630364300) (lf 137448081276936) (lf 103364630364300) (lf 103364630364300)) (node (lf 128107132035271) (lf 111063828348996) (lf 128107132035271) (lf 128107132035271)) (lf 1621361844068098088) (lf 819734300642795536)) (node (node (lf 97318121808009) (lf 108861046964236) (lf 97318121808009) (lf 97318121808009)) (lf 113813078204559) (lf 140204444672215) (lf 963857187447529502))) (node (node (node (lf 1006739467) (lf 1117005965339246659) (lf 1006739467) (lf 1006739467)) (node (lf 12416622761) (lf 9076680874462378754074) (lf 12416622761) (lf 12416622761)) (lf 5973401673) (lf 3211535)) (node (node (lf 792713258540826760) (lf 7822320292945868685340) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1459208065542299714) (lf 9002956955159259398182) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 8523603999) (lf 3473761)) (node (node (lf 122058542669978) (lf 115457848393736) (lf 122058542669978) (lf 122058542669978)) (node (lf 8560262142083443753096) (lf 9224480030123436720196) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 8255266891) (lf 783709901133471768)) (node (node (lf 1417261) (lf 7748326143371455447054) (lf 1417261) (lf 1417261)) (lf 16174948559) (lf 13872496543862660726840) (lf 954855485616971816))) (node (node (node (lf 9887797112474236461066) (lf 1135039055815114787) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8389107765) (lf 108862657576996) (lf 8389107765) (lf 8389107765)) (lf 1794139) (lf 3178789)) (node (node (lf 5838921753) (lf 7896161325630509187124) (lf 5838921753) (lf 5838921753)) (node (lf 8412670172895966150788) (lf 1622086) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1810641) (lf 3441009)) (node (node (lf 1026915284316102788) (lf 78074720927756) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 113263389532354) (lf 9076743951245441122378) (lf 113263389532354) (lf 113263389532354)) (lf 16846332147) (lf 1134990677302861848)) (node (node (lf 105015105872015) (lf 127552879132686) (lf 105015105872015) (lf 105015105872015)) (lf 133604958691475) (lf 68727731871803) (lf 927837185984806947)))) (node (node (node (node (lf 13221601413) (lf 1116991671687995444) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 8560235084195285319694) (lf 1482805) (lf 1482805)) (lf 134704470319301) (lf 14093884496544902398014)) (node (node (lf 43433863553039) (lf 6198817661073102192664) (lf 43433863553039) (lf 43433863553039)) (node (lf 17114325179) (lf 115459727441956) (lf 17114325179) (lf 17114325179)) (lf 120410684874907) (lf 3260741)) (node (node (lf 120407194820755) (lf 91268592222216) (lf 120407194820755) (lf 120407194820755)) (node (lf 1646665) (lf 2015350) (lf 1646665) (lf 1646665)) (lf 15638257863) (lf 3506557)) (node (node (lf 57727112241189) (lf 127552744914956) (lf 57727112241189) (lf 57727112241189)) (lf 44535523139655) (lf 9298262528114529304756) (lf 756691601501478942))) (node (node (node (lf 1188989886728896521) (lf 963880277192015907) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 1107989974287311014) (lf 107762474844186) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 135804250415303) (lf 3318163)) (node (node (lf 927837191354318991) (lf 7527091320773662916632) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1597507) (lf 107763280150566) (lf 1597507) (lf 1597507)) (lf 16980353243) (lf 3539277)) (node (node (lf 120958896808076) (lf 7453376393276635529224) (lf 120958896808076) (lf 120958896808076)) (node (lf 128106595147913) (lf 115461874925636) (lf 128106595147913) (lf 128106595147913)) (lf 136904835899561) (lf 927820693310562320)) (node (node (lf 128105521160329) (lf 9002920912068589207564) (lf 128105521160329) (lf 128105521160329)) (lf 8191291231262545068174) (lf 140204310323415) (lf 1080950779503992862))) (node (node (node (lf 5033287691) (lf 1080980466318344259) (lf 5033287691) (lf 5033287691)) (node (lf 16711622825) (lf 108861986488346) (lf 16711622825) (lf 16711622825)) (lf 5973385241) (lf 3277077)) (node (node (lf 936845489248239752) (lf 7895963155152276619294) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 125907840344261) (lf 137450094542886) (lf 125907840344261) (lf 125907840344261)) (lf 14967070879) (lf 3195235)) (node (node (lf 1351717) (lf 127552476479496) (lf 1351717) (lf 1351717)) (node (lf 50032947060747) (lf 9224281872839343685702) (lf 50032947060747) (lf 50032947060747)) (lf 7583948847) (lf 878300893584719896)) (node (node (lf 12684992677) (lf 90169483231246) (lf 12684992677) (lf 12684992677)) (lf 14027432081) (lf 136905775456473) (lf 1116985074618228776))) (node (node (node (lf 112709673787525) (lf 1135043453861691459) (lf 112709673787525) (lf 112709673787525)) (node (lf 12685107373) (lf 1343524) (lf 12685107373) (lf 12685107373)) (lf 67626072694811) (lf 3326245)) (node (node (lf 152837888065566) (lf 9150666041026793046100) (lf 152837888065566) (lf 152837888065566)) (node (lf 1468220762355195970) (lf 115462277578826) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 194620672196642) (lf 3178869)) (node (node (lf 1324083581899038754) (lf 84671790792716) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 51132458688581) (lf 134153975529546) (lf 51132458688581) (lf 51132458688581)) (lf 16846315731) (lf 711654507528044572)) (node (node (lf 3288703017) (lf 137448483930126) (lf 3288703017) (lf 3288703017)) (lf 8929206034056162730178) (lf 140204578660539) (lf 1080959575597105187))))) (node (node (node (node (node (lf 1106053) (lf 1144009971319988270) (lf 1106053) (lf 1106053)) (node (lf 11879702701) (lf 107761669537806) (lf 11879702701) (lf 11879702701)) (lf 1744981) (lf 1144052310303523002)) (node (node (lf 112711552966797) (lf 5829855753602429288464) (lf 112711552966797) (lf 112711552966797)) (node (lf 16980091061) (lf 7453367401470543560740) (lf 16980091061) (lf 16980091061)) (lf 121510733439131) (lf 3309863)) (node (node (lf 14496768136) (lf 7748272096877392019464) (lf 14496768136) (lf 14496768136)) (node (lf 127008023060679) (lf 137452510462026) (lf 127008023060679) (lf 127008023060679)) (lf 1892547) (lf 3277175)) (node (node (lf 127005338443943) (lf 9002704739286475030540) (lf 127005338443943) (lf 127005338443943)) (node (lf 121509793849541) (lf 127557442535506) (lf 121509793849541) (lf 121509793849541)) (lf 66528305913909) (lf 819740898585133084))) (node (node (node (lf 13355786375) (lf 1080963973643681827) (lf 13355786375) (lf 13355786375)) (node (lf 134153036562613) (lf 9076842997451894620174) (lf 134153036562613) (lf 134153036562613)) (lf 1098997070630109380) (lf 1148555360443547838)) (node (node (lf 9961593105864873598986) (lf 6715371531134182948888) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 17114325167) (lf 108862791794726) (lf 17114325167) (lf 17114325167)) (lf 9224371956933029675162) (lf 3227975)) (node (node (lf 981886983952629915) (lf 108860778528776) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 99135754527527676485877828) (lf 7453376426261984362564) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1108013067185733798) (lf 702640709056036880)) (node (node (lf 101716168335525) (lf 7305793435686459179020) (lf 101716168335525) (lf 101716168335525)) (lf 6375989319) (lf 66528440148023) (lf 878300893987373086))) (node (node (node (lf 110512261243017) (lf 1135017065582231619) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639543) (lf 1261594) (lf 8120639543) (lf 8120639543)) (lf 999917878962176198) (lf 3547567)) (node (node (lf 10035389090457605750796) (lf 7895918118056491204636) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1614019) (lf 9224263840848648126502) (lf 1614019) (lf 1614019)) (lf 16980353229) (lf 3293523)) (node (node (lf 10551960982613777399822) (lf 9076689871766028861448) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 128106595131529) (lf 9003056050843736145988) (lf 128106595131529) (lf 128106595131529)) (lf 9150666052579048063144) (lf 1080943082922860560)) (node (node (lf 8560118009301034123400) (lf 127552744914956) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5436465225) (lf 9372063017957968232630) (lf 1134993975838007326))) (node (node (node (lf 24740957888523) (lf 1144031961552699459) (lf 24740957888523) (lf 24740957888523)) (node (lf 16845873339) (lf 127553684439066) (lf 16845873339) (lf 16845873339)) (lf 14564384921) (lf 3293463)) (node (node (lf 5704687641) (lf 7896026211044618059816) (lf 5704687641) (lf 5704687641)) (node (lf 117111747289221) (lf 1605700) (lf 117111747289221) (lf 117111747289221)) (lf 14966972575) (lf 3211625)) (node (node (lf 99517413531813) (lf 6124958620587021942796) (lf 99517413531813) (lf 99517413531813)) (node (lf 58829979607051) (lf 127556637229126) (lf 58829979607051) (lf 58829979607051)) (lf 1657386792259289136) (lf 954846689523687448)) (node (node (lf 3154436111) (lf 7453232281387094294542) (lf 3154436111) (lf 3154436111)) (lf 1522263958689046594) (lf 1121531563521933496) (lf 981891932693938220)))) (node (node (node (node (lf 1597575) (lf 927840484519862324) (lf 1597575) (lf 1597575)) (node (lf 11879686313) (lf 7453376396575170412558) (lf 11879686313) (lf 11879686313)) (lf 5704933445) (lf 139105067245757)) (node (node (lf 918828892453732493) (lf 6420223621556246741008) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 9298010295745849426076) (lf 108862657576996) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 122610245066955) (lf 3522861)) (node (node (lf 10404224882845128286218) (lf 8559982879317617229832) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 127007486173319) (lf 135254024044626) (lf 127007486173319) (lf 127007486173319)) (lf 15638241477) (lf 3449251)) (node (node (lf 819750800968704134) (lf 7748380185467472363532) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 121509793800333) (lf 134154512400466) (lf 121509793800333) (lf 121509793800333)) (lf 139104664576213) (lf 981870486713819164))) (node (node (node (lf 1122313) (lf 1135007169977540662) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 137448483930126) (lf 1499191) (lf 1499191)) (lf 65426781003847) (lf 3187075)) (node (node (lf 113811198713999) (lf 7822194189957278826520) (lf 113811198713999) (lf 113811198713999)) (node (lf 1564861) (lf 1359910) (lf 1564861) (lf 1564861)) (lf 6241869909) (lf 3424585)) (node (node (lf 1946378253) (lf 1114120) (lf 1946378253) (lf 1946378253)) (node (lf 119310502125765) (lf 9224263857341322543172) (lf 119310502125765) (lf 119310502125765)) (lf 62129453998121) (lf 783705503086960656)) (node (node (lf 101716168335497) (lf 9224254819355742208012) (lf 101716168335497) (lf 101716168335497)) (lf 114912858300559) (lf 1684412239320891446) (lf 927828389891694622))) (node (node (node (lf 7379454317793297612932) (lf 981897981551394894) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12416639145) (lf 7748515301152875118618) (lf 12416639145) (lf 12416639145)) (lf 1108007568553951430) (lf 3178765)) (node (node (lf 114908697059465) (lf 7527082315773431414812) (lf 114908697059465) (lf 114908697059465)) (node (lf 1613893) (lf 9002920926362240368678) (lf 1613893) (lf 1613893)) (lf 6376087631) (lf 3318163)) (node (node (lf 122608365592719) (lf 9002920909869565952008) (lf 122608365592719) (lf 122608365592719)) (node (lf 8560226109437932765320) (lf 137452107808836) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9150666052578913616040) (lf 1134986279256612880)) (node (node (lf 1425580) (lf 84671925010446) (lf 1425580) (lf 1425580)) (lf 7583965201) (lf 2039929) (lf 810740296400142376))) (node (node (node (lf 42334217707533) (lf 1144034165206794330) (lf 42334217707533) (lf 42334217707533)) (node (lf 1126004373065261210) (lf 7231871364596804927524) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 16711885001) (lf 3326235)) (node (node (lf 151738242203676) (lf 7822230229749414133804) (lf 151738242203676) (lf 151738242203676)) (node (lf 7822338331541218279556) (lf 111063962566726) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1827033) (lf 3285391)) (node (node (lf 99517413499013) (lf 7453124193896525578252) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291233317385788735498) (lf 8560235117180634153034) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16174940336) (lf 1080947480969371672)) (node (node (lf 12819226791) (lf 108861181181966) (lf 12819226791) (lf 12819226791)) (lf 133605092925651) (lf 2056315) (lf 819750794189783086)))) (node (node (node (node (lf 11074084997) (lf 1080962874132037667) (lf 11074084997) (lf 11074084997)) (node (lf 16174686377) (lf 9224263827654508593166) (lf 16174686377) (lf 16174686377)) (lf 134704738771155) (lf 139104597278908)) (node (node (lf 43431850270731) (lf 6346382606463792283672) (lf 43431850270731) (lf 43431850270731)) (node (lf 12819325111) (lf 9002920925262728740900) (lf 12819325111) (lf 12819325111)) (lf 122610245001371) (lf 3547567)) (node (node (lf 102814874558611) (lf 7453223270889304653832) (lf 102814874558611) (lf 102814874558611)) (node (lf 8486430125394151096454) (lf 135255500439656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15369543845) (lf 3391869)) (node (node (lf 1035927981531652230) (lf 108861046964236) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 990904631520952460) (lf 137455329034356) (lf 990904631520952460) (lf 990904631520952460)) (lf 9298276040563618513076) (lf 1116978477548462108))) (node (node (node (lf 40134926082057) (lf 1080966172666970147) (lf 40134926082057) (lf 40134926082057)) (node (lf 135802102669479) (lf 7305658335394219212826) (lf 135802102669479) (lf 135802102669479)) (lf 103367511432038939215151174) (lf 3252619)) (node (node (lf 783713206245908614) (lf 7600869289869380583448) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1548465) (lf 7453367402570055188518) (lf 1548465) (lf 1548465)) (lf 8389369885) (lf 3244363)) (node (node (lf 120956816408716) (lf 7453367386077380771848) (lf 120956816408716) (lf 120956816408716)) (node (lf 114912455614601) (lf 9002920942854914785348) (lf 114912455614601) (lf 114912455614601)) (lf 1621357445551554600) (lf 900799095143424016)) (node (node (lf 101716168319113) (lf 9002902897670079692812) (lf 101716168319113) (lf 101716168319113)) (lf 122609439694991) (lf 136905775440087) (lf 963857187447791646))) (node (node (node (lf 1812045835) (lf 1135020364117164099) (lf 1812045835) (lf 1812045835)) (node (lf 12416622745) (lf 9224254827052323602458) (lf 12416622745) (lf 12416622745)) (lf 8120901719) (lf 3244303)) (node (node (lf 936828446616682632) (lf 8855392004271011168284) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1459212463588810818) (lf 127554489745446) (lf 1459212463588810818) (lf 1459212463588810818)) (lf 14967070935) (lf 3514795)) (node (node (lf 122058542669966) (lf 9002956938666584981512) (lf 122058542669966) (lf 122058542669966)) (node (lf 1663051) (lf 7748542346939895201862) (lf 1663051) (lf 1663051)) (lf 8523751531) (lf 783709902542848024)) (node (node (lf 1351112876781576204) (lf 8559982882616152113166) (lf 1351112876781576204) (lf 1351112876781576204)) (lf 14027448465) (lf 136905775554793) (lf 981891932425502760))) (node (node (node (lf 9887797121270329483274) (lf 1135039055815114819) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8389107757) (lf 111061680865316) (lf 8389107757) (lf 8389107757)) (lf 52232909840411) (lf 3195173)) (node (node (lf 5838921759) (lf 7896161326730020814902) (lf 5838921759) (lf 5838921759)) (node (lf 1630279) (lf 134153707094086) (lf 1630279) (lf 1630279)) (lf 1777873) (lf 3457393)) (node (node (lf 1026919682362613892) (lf 9002650696090946486284) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 119860459299010) (lf 127556905664586) (lf 119860459299010) (lf 119860459299010)) (lf 16443662547) (lf 1134990677303123992)) (node (node (lf 855780697969049742) (lf 1163278) (lf 855780697969049742) (lf 855780697969049742)) (lf 133605361377491) (lf 13946306040904549089338) (lf 963865983540641827)))) (node (node (node (node (lf 13221798021) (lf 1144013269854871604) (lf 13221798021) (lf 13221798021)) (node (lf 7852171301) (lf 115458251046926) (lf 7852171301) (lf 7852171301)) (lf 134704738771141) (lf 140204578889919)) (node (node (lf 25840603750411) (lf 6420178589958019465240) (lf 25840603750411) (lf 25840603750411)) (node (lf 12819292335) (lf 127554355527716) (lf 12819292335) (lf 12819292335)) (lf 138003407855771) (lf 3293509)) (node (node (lf 120409073901723) (lf 7231871349203642138632) (lf 120409073901723) (lf 120409073901723)) (node (lf 57729259987013) (lf 2048122) (lf 57729259987013) (lf 57729259987013)) (lf 15638257831) (lf 3383707)) (node (node (lf 57727112241161) (lf 1146892) (lf 57727112241161) (lf 57727112241161)) (lf 5436465167) (lf 9298276040562678857908) (lf 783713199668355102))) (node (node (node (lf 1188989886728962057) (lf 1080973869248479267) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 135252682408119) (lf 108861986488346) (lf 135252682408119) (lf 135252682408119)) (lf 122609976631495) (lf 3326211)) (node (node (lf 927837191354310790) (lf 7896026202248525037592) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 565315) (lf 9224254833649393369126) (lf 565315) (lf 565315)) (lf 14832853149) (lf 3162451)) (node (node (lf 1302559) (lf 7748524298456525225992) (lf 1302559) (lf 1302559)) (node (lf 128107132035269) (lf 9002956971651933814852) (lf 128107132035269) (lf 128107132035269)) (lf 128108474212521) (lf 954842291477438480)) (node (node (lf 6789194545579406164104) (lf 8560235083095773691916) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 936862535504150670) (lf 140204310323383) (lf 1080950779504255006))) (node (node (node (lf 5033385995) (lf 1117009263874179139) (lf 5033385995) (lf 5033385995)) (node (lf 16711622809) (lf 9076689881661633511450) (lf 16711622809) (lf 16711622809)) (lf 5973286937) (lf 3293461)) (node (node (lf 14161240211) (lf 6715425577628246376478) (lf 14161240211) (lf 14161240211)) (node (lf 112713432342661) (lf 108864805060676) (lf 112713432342661) (lf 112713432342661)) (lf 14967038159) (lf 3228003)) (node (node (lf 29140078370853) (lf 9224416946743304585224) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829040082955) (lf 8560235114981610897478) (lf 58829040082955) (lf 58829040082955)) (lf 8523472943) (lf 900803493189935128)) (node (node (lf 11611185293) (lf 7453223274187839537166) (lf 11611185293) (lf 11611185293)) (lf 16174948553) (lf 136905775456441) (lf 1134999473396146216))) (node (node (node (lf 112710479126669) (lf 1144050653250650147) (lf 112710479126669) (lf 112710479126669)) (node (lf 12685107357) (lf 134151425392676) (lf 12685107357) (lf 12685107357)) (lf 67626072629275) (lf 3162407)) (node (node (lf 1253401) (lf 76974940848136) (lf 1253401) (lf 1253401)) (node (lf 1468220762757849154) (lf 127556905664586) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 1892581) (lf 3277173)) (node (node (lf 1324087979945549858) (lf 7231817308207136849932) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 42336231399437) (lf 135253487173706) (lf 42336231399437) (lf 42336231399437)) (lf 1126035163149394130) (lf 756690503801831452)) (node (node (lf 3288702993) (lf 7305793436785970806798) (lf 3288702993) (lf 3288702993)) (lf 8043744303020015894674) (lf 1144052860663513306) (lf 1080959575597277230))))))
set_option maxRecDepth 524288 in
private def p27613 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b3c32646e38dde1bfa336c6ef0cd91976377865c8ca31c1432846d98e261b9a325c7130c951b5638886fc89fb1b8c27e44eb8db213aa369c6d509d518fe36984ea800b18fc002448189a217c4258848087cf0b141f343eb858a0faa5e3c2c7178d304e0ad817e82fb056c0be42ff85820bfa101c3cb0405159e0418566916713644594c05803a312a179c01f05e52ff600b8c508c8705643214ba9858e304a1a6c46906991b2e00d86ca8e1f0b1c602470d84aa2ff2178c2c705e10dd6165837485df0b1c17742f5858e0bd2200c2cd08010ffe16683fe87fb0b341fe42ed858e0bb218cc2c906310c561648314862f0b2418b4403859a100a202c2cd08090dce165837286ef0b2c1bb4693858e2ea2345c4bf18390ab615686930e1e1a2a34ac2ad09d61c3434a4bc9819202325d0c0c901711bb60ad8bc8878b13f45d086ec877f0f1427883be9917079c644c3a900a531962a88c648e332e9c33b46f983c6073a37bc3cf09d61b5437c86f70e31321e13181d503a132160f88029017d0de61658379023e02fa641c3a917bd320600c835298ff072402080b698fb07c4014819698f70b2c2854c7984da074a2fbc5510c3617da17dcbab05f531de117842d17d131d621a82fe97e7009c5f9405380b6014a639c02517c131c62e885ae8e4312741bc470783be0e6236dc6ef0e0d05960ac81648d4b1c4c35286cd85820bea30ec1590db51206240861d0d9a1b5c3904c6f803e05d2636c07b03c52fa61608be9173931a61608c6905fd158e2b186a6974b1c143764715973e1a6a2fbc5f7174a1c52039c12f00e531ae1cd871e83030b040ad818098d31a9c2a8861b0ac71c143768562975b0b045d64c67979a05fa632c61b0ac51bae38986ea8dcb1b9427e4bf3802e004a5d9c02317c11b7e28384ff003a0bc232bc6df176518d60ad8bf280a7050405380050c6a195a028c053000e01422b3c2890279080e101852f0acd318e10880d886a30f8c10c80da869f0d3c27b835091670f444594c6187b212ec27c4c5f87c2036262ec2790c15316e2bc8c40975300642878ba898b313b4278839498af118c26f8c5587a613e2619c2b9056230ca5f6c00517da043a629c4670211314601180cd036a0132344c68902fd313e1ca82ee989b07c40e94c31866230c2625c389011531261f88012988f00540094c4583aa0242621c5730a1a310628d850a987f0b2400c833305e119c636b8670987b14741aa4c3b8666013a61cc5730a1530de289850a986b15d43004c338a4a07da339c2c9076a0de2323c6470ce51c2e199804c8ba709e425b86090e16174a179c51705e530c628785448cb3048438f46458052004a063c4eb018e1b5432286588e071c4c3814c2f8a2a05da5d4c34705e11b6e16c8c2302c51ac65d484fc8a9f1b6c27e454d8a9e13fc2a6459f8df21ac22ccc59f0a02166237ac01b00251abe357870f0de930b600b8bae985706ec0ba4c298aee142a613c2db085530965da86a28e3308141e785668e171c2c38bc7190e2d308e33d869f8d9e1a7a610c2d50d3313f434c87110db51b16161805d06d518e600286c50dde18e25f3c67f0c931c443244181979a0602344c68917ce0bf260fc0df0025190e10f81648bab139427c429388ae091c14985a7055a1754321869286370b2418d434d87b20d3260ec285023204e260dc4bf182d227e04e809b113d30662ba850a869b0b6c1a64c1789b213e238dc2c707a61364609871b09f20dc423482f4982b0f7c2b84c13897212ec17a48b386e20ef2451c8a3013222ca38dc3d30e3613e2608c3ff080215f42544c0f86e20e52606c1bf0392302e28f819698130b1c179471b865e0ef22e5c2c9060a004a2e3c5c70a0a172a386c6470db1190e321870c8d1b1a3437c871a894b0dc425246638e26198a603c46f0bd519ae382866a980b143c1794c0387ca0382600c5430b292ffe2bc850a97fb059c141822497f7131c30b4bd997b2198a5fcc29b02a11a065ec86808d871adc3614bf7814e1a0e3418bf58e0a195a38fc2cb06f10c4e16483128da30b1c19883128d97077c044443789d610dc368871f0d952fce5e6817c8dbb1b7427e4bf18d0a199637786648d571b3c35546418d120fac32086c897df19d433f4bed8c6a19aa5f5c6410d112fa634482ff17cf19043564bdd858a2f7232ac7130ca92f96160815b17552f8e31c800497c300640094bdf858a10bc5eec2ff07d62f6e3528bd98e261b0235bc7050d6d2f5e16c862f8d3218bc316c62d000919f6320867c97ab0b2c00e838905e90fa616283e897a72ed435f407980ae01e25d8c0051762059232dc7110cb5044e02b812f02252f2e0ad8bca8d8f1b3c36346e189fa0fa43708bd18dde1b125e7c3310a892f3627e86810e261b725e5c1e703012f260ce817e978f00740094bc5825e03ba5e1c6e109f919d638886748c9f1c4432746358e0a18d25e0c0c9004602ea5dfcbb906dd1ae636786b8977b00ac009463786da1adc31b8bbb8c6a00125dccba50d6d2ede5d386b4976b1c4434c4bb3858613f2319c6330d0118f627e86e30c7718f431d8004976319d4388862c80f304bc03c4baf8046004a5d6c2ff17571a94319c6330c6318c40024ba98dba2e9e38986a4974b18dc5d1c6df09f92e8638286de973f1c4c3404b9d82b606025cdc3010695) (q (ReplayFast.packedGroup 6 0x37ee0e981cf04fa08440f14df9851618526fbc47304be042a6fac21901b937ce23981089be314440b947678686152a3b1c49b06ed1d7e0e7829903a10b463b1875f05a21d9a6f7c4bb0982100a6f6c0910116084406d4c938caa198c0538c9301f908ae0d88237032908a611582b5045137ae31782d698d711d46354de986f6379e1cd83749bcb098c0e94de380aa18ea6f0c2d71846058a6efc39b0d99231e15f863c918b00741c846998d320b6244dc8c701e2226a44cc8c501e622626eec0c90095376e13681d09bb3066429c469982b21a62633c15b18cd375e0cf817c9bab0b0c3704dad86de0e6c6d6831a9ba7005460f468982b610d411a86889ba319540524bc9802a2f226e7c67502c5373623d83e89b970b741c84dc980be0dba5dccbb906d10f161e28c649b8f103416b4d8d805a06522d5cd8d0b5537160f281ce9b8704fc0f280be979b056c5e68bca9b830b0431e4dbf8046307a6dec025002536ee24e83768d8b0e241ba453f809214fc02546a587461a943624db9885a0be26dbc02d063136d60ef801b02e936ce01280170352013a6d4c0171b5136c62be850a9b5f0bb400e83949b5b10b41f545ab8c3616aa34bc0270d2d36ae0ce817c9b5306a40ba4da7843e058a6d2c6a70d9923e629688f897df06740b08bef02f918de16186369b47009c6234d9182b23642658ccb105fd3306660871e9b4317442d54d9f8d561b326cec1991b3707540b04d998aa218f26cbc1e702f9365602d863a9a47348c16b4d93804e0c626c8c69905ad1c5e01380128c7f1c5c31f4d8f88f20faa6c6c6db178532be1628cae9747056c5d1407780aa01da35ac677173e304a1b5c36b0d4b1a9435a4d8b8352362601281929b0f10c43284d85863e36026c1cc250d9936063668cf30d45308618f8c209aff094c2f54d7d898a09fc09d4d7b897212a26bcc01f05e135de106856e9aeb00b40cb4047808e096c0854d7388d211841894d718a26107c197801d181135be2be849f1adb037c20145358ba214d26b5c31d0a9135a605f80b91acf082c06e4d658d8e0faa64bc1e5192d358e1d0836a9ac310bc17f4d5f835634d40ca8177049a0a7c11f4caf886632ba6aec55f0b61356e2038d5988ea100a693c51103760cf46938175062e084c6764d57846a304a6aac42d080e10026a9c42d1aa3101c1fe4d4f893e037c67a4d4d856e0ae41134c1f859a307a6a5c155017d34ee21a8d3a9a930a0c10382ba98230b0c6084d47881a16326a2c19902f934b600f85171a5a085c1788d4387b615c26a0c46d021134fe109856e8b5f16bc69ec6db0d0934d628f8d3499bf10cc66f4d3b846a16c269cc42f05f934de1ea83169a6b06ac0c94d3384aa071a698c39b085a0c52697cc930dfd34b600f8517182a085c1098174837306e4617c221185d34ae23a83e89a530f746314d278a2206ec19e85489a4b0f9c691c31d1a4310b418c4d1f885a0bfa68ec4ff062d346e28e83169a3310b46684d178566072266ac34719a930465dd8cf10d6e304268ac57d0806100421c8d029a27181c2ff82810c2d344614386169a1f094c2f44c9f85aa308c0b0471387461c4a121c40307fa00242168c9e8483090c15882408e271c4c3664d0d863e0b52685c19f18253426287833105e1341e289841d05e9304618e8c108da711d42168cf48b3f09742f4432b8656167c3694d0599ee100a681c485092213e2680c6050c2e0abc3154cff8a260bc267ec67519ad33ee20e8cf9880233de00482f499eb15f42024cf3976a0b52678c62f05a9195e1b586b70cad33be1ed856e99db0f542b74ceb86de1b0c1f44ce985660ae411f4ce788220f9a672c57519c714342854c9188f63242670c02d1999337e11a80fc99bb00641998c0899b70cb418b4cd98a3a0cc418b4cd78336058266ac0190e1d334e1e882f0999b14746664cd187420bfa667c23517391bbe36d86ee976f2edc1b74ccd86620c62358c6b105f9332e1bd840705e93326287801d0e1e331e1788461198b130427c4cc388ca17a2660c47507d532fe163850f0a1532f618e8407181132ee0cd863499730c8c17e4cb7835205c265ac8a309f932ce17e8cb197b60f9a657c10101f619945f14cad832e064c0a48cab849e08fa654c221034e30ba44fc517113d329e1ee80da994b132c146813c99470e3c17a4ca187462eb264fcc09063a0bf264ec21d0b35304660883169937103c16c4c998342058264bc22f032d32560cc8160992710b41cd831a99230dbc36186fe991f1b1c33d4c8d8516185a328c40f0e1501de0618bbb0ca201da628c2c7002530de1638575186d313e38185ae9897145c17a4c3b8a2e007c17a4c1d858a0012608c39b06d5228e36383e6913f007c0bc471386d60c741bd82f08e2318c45d382fc8e170f9c5e982d88e0b0ccc013804a8dff11ec1f546fd87460bfa377c5b107d6186423a86068c830b14320417f82b205fa373c2c7189d1b5e1668c108d9f227c45146b3803230ea34bc0190e150b6615f82d885a70afc16942d7857e0b5a16ac2bf05a905860ac816085f30b0417c42fd85820bf20b1c15902c50dae161836a86db0b0c1b6436985860da21b7c2c306dd1a3e34b868e8d231b5c35940058d220012337c6910cdd19a634886688cc31a4433046538d22194a333c6cf0ccd197e367865e8c9b) (ReplayFast.packedGroup 6 0x3a9474181a902d6059c0b482450a0a141c0c4801303f227dc71480dd07ae32120fcc56d1d0635d415d82910126035404e824709da13c426684ef09be136430a813b06a607ec0fc80990fda03dc3fb41f98f3e1ef43d687b508aa07e2123ce831aea024c04e83bf078613d427b83d107a6185409d83770b2e129c1fc81fb02160924123827505a202642c287c4848b38f474181a903ba076415d82971aea0a6c0ef8c7d01aa091427b84ef078627dc04ec34d0f5e0274394434d869a1cbc050873a869b026404e87f4848b3a0c71e81dd03b20aec14b81df035231f406a816902ce05ac135829b04d20a74239829102160914309824904ea0b442c287c5105a03c43ba42d18f461d64078880884eb1f0441480f10ee1092649889a113f238ac52442478fda1e7c0788754848b3a0c0cb800f0a1638f40d48c7d01aa35d475285810ae615dc22582d10b1e35f436b84231a5a1c1c625834d070613e426687b90bce0dc40fd8247048a07e43f5878101c61d52122c8750f261db440b88710b4a17d412485d283f307e41e782450ab6220a122c457048a09e413a878288af12dc258878e848f091c41e845f0ed1091634a82450ab620c2123c45908ae1dc2122c245048e206a0fdc7450e5e1cd439387370e9a1d243a081fb04f214ac14947b99d163aa43c447079d0635d41df8ec70bcd1b5e7418d7509ea130425c857106ee0efc74385e790a22162168cea50b32185475d84f5097a0bd41a9837705a111ce7418d751c7a077475287b9035205ac0b385e718fa065c006800f0a1611cc2f585730bd911ce71e84f309ee13bc75a847308ca11ac237870707860dd436b84a905a1179e28285230bd6179c279846b1d8718542ce47b99d0635d471e8ea5031e0644006800f0052009428285230bd6301c6ff84f309ee13bc75a847308d6100438383c3094e0dd4168c7b905a13a967418e3d0a2206ac28f8ec30a8e39f47658ea5039e3b060ec8ec09d4b07a40e58ea49d9707440e981dd03b23b260f782ba9d8f3b14754c09d1d513b164f783a113e13b0e71e8ec31d051ee652389f70f722c2a168c92915c204041684ec39cca144475281dd1d82074c0f782bb1cfa35dc1ef8e389cfb147c0d5851104b2094c73e81769d83077428f81ab0a22072c69a8191000e0a5c0bb824d05753a960d58e7f8a2237c60e781d11cfe37c40f7824d1d493a660ef8e989d7f0f542b54ebd9d6e18a261cc51518713a660e781d10ebe3a6275dc4c7106d201640288519d761ff42af88509d77156c2ac87f49d7313b41cc4eb7854e21e614e81d2900b216443c855d10093ad6237846b05e53ace14f8e349d630a9c4134ea18c06181c2ba861690d3007c28b8ea0906f37e473c86148c4f139415186268beb21a443a85f10bea21e441b84e5053a189a625cc4b06e93abe26b84f908c611841794ead98ae137c179846109f1312e00f851718960ddc6bc846909b212e462a4eab86ea1c7c18b831b1cb3135c72c4ea98e5e0284394409d813a026c3cf4ea78ebe07da74cc01b03be36d47478e9902f13a9613d82ba8c7f11e467546098c7e1822751c0071d4307440e781751d3705e474a827b1d35349e28e8017004e349a74cc27b1d313a7e13681289d3b07440e78e9b85323a6610482ba9d2f132409e4e9582f209540ba4e93802e06dc0bb4e91864a0b52747c1df003636d412a81789d1b100c230844c8f1327d44e7890513de0c8c09787889d17265c1d489689c3b00b470e4e89818600f2740c01703523a02743c9f7074a2c02742caf306422b92741c15b155d3a060ba828302ed39fe0d5851f02ea39f600381949cf700b418d4e798502074273bc27b03a139c67388e669ceb36a40d48e7389fe06521cbc3d107810e4e1cb84f5072539c671e81dd056e056c0e8827f04ca09ec5578a4703e227dc737899f196e24bc06a8e2e996f005c65b4e6f8d96006c048817107ba06a406d453d84ba14f40e4482789ca18aa2d2c82710f2169443841af804a06bc0c74d758a4a35d2736c101007d1b0e23c86c2808f11c40234e6b8a3e3392734c49b19e9399e0e9827d039d39960f48213039d398e2728628855b0994091824b851207420d1c15902b600c412582ad034539861f182190add396e72d871e9cbf0a5c11f4e5d8c3616c272dc02d06ea387472cc46318c1395e1d2836e8d870dbc36183ea90ff09b4301860703a215d464647b988f605043dc47e18fc214b443f4e5584ce0742729c0310ed93946395852d0e91393e1c3832f09f13926292802d1c9139360e782971c97093c71f4e498326093c0e982971c8339040e94e478542391627181569c8707840e84e41839e38fe107827d057538f60ac8a7c9c77104c16b4e398356147c2a54e37831e38d614b81d29c6707640e74e31805238a2717c12f01861c9a716c10101861c8a715c14101861ca2712ce2505b138a60f880b69c4f0dec16c4e2597a60fa267ec19b02fa33f433f468985821a22711c3d51c4308342b84537863e14dc3668e1f8d561ba270ec525062d386e1ef856a9c33138c0a94e1781fa0bfc33486ac9c2b1184709c4df09f1384614d84dd023e0552707c55508fe0dba636c21118d938361618bbe9c17032400a8bc91c13022c703c2890271381606e8e038416073a700c5b91a1d37fe23285ea9bfb138415185c10c4d))) (q (q (ReplayFast.packedGroup 6 0x202626b8446900b19ac08846b185820c7c358480383e2064a3fec0871d2d1fde10880dc8feb016c00247ed883e108427c47eb82b600123f0c05f19211f661d6871e8f3f154c02e879e8f970c641e9831a8f8b041c3e0c4670f7b11b41fe47b98506088a3dac37707a21c7a3d7c01905dd1eb625d83948f53023c04484bb11891b6636c86768f470ccc6c9479f85860e945df436f8d760dba3cec40f05ae1a745e8873a8f2712ec17983d91d5d1c8616587208f1f07cc0f582ba8f13007465147838b2a09642ce478187120dca3bdc4ef09e20c6c61e83148eeb0cbc604477187a215f46f7857d19ea3854201476d882a1c3a179c2c705e51da632e86788eb300545d74699857e1a623aac51b197d1d36157826b1d6e3a82370c2c50dc11d2628e83310a1e15223a2c1ab0a911d060f28de48e77103c1f447378aa213f2320c64102f91cd62b7854c8e5f00ac1da80b889ab066c64f42958af6142a000c001000615545dc414789aa0a540a3472b8a3e338a394cbb50cea0b5c07381628e4f095412681948e47048c383c4bf02791b7e19e8027062d113e2a98d628897113c277844a8daf093c1048183038d17d627481568bcf0afc1618b268ba70e2436f45c188d2118418c45a589da13d41e0458f87ce2f4c16b4585854613842e0862a88e70ec41dc845709f20cbc18c445f876a0dd222bc2c906023ab46bc84c105e50d362918bfe85a311942f2403d8c9200f213ac43107cd092633086a0848f0f8406d41fb86ee0f5c0fcc4d9078506260ca829f049a352204cce831c7a3a9404c81fb03d207c413a81d11d96077c2b6829101aa0924003802d08ae07e40c48517069e0b4412f89f7133e030c1a641899c7a09d474180991d960924003802d02ee095c0c441f9848e07e412b834f08b3145c0bb44579d0607ec71e81e903e209d404c8ecb03a2077c148892e84933a0c0fd81e903e238f404c81d103be09d4765829101aa3a942b6824905a2095c1288df702ee065400f8525069e115c3ec81f910e220fc298892c88af38f474181fb03d207c413a80991d9607440ef8291125e38f404c81d103be267c74181fb03e227dc0618e3d1d0607ec0f481f104ea026476581d103be0a441688251032a1494752824904ae05dc00f834f1bee03541a6c72b0e921cdc2968e84831338f474181fb03d207c413a80991d9607440ef829103ca00040c489f7133e24bc57a80c307520c8c1a680a483133a0c0fd81e903e238f404c81d103be09d4765829101aa07947528001133a27d44968af3018606241d480a5063a0d365fa8da485a338f474181fb03d207c413a80991d9607440ef829101aa267c4fb8e2d125d092674181fb03d207c471e809903a2077c13a8ecb0522035475284ff032a09441244291804a005c148825704a239cc0bb429383be0742148c04918be36ca13cc355063109d674181fb03de07a471e81a71ce20aea122cec5040b0e941d48aee83f702640e9409d897a185204cce831c7a02640f481ef03e2072c04e82bb04f609fc1328cb71cde035449789f7133e38bc523409d9d4a3a0c71e809d0276036c1f083dd07ae38741ba8e8716262bd44978323107104ee0128cb7049a39d204ece3d1d0602740d3813b004a005c024413b9c7a3a0c0d38ea50276006c6da8171011a13fc28b824d06f6065401681fb125a27d45728af307520c846c041fb93ee07ec57a8ae706460ea46c041fb924e24940d1c3a91b0904ee71e8e83013a069c752813b005a3a8c28b834f133e09140d18904827738f4741809d0276092474a413b9c7a3a0c04e81a7003e09240b9824d04b208840ca85250a460d3c09d892d133a06244fa413b83f608144938925126624c418f813a840b062410241fb91fe265c4d181fb134109267418e3d034e13fc4fb81950ada094c4cf8275125e030c7288246813b069c12b825102e205cc0038e7281333a947418e3d01320ae40d381cf03be02740038029005a009406a8249133a27d413a825704a205dc27f819084eb38b449642498572035471e8e83034e3a941248191049a094449781770a2e0d3c122899e84930ae406a8e3d1d0632a40d384ff0a4605dc12c899f125e27dc58e8b1b018617443a442478e8a394c3ec4245831227da102c9ef13f627e40fdc32302771744421409d9c7a3a0c04c81a7039e077c15a82b905623a940c7819304a639241268251046e13fc74981770ada007c1a7813b013a0e6c741818f1c923a941a7822f1c7a073c0ef899f034627dc714813f09ce05543158c7903f6081443887d90a6220fa102c7e1163a186c58f41fb962e2bcc21a8e1683f31d143ec8035107d068e1a7892f0313030c3918737006e1caa04ecea501762014315862509da13a463c813d013a1e244b4413b9c7a3a0c04c81a7032613fc0c7824d1d26073c75282b90ada08dc0ef82b101ba13c41eb862b100902660e78ea51d0638f40ee81d903be0aec148829704d60a6c1348d7508e606240c78029004a03542b689f7013a068c1e184ed09de137c30a813b02160d4c04c41a3813a3a0c0c88523031e00946ba84f509e213dc1e986150276042c226809983f607e410281a304ea02643d4879d0f8a1dec3da852d04f20a4a0d1c8030f961e043aa8279034507e63fe80990f79062671e81dd03b20aec14b826b053609a414e847303be) (ReplayFast.packedGroup 6 0x39c41a4804d03322a746c38a8d16c609245944d87951e3dac57b4a9d9b0e2a745c7824915c5361e7b48f6b1b0e2ba27b5c21f08223d623b4c76901d93da66c38a72823b00341b8811d01713d9e00483770232022a7a1c9f70f8314040648f431e72038429f8f650e3e0edc3e08e709ecb0dc47a54f6398d60f0a7b0c6c507120ddc26c80091ec1382670483c29ec3120c1f98e0909f20d143d7453f801a002429f4f43819200241bb8f431c153d7e63583771ebb12541e14ecd9c2e3b327adc101043e10440d08f5981da1da46d34f57864238ea612c40d18493d5623381069ea72e9c6684dcb9e6613b427884ef1c16372c696c0c9001a00246964f5186421b327a7c413171d34b667d8d2d00993d3627684f50775092610f841301da092416c4109821201227a5c00d1e813d2619089529e8f0c846c14f45833a06844904f43897e022a5fdcbfb0c093d060648f3309ba02e279fcc5719f53cce0068f329e7b0c8c0d08e6c9e7710c417f4f398712146279bc41106ee11d41f486bf0cb619d4622c009043e311279ac43119613cbe0068f2e8c5f18bc6be4f3381922f04679c0b9054a055217cc431063e3ca417c86a306f633ca798c40f1ca53cbe0f88edc9e5b10c423d8bdd87422f72795c40f063e309616b8c251e5310c417e4f279b4a013a791c139010e3c8a792c40f1c7101fe09c807f1e4712fc1bb4109820a0424238804c9e4313b427984469e3f022404684c902713c760ed81d09e3713646bd4de5885a37d2106c02d0dbe06cc6c481951bca083278cc2d707ce0c742168db69e2f154c3724909833a066c4844f159ce213e41d683749e27140c6d14f11876639c2653c089194e0242787c00d00120cf40274f0d8cfa190a215c46108553c2e36a854f8132153a784c24d19213c1e27a83c29e0b0a0c73b4f038d5a0bf217cc37706ea11d41cd83eb17b60be2780c4f308993bfe15385c49dfb0a5c15d4efb875a13e2738c3851ce13be61d9843f0ef538261c2837507ae3822703ce0701193bd614b8ef49def0abc15b82b5047e07240ca4ef18a0213fc7784ef5853235d2779c27f02713bc621c85c108013bbe10481c89c271c7c3da8e129ba713b4277842a91e713d427b842a91bf00940ca48b591e6237c07988b491c713740a948bb804a374a450c8a111c603c445d48a181ee03d445048b9917203cc4704eed9d9210aa775c10711713b9e1528156841b0c041068ee69dd3082c06d4ee7860233b42a64ee586e20ff2771c439067236da047c27d011d0836106854c9dc312f43084edf87ae0f0a76ec4ff03a6073c0c9819703623acc71f46e38dc6162a76dc55309f93b6634f86c71daf0b6472483e89dab10a419e86df03660eb46c481951aee37942a64ed382b21b9433e819b19ae3a9431a4ed18aa228ba704ce09011937562178cb486bb13f4372869f1baa0b641ae8c1c9d9f12241bb4ecd8cf6058a713c2bf09fa1a7c37084751c4d3b2625c84c106ed3b1e0ce8eb49d8b017c0024eb5846a304c69e8c709d5f0bfc660c39b1981360e6c182d69d17056415f8e8b07cd3ab60cd8cd71d5305f4752c1d51b891dc624d87630ee21c7a74ac4b909f11a0634083e69d171afc5da835b05b110a6013833d0631109e21484f3084d3a1e13686068e23017c3884e8380be273a31cc7eb0dc90d6e1ad835f0c7139ee23c85550dc139d623a869f1c4f389c1bb4e7386421a7634e82d69cab078472a4e71871613e2737ce590e3d396e24d87630716344a729c3751ca31c7c1bd84751c49393e37086991c9311d41bd83769c7b104c10f82bf17861b9434c865d0cfa0dec622c0ef0c8604b46224e39886238de1f386c10d7e2e9c5da82d91bd20bfa389c05d0e2511ce28b84729c67077c7374cb5858a32d22d5c5510b5533c615f8cf099430174650429183520a423c9c2c70f25115e28b84569c5f0b1c7574e2d858e3ab2715ce5b1be938a61968e4e9c2f056431d461d857e1872635c3d118d5317e2bb8c5e8fd70b043f54e1583de38da702c7f71c09383e7248d748ecf143c3b34ddd83d238ca67dc0151bb931d62898cfa90e30b0463a48038a3621c20e2c0291005070e0e282b903851db61a1876c8457146c1154e0180be383a6fcc5111c711ace01386b28bfb0a742fe47fd85121ff26fac5251cf51b7e28e86de8beb0aa42fa4db78a4a36da2f3c2c10bcd37ce1638eb49bcb11947004db387c637d26d2c25f1be5364e2638df89af3145c6bc4567898a159a6c0c475085a10126bec32505ad06960ca8197034e06947644d63809634b612d810899c70f5c06c4cb789ee0e62651c28b0986185264fc2c90a4a142a648c27b045931ae27a84f707a60bc41778513084930161c48c0502320dda62fc41d0802002460444ad8752079c5f444ab895a13b42554c5d886a0bf261ec4ff07060bc45e9c3d306e917f62fe8bbf89b618a25dcc5530c7923165e2865b0c59220e291850a904f18143018579104d21d62bd8443080921c628685d70a890006000863690b3185c3024851896e3172421c5750c0d20fe1c4801d0d8a0ddc22f883d8e360bc241cc7eb0d5a1b32418c00d09361d8c1fe84c1105b170427c482981d20b6234ec69b0d3a2e9c5e886cd18d60fa240dc20703c5163e006831706360c74216858e902f12fc70346398c720fa213cc7cb04f1)) (q (ReplayFast.packedGroup 6 0x2b9c2068e8b06c53e7e01d8b009f3b10441f4436f80be0e8c7b6836e9f37094c2f64f99853605527b7c50117f13b7e76f80df1edd3e1e7c38a4486c710c41b14a4195fa037c5204f978a02344a1b1c2c109fa1aac3638f3b07d60d8c31e4f9588f6154c3704f93821a0382601c10d18053e4616083a300a52fe64718bf90bea181a7bfcf7f16f2143c59b4f7f8a1a144c5994e3d863e3ca26efc43119a12ca618f843116522eac1b386b097570b045d58f289b9b10346e64cf38d76113a610c2c11841092e6ef8bc0807700ec7bf80df0496291c02b899e849733cc1258f6099e733cc28880991c7a2c4a679c24b14f92fb61ee84d599e602ea088c14117c62fb433682630222074c23a84d49f1f02645eb4e33828238ca71ec2c1000a3e0254fc511170d14fe29f8f768497092c0ac82c1153e38f47bf80df1f1e291c02b863b1eee2abc10f8d87034627da7c7ca9f1f172b9c7bcc51316353dbe5698d87143d38f657386598a1e2c4a125ca9f02b2057432c803b0582003471e8f731ef23dbc10f81a312d2092c0ce8da70cee2e7c6d581e5039e399c6fd81e3016e02ec1598f8589ce05527bcc9950a1e2672797cb8f0a262cf254fca9f1e5e0b047bc8f7f1f07037c5234f7f8cb22c2a7bcc41311893dce4be8e3d81be266a54fc15905822a7c79c853f1f02001402b80551c7a3ddc76f4e3d8cb2037c4f98f771c793ce67c58b1a953f00ec79c8a9f0a1a268279cc659007614fc4cd8f3901be25f27b7c9950a2626827b3ce3d13ed196632c8f251ec329f47a5c51715cd19667978f4b01323d845238f6f0cf62c6c20886431e6a07541cd865903a13d8621882c100ae3c8a7a5c5131ef13cfe10f8b1a9e7300ec04c8f771f0a092a462c05702b2087c4624f2f8076267a76fca351b0e273a76ec0570009092e4c68d8712d104d609a827f0495309618f8c249a5708546714c898a2a14042508ddb04da0ddc0ee8bfa9563084c2b84a9f8076271a54ecbd7000a0dec3648d2b06ed23d620882748233015c31d40898f6a0e6201dc0890a2e144c28783890076024c08c80df1ec201fa01dc2f71e7200ea45cc49b0e3d19ae7a5871e8a7f0c7c355869f1efd135638f81e50736014a044c08915cd068e54f805b02820e6c5dd8bb10e3e19ac0ea847503a2098c08a40898232068c04481df1ee6037c1498ef3039e1d7c09d81df039e3dcc06f82931de61b2c105875f0a2200246c380c9015e1c7c24d826f056a3c14056c1c702e1022608c81a30a322a741bd822901be135429f89f708260b6435086610cfa29f42098009043e092432180ef01fe075409681cf011202b4057871f07f20fcc45c88f48a7f037c54e837b09aa0264160841317ae016c52344d581320bdc53f8a4919122ac4645853f12620c8426a4c8b8582322a644c2c1001a3cbc76e89f703ca3222719c43501f904ee365820b03be00240fb8ca71c6604ec78282269d4b0dec622411982322c2a704c4a10e3d068e28a81a314f92a7617b837706ea00ec54e848f01263b7a0d1c1a315cd2a7e02d8ea483473d9c06f811905ee068c1bb8375153e123c2418e0883473e2c1bd8d0d0d3e3ddc34d864b1ece037c0d189f71b0e3cfc79e89229ecf046459e851505ee3d9c049803b06f6361c7c58d0d0d3e04647bb8ad29ecf3e2c08c89f7167a026418f8f830232290c17b8f6706f6068a7b3c37706ea01fc7b3849701a20f0a7c6c50109fe17642e14f6583361ad635a81629e7f3d9438f83b7071614040068e71082e0ff42338f3e9d4b2ec475280529f1714345894f8980b618f2704c0091c113e1e06f8b869f0b0c7c7c1c05b1eda33c43568de786f6379c3664f81863e1ab43508f7f8d9a37a46864f7d882e0ff25edc76309360dec5ed4f7380120e2c1bb84bf012136561608d9482333de428b838906ee1b1417b811909b20f940048f729ef7026427e4f799e4a2b9a7bbc19d0cf61a1c7bac1611d4a36aa7b9c0931ec53dc60cb824f03253dbe21886ab0d8e3aba7b6c2c10fe93da606480888d3b0c7c206869c9e87103c34e4f37846e065a791c0051d531ab43648eae965310c45948f289c9b0ea43664e3d955e361e27f8a8b83e231f40e28e4d1899135616a869b173e2ac426a819b1d511e760cc8048807727dc1ba839b02321e742868513153e2a2c54e80c1127600ec1918b44953f14341ba839b15162a740608a9f064200ea54fc3750736257418f8a9f0d992a8e0c98197049e072254fc2c101322e9c6c386dc94f729ec0cf8a6c8f3b046429f879d125e2a7c1ba839b06ee002458583f3153a030401d831d06460bbc572403b8d9a1a8c324803a953f143c573491b8aa22a8a3cec91b0f3a02646c38a9f12c1361e2a889550ec6258a54fc0091c79246e48d879d86420dd41cd86cd0d46192454e80c10077040401d41198232144c573811913ee1434545837708ea2a7c190879c954307c40e74a9f92ba0c7c3ce4a8b81922a7208cc53f06ee11d41ba839b02322a2c79b8b1a95172a2c36686a917a20fa42088aa09517246c1918a8b0a1e2a7a08cc37708ea1e74190892e80ff00241bb8375153a0f5c06d8ded056e046403f4c05974e377a5edc71f07363612594cbdb07d52a760048f670513023404582891e4514fe00680091e86037c4fb80c9180a3d9c1bd8f390a7e03fc08e871f076e) (ReplayFast.packedGroup 6 0x3f0e27086289b37366c0e64f89881e3b5a2cbc5d71f12165c26184229f77016c0a08fbb17c53f0619c85e30a893ebe02d81411f5e2f8a7c5cf8b0b853efe2eb88030a96085c6764681999e10cc3404fbd8132389a04fccdf199e027c0024c9d8b9e32727ddc66501f93eb65e18fa98db6397213cc7cb04f213bc1e04fa38ae63e262eb859a9ee70ed4737845e9a4b103c6924f6783be05e2691c5d70b8513f6207800d057e348c27e4f5988fe0db2651c59b1946165a79ec3350add3c3e13281e103993b7e0088ce49b173a046c581a91b5206540bb8207053e34d639382ba831334d40d58177031205d276ac7271a91394e2e485c31e7a0c6a6f0c29d0c552f5e263839891e307c470748c58b3a165412c8dfe8f83056c7c4479d9d920ff2319c3fb0a1518be0f38cce8493103c6be8c1d0d41068e0ac819d0c65045e5da854e822b0a9c731407f9f7e045403f8a7c822b0afc78780df022a144428a809909fe003458d8b13148e104c02f8ec50c5e2f5c350892f06f60dfc16b899f063a077c18b81cf17920e6c0f2805313ed045628a8f0f0132037c58d8b01148e104c7db8fbb13ed04462a88b9281db0c94678407f857e068c03f810d022e044408a821f082603b4462805f13ee3edc4cc824911e224a2124c58102ba0b3c064824906f6382c2798519067a34b2124c413043e003400482490c3a03fc3ce40ed88260afc4628413043e056415f800d001218ec002862d17ae19ec350865b06f6369c16b80ed188a066418e80ff02021f02088c07f0346056415f87f500b61a840888159057e18b432d863b0cf60034004821f082623146d38bd705ae03b40cc819b06f60c7407f8c450f83013c47f411780fe04340d1858102ba0afc01d821f0826231408b899700b6017c4f78aef1b0e1f04553892711e3066c0808f58822f104c0ac82bf007623145eb863b0c5a265c1bd867b0cb6311203fc1a30b02057408b803b09fe087c20982291ece01fc0bd8b0b01be378422183f11496090411a88f09bc3003418c831d1bc2066c0ce890d08523e1a03fc117034616040ae82cf1f4601fc06f8a3500763d9c27f800d1dbe361c02a805d1ee6290475585191dc6394a03fc11715563e8c01d8f67034616040ae82cf09fe003476f8d8700aa01747b98a410a323ea476a810100fe0dec1244fa3822e3e8c0d14fa980763d9c27f85191f52037c51a820d12193ea6555820d12553e8e209821f02b20afc31d862d17622f5c33d865b06f603bc62280711ee53d9e51f80df15e1394e7888ed500fd358e08080ec8347358c0ac82bf022a068c7df8f391eee18ec02f8e5299270c9473641a3822a358c0ac82bf00b618ec7bb8f38822b3d9c088cfbf1ac6056415f84ff00b6050431d86310cf60444580811503aa05840cc8c93155d04466b1805b02b20afc0d18fbb01d204421b0c4f91a06106c1fe43599e0a1c9c111411582b2016c15f8be30cda05040e881cf04c6079408a805306b20d847d64c93801a06540c9822f192518ce3198d9687730ee41d884f89eeb11141dc831a9063003427f831b0f9614041d988309ac7358c5234f0f822e2c2a6b1c11701be2c2a644cd63009918f604c863c918f056446341179f7e026408b85531f79309604c8004939702645dc4117984a2c047df8fb713ee3efc2078fa901320afc002805507ca045c070473789420dda08bc0991f6e145415f8c89022e272c7d18736984b3efc6128e539ca62c02691ccb50d3e348a743c19d1ee9394e7db89f6984b2c046128a7c9c9f3ac47434c259f7e103c1678f0f0a5214640ac8fbb01260afc2808e531db23ea41d98f77000a01544cf8a47155e383c0f78e4f02ae30942a88eb1163e3a1e2508e869e1f3b647d4867b0cc23ce4589821f1b4e03b40cc80ff02023c3c49743c58aa20f127dfc03b15e925be02b896e97df07540f28bee9f7b0afc7d184fc9f770afc02d814117c62f5c336837b06ee0dd423a839b022a1d040294fb9851618027dbc4ff001a3e927dacfa7092a122478a4fb38bea049a106c20d08513ec615f8bd69f5f19b408a4c9383ca324a053c39b014d3eb627f800d00ba30427d5c6c70e113ea627f800d1a493e9e38f8f1106ed04ee21e833b0631045e0ef82930ebe073c08b813a9f4b0ed47554d258d921a846924fa3881e13fc0068fa18d3e1b1c692cd2505ad30961d983ad18493e7e2198cb49f1b1c7c75283749f17172479ec2a31cc53a961b88e1d1cb237d2745c3391bd710f418c4dcb88be0ed470e8e6f1be9309661284a1091618a427c8dc1887a3e32612c3b306ee39c421e8f8d1cc6376c1368b298ffa049a1b2c4f309ee0e44705403b80763d2c1b2465d8132370201dcb2906ca1454288803b058202645858b1316022c6c06f831f082619745234b2986ca1454288815d1ec22c4c6128b1a8cbb017c6f5436594fa0d9432e8f9f1f16056416084ff001a2b9c585865901be291c02f862d0cea369c0cc819d155e064c0f28f911b0e27da32ec3651f3e197418f815900760b0458580df148e017c762862d19e21ab4324837f0d9a3cf44cf839b074624bc6e589f68cbb0b0479c841302b22c2c06f8a4700be23145f1862d17ae267c32e86751d490d967cf815916523e2c160841111ea0d8c79a86c906ca0012594ce8b1f3e05645944e8b9f3e10c40ac8f390cb2)))) (q (q (q (ReplayFast.packedGroup 6 0x362612d8c529b0b13042124cff8a1e152a649c4df089130ae6f985ea978b0c8c29c8e1f05f9084628b801f036a08440284b9b8cb6358a5b2c1950412065a0d6c1ad03da36225aec613013a080430a4b5788ce11b420048b588c62e6a428c21501b91af62888c2a8d1f108c67f84248d1b1a3452c8b5d16ad1a363468b6508fe296a346c47b08f229822c6c51702e914de15081508837132c30b43c984761c2c11f438183b206d40ba4211842205d21afc2850279080620d900683af094445a415984a2042a034c2c1033a056418f8d850a6e1b346c186a3174e12cc33a816304e220e403481d706be1b720ebc3c904020e0435e868f03ad09de1268efc83fb0b1431d40ef8822369c3218bc501de16340fe827703ae1a344284be79a16067c5f38c92a037147428548b588ce042a450c8a111692d0e25c84db09f12cee5a1847b08fa2cea5a1cb4308fe2cc280cc82d0785116600f84589ffb3b247fe501787aa35da80ac4bb06e212a2809c4bb0951403e80784aa95ab104c2078ad4a023112c2248463062d403e25384bb06e93e1605b8f8501754036014818ea017131409c47299d6e398a324c2b7027100fe324819b0e5200fa804c577001a100400385131fe5401e2bb8402a00b11bc2f250038b3a165423782590bd540062bb841d08013ffe2828377080610142608ffd88c2384a17dc32305f53fee25c84611ff3135c27c4ff39fe630227fbc7b50baa1c7a7face59070e315c38f4ff385ea39642014ff189be0f02663ccc7181134de19a8d370a893fbe1c482f09daf081c76b4fe98d0e2f2a7f3c4e70785393e7278e089873148461c4fc18f6a1c76264839886c315f41b04473805611ca1aec50d0e390926012835c82b7056c1244f1785863c5a76dc2c31db520c64188e689917056c6454fbf858218ea762c2c31d8920e616088389b630b2c6d84fab85962ffa6c5c0251b153e9628e8fc09cb715f472d429185720a423c9c793187530760ad8c1c83eb148c0fa4ed98a1a3b627bac2cd1b613cde0158f748277148409d4e8b8a3a3a2a62fc51318bd33ee0118cfa8e0b00643824c758aee31d2214c51d08513c9600a80c9004601325dec2cb17793b5e09582a503ed3a0674084971f4d3a067d3848b1e2936766ce8bc89cd70b2c0094e3f8052004c71ec507151538de1648bbc8e17148c01481f11e6e1c2a6b5c52118f5357e19e854a9abb0f7c69f4d479bd20b52697cd2f041b143410641898a220622106c51f041934be28f86df08520cf40d984df0a9611942244cb5859639aa46fc51f0366237a27dc51f09f5300e2a98d2e91ef06ec00b81768e3b146c36f833d1f7d1c2e0e281f103ea3902380c2cb0c8919c60158fa489fb3eac27e4651885e103c71b460b8d56379a27ecba7173e1b346b5817c89f707c462681c5039e09ac0d88e3e896f1b24350840d1dad0d7674081a91b5207647f14005857e103c30584fb1fce10c4328835b06ba004403f870b04ea1b045d38e3d15fe316c58283e509fa112c79a8703173e1b1c36482cf096e1604002842714ee357c5548241046a23da25bc011160612dc672851f1551182e7f3840f08620d8a25bcb05199e08d46ae4363813232d21aecf251fcd04c604c836280cf0afc1ae40058e0219f43308159081e300c38585ef057e190c10f8d4701de09dc25b860b0e3a19c4098806700093c8e04c8f229dbb026476e4e39880e1672385cfe9081e13f457d843101320afc3858cb51c720d6c5834fed8b9e152a7f5c5511c4f026471341f5847207d40cb4fe9881e3f9c04c84310aa232d27f3c4fd15e93f961ed856e9fc7385415d409f8cd22fac04f4fe1863a3ca27efc54b0adf085c2b74fdd885e0f9a7edc6a10d923b5a7cac57318f53b7615f8edc8313147c0c44ed98ae6175c2ca4d5f8a3e357a441c573110532ae63e81c51d6632aa5eec43108f22f72622c40f0b1d2d7623e8b5c89fb13f4292851d188a3e54728840f1db22aba727ce4f18f13b6653e8b1313ee3b640ce8fd98d0e365a7cac40f1ca201fc04c89f71d32267c02a858e9d0f2e7c33a8e869cbb02647ca4bb982b22ee2692c4331cb9311627e8521081e02645808b1d0aa63e7a54ec05d00aa26622c7c2bf153913f627e8b1d1fb200342c78b011f4a27dc02d8d248b1f103c03f801100be311458d8c190b1e2c7a622c47b0e761afc5da86750cb6103c03f82d906f60dfc4cf8e99188a29f27ecc099148e103c21983e70d7e2ed47ec8b0105b23e7c1bd855106ee128458f4fd9881e291c21980991fb22c7c2aa8f9e9fb3103c1f386bf0cea01fc0088c191bb62c6c0ea86430ca229f41bf8e99133d349604c8d248b1f15542c744fd80fe00445ff8b1f0aa213f26e4c47b1b913f5e10a80da9fab13843114e538ae6175c7294e5d846a397227ec09909f934be23d86c90d7634bc6e44d6b833235aa08cc2bf023105fe0ce8beb02fd3eb62a88fac9f5715942b04e51881e0ed4728845e9cbb11e472e8fab07d53f4e08080fa9abf00340048d5e95bb154456e45978ae6165a7e8cfd116e13bae01781011dd5349615f800d000a34927e8c555172533ae2a985511701163e675858e9ca714847294fcf881a1b827e6c69f1af933ae23c839b19d53f2e290801117fd3f2602d8a449f8f094c6ff47698ed2058a7e2cbeb0cfa3a1a713c40f1c4d) (ReplayFast.packedGroup 6 0x3ffc4678ee91cd641ec16d830907fd41ee1c183871812105427c843f07660c4a774c387000e0b7c18c84391c2502be0578ee89dab09340e9907b03a106362aa847f0c6d062e0c5818d1da936362928d8c9d37140c74d40d5842a035274dc1d11d36073a859c74d21412fbe6ed8bef18f142c680b854ca15f013c02483e106951b6609288ab025114e636c85388acf35bc24f8ddb04da159c09450ad83a2073c13482651a393c2e1d08d9f1db5351e355869f1a8e1b3274fc4a11d3d343668682d5064a24fa467c501093a233c2024d1d83d20aea2c5cf0b0b1514d629a8404919f140424e8ffd080522ce18d87cb0ba9229e24d8402877b1364006800711660bbc17a83d30a020ef4200848318ad091e105824685530aa4453425b84b606fa457c4f708ca36dc1e148ad804e30fc1998d1c912f082c06c489389b20f02446c26f0532073a309c8af0c2501c628985771a0901ae44688ad00e201ac449488d912e223403788cea157017c23f85551c1942a620c8cf720de0c041bb8f4ca0df0bbc17680090a02100a67bc3fd07fe140467b4bcf8a1e409c5e78749000e09746618ccc99030bd464082ec9f1f118c27c4e79859a0b2c26d84a2982b01647c748ef903631e2473c27d11bb09ac15d4541842e150460a48db86861c3a457c28b1cf122b645788ad01ca23ba457c0e901c622ba455c29b02ad229e2748154913b1304304c3d909f113461ee906e811f09fc04740f189a203c445580f7114d03c607880f311cd134646e889d01ea236a258c4b109a217c430445b58b6a330a607c3d1181d429e2bd84410809429613d82990575163600f802d0a4a064c6c684590b1a3b5614f8ed49d3b076474e8170a147105427c50a19c1212841368826a13f377415d82691d9542765ea8ffb0f01426e003909986ea1c6e38d8376a12f0e2462550958582233469c5093846a10d407d5009883a4022848c3d710a1423e05a81d31cce09ba846c46f18a9422e222831a94f729ec0cd81a115594226492831f124d3a16742908786460c9456f5085833a24b2841c8cd0d994206161863ca0ff41fc7a7c40f1e9d41fe59e841116952c5610f8b14a0fb2b9c1bf8b00a0f70a7c6a4477b89b21dea60bc5251bea1f2c60b4bf7999e05045fb4cd389b212e420a83b909f21c6c66950798a0a100283bc12f100941d601d850a97e32e745f880fc979b15445e644cb89960a3409c5073843e24c27f9c3d11e370cfc1784e9589be0bc41e88cc69bb3100478d84049b4315dc20e86e89993143c178838d199131c623c8e0c8e130c7c16946e99fe610022d6c00d0175155e02e8c248a6b13fc18d84d90f9610047788e948a67149438486e90ba216b42ab85350a66066418e8d8d1b6e08bc2168c708b5b174401685250e121ba46d085ad085a08bc18c8d8d063a3762838c38306e9370e01583151ff61c7a66fccdf1b86333a837c0810fed41b615f811705b141ae29084b90846110c3e58c170635380e06c8c631c0541a623d8636a0a7414c18b4f2385823c8a833c2c70a26220a368c51d0da1419627f830305e1418e287851d06620c4c1b882f098df145c63748d38886353a44dc89b11a52ebe00c8baea0c315f41fe505f83a6206c0e8505d8a160c44009505b8a3a32fa82cc8cd1e7540be004902ea0af110c6fa505580120fcc17a50538a42112235ec0170d7941462188bac8e833ebc3a0805286db154c1b6504f857e3092826c4071f61412e0a0861b0f9120160a088051775412615f90250e751b0e2aa86c2a08f10c44654d99857e3662822c51318f5410e072875a91c3087c47050418c56344a81fcb9f0db940f631d8f76a0771a1c16180590c7540e633a8da6a06f015c31d4e4d9eda1ab47265035800e30226dcc39b1b7140ce1d28dc98aa63722472c47b119522962078362911f239444780331149232e16288ca919b2e9c36e48cba04a0faa44bc8cb112e039c4664f0385823c0a818c3a9175940be1738402a05b147c65f502b8aa63832341c0a50d0605f2814c19b1d990dae2a983a106d53fa631d8fe8a04f0cc43875025984a1b22781cc251e0523061bf8de2917f230445f85a31185408e01b8035111140863668c250d5920e6178831d1071378e15f84131f1d308e321841318460b6204cc0991bc507f604c81fc85f7026417d4dd581323752033c09900cd163e04c858e988b0264622409f8132027a7d6c0991f59046604c81188c73026431c4e7b813239ea076c09901d93e7e04c8f9e9e2f026478b4fcf81323f3a7ddc0991f753b6e04c8eda86df02641b747f581321fd2610c09918412ec604c8bb09f2302647c84d95813236527b6c0991ed92eae04c8baa9f7f02647df4ec581323b12388c0990e211ac604c86b086b702641ad4ca1813232823cfc0990f3d1b8604c86e09c1b026470643c581320f122d5c0990b5518de04c8636995f026465745f7813217da608c0991821195e04c86568c630264318462d813218b25ddc09917752f8e04c8be28dcb02643724bc381322f0a36ec0990db9014e04c8052975b02645d644ad846a10d42564d99813236627d7c0991f5d407e1908cf080ef026403b501d804239aa678c09919e12ebe1658bae8c77026431d4fb181323ec26d6c6c70d7200346d640018132155400048f78a2223da77ec20f038d387e1998331038d)) (q (ReplayFast.packedGroup 6 0x106e8a284ff001a002417783171b6e17041f8868f1d921692146c28d0835454e70d8ebf062d42968a28f9d19ce11d4216837705ba36da3d2c38709f114de85281d082a300343d2853702a20a940cb4b37966e2a1a8a8c1e51c1d453e02f903ca29b369c87ec67d1e2d228e2088da7043e3dac33d90fd01ea228a8a5c6eb0ac12cde28a8b36a29303040514dad9b5a3b6a4e5c2c31395451e23d8f9ca28b01fc57351439de613d406d4537845214dc3d25141801a0324884829b016d44fe161805f0c7544f602e863aa04708e40d24fb38e6e12841368ddb0c0e1ff47d94fe589fe003418b84ff001a0c6c38f8e5906e9152e2a58fe50a893f7e38f8c851c223132458c19f1b2d22467ef8544911f223c8118891006222c289dc2b9056a078c89cc88d03a144de24184f8977f175c69185c905462efa89ac525005a3042899c4bb18b212a260bc1d31caa1e3a25cc4b90b82305a88dc02d0a4a00643d1833321aa430418b50d598d6336a076c05906fe03b2384c31f0e12355417e41638342058a810c4bd0c2d201616090208b2f016c402449f8a1a165a058c49f01612ede2a98bb6919b0b044664bf780b62fda0c6c05f031922be23788aea18f07748635089803643525e7c51d179d3a7615c8e9ca10f421c8444dc3876a370a31fc5550c7d309e2348c26a1cb006488d4f5980be3d62774c0df1dd142d606f90b4982f00b460b47458a3e1d1286dc50321b5348e2b98d2280e3107403848a78afa229a607c4bb181d41d60089074916b0f4c45a4fef803a3fba80ac4d920290e0600b83809b17005c6c54fa38a1a3e8a04ec281013943462bd90d0a19312ec86448cf81be233a44ec46911393cde2908f368277009c09d435b85860d6a31cc2c10c711c4616187109faf175c2b9850d0b2a0a1c7d143e18b9213842e2404587c201147eb46b188621ac2812c027002e39aa75bc2c5204935a6006800914df1474537480385e2146c87288030bae13c42b78cfe8173003400480bf017235a475b8d66a26317342e28f212206138c873c46509f13a9e1f080d69ad300348738d688d5f0014552420b84163a9a193c3cb0a5e080c3578326a25f12ec26c83710946037c80a512d87ba0e541c8807d181109861148260a2570f541e0512988c60f8427c443d887a13e2893c41108262b8a6eac40f1ba909860e18260a24b2bdc10f8a74a2471c640b04ff995f210c45874eb787ba0bc244dc235164122666818cf4912b0a9c14c8600911713846f04889892a1c7a443ceb70c551b3e25d8ff881431b3c44588870142222207bc89b113203dc07a8894a2430bcc11144a589761364252491f922a24e40ce891e9df713642448efa919b0ea42a888cd05fd447e29084430625447687a849309f1446e1a282f308da012a717cc4b07060e1c7178e2d0e3d2ede1d08bb719a1446623d879e847308e411b82baa22f005471b4bf783ce2fda88ac49b06e5444e006800921820c623cec521059615ec221850b10623e2c88884830f39444622183b3075a148427c908d08d60c6400690b6a21f0f6c69f510d8af61012610c4e7016a22aa305c2bf063e30843058f7aa0d30dec02f9068836b0afc19083a1204105c60da81709b3f0c8c6cf90f8a21711ac46d5109804603247c2510780b20dfc32b4ff3856a07848564fa5805a14940c94781892e1e02722c51d0662143c2a28fa50bba11ac5e74da18c1a0e5217dc2c105f5317671482f49513074430184c7191929be1988ff28acf144c6d040b1859a159c1368c79002604ac05884eb854a3912258c1a116290f361e684b089a7134c2754915922a2a240cf8a6e8bf7317435590f8813b17ec04e5105803e0622881c4f109ee111a880c0590c6d420602c90809993007466450ff870613e285dc6c51fde2f541e990baa1fb067435a5059858a416287dc41d200d43e61608f7aa0e30eb483850f7863e317229ac5010a693bd6114881c9a6b09ec01685251dea2d9469a50f5880a100c879c43f21e3106427c50ef870e0e0c1d98e290a4237ac27c48178116205c04650ed87b20e52875c5150aee107461d82f30b2a11bc63050e989fe14142cd508b8a42422a873c3d307c202e2872cc0910060f6c3f650e3875e0dd27f9c50f06320c5c7f9850f2181324e18c8c93062d438627380b51dcd437e1ed8cc6a05f144c20e857705da40bc60450dd8aa22f0a638c55518e1436e01d8012815f0f5c05741958c62198c07c418b8a0a14040ca81770326062c0ba41f5805207d286cc4d70951420e18f9082a1af148c0d38237032143560ef8e99039e140c03f90d500252fc611a8bf0a1ab376c72a8f1f0152082c65380db09ea04e283bc05520ed434e02e8fbe9caf01742a98e56a1a3002400390cf8a42110c866c405080220b618d87cb09b212e441650cb8aa23dea13bc27b04ed432626c83d109f1431e0ec8eb70575431623785e89e7b14742a58f3d0a8d430e10482b905663902860c4df198d42fe28780190852335461f86df08c2130426f8ff309f142f6198851d0a1e110c2bd83190626001c006902719a6101280dc2c92035392e14b81791c9605da691c51b1a45409681283e6a1771fb416d849506ed42e61619024a16f15ec2018401090610ec27c50b5893a0e241c18387082a13e474b907b89ce1c8274bc12b024a09fc74b4ee9893a) (ReplayFast.packedGroup 6 0x2cc62de82a31f5600ec16282c10ee22d82183c3c322290a8e16182c116b1022682f82a305820b0c15f8b27011230dc2de8c3501110a8e598905f011215d415e830719ca0a8a599c331205d0a8e2ba808920be2cc418382c3057e0a8c61b8b3285470224598844309c218ac2ba808920be2cc418384430c320af421682a3054e35d460c858105860afc2898b3716722adc0ce9160860f110c27082c3057e13fc183851d0c560abc1588dff166a1074890859aa0bf417c01d87711661417e15e85750a1602246b8c5bd186b13844434089857e0b045988089186a126c3b8803b0e3e36c41858ade986b0b0c15f8ae10113022459882c30582144c20e801d1ae21e246838c09071a118c27c843f16b102265988575011245f482f85ff166245f420e85130aea022482f85950b3a096426b90eb186a09ec111505f883a183430790ed0f26027482f51879036074a876c07121da40ba8bec2bf05862cd4044cb3109360ddc598849b217615d42ff860d011142ee0388ff5205d35c600e90ba96632cc46b3c2c1058a2d82598c575057e45f427b846308ca11846b38b310a2635c42ca8da105d9359e8be82bf058a359c6b88b3c9acf0afc1628d67061630dc59e4d6788c211942318575230e144c17985950e3e02740e98b8103a1352e26a80dd1ace0acc6a5518789ee13cc8c2c39906e945f68be84df09ae460e16182c50e3e2bf28bed17d22f243fc8c0c2bf058a2cf28bfc51d19c943fe1c390fea2fb45e48bdc3751df60dda8b6c61b1dea294a825c37506ee0eb489b4b538c362bb2529c2bf14a62d4c8258a08a2d73f548b54ef58a5217442f2888096f30afc1618ae0952f0bb48028f5505ea007418e8c3b058614e43b28a97058606845bc821f020245b43ad47658586245c4a8894f1296087c2e88ef48a730b0c3b2891712a2253c29c894a8ecb0b0c3b28a97952e2a4c54c85d102021dca29cc5391b4d1d9616181011cda1d943a9864b10a219dc39281611b4e01bc4de517985860b1457e517782021c928bac443111545ce85484f897a72f4c176486190c2039c072881f06be1e6a8b8c61b025e1e6a29cc5d10a7145be3bb85f10ef145b661d8228a2d7186c3bc516988be12ec339509586c632f484a4d1d98f20ab468e4fd38bea44c225cc525080212e42024d218a3a1f2c69083189e1312747ff491f89161c7a48ac915123d2aee3438dd6922b245478481a115752f661f58bd91fa5459e8938b0ca2cb13bc26b8355062544de2479136a2c71b3c38f4d3d846a34f46675161846a355c69ecd3d0b61457e0cf8eb4a2bb350c55882b71e3d194e32986c8a0e7104c83644b1896241ca784c19b1229348619c84f881f739b4080831d1a4203ea140c2810b3936166048d8505e109d67948cbd04e91bf621786fc9dab3c2476a4b31858a0b0c5984d499d9211a427c453783d607cc6a4853692cf016c4b3496580be01744b24171802e07640b840cd819a3e1225cc02d0971456e2aa86e482c7058c38cc7191971456600c8e6a978b06845e2513d858644f28abc05d074620126dec03b0a06005c6de50a5807642928aac2cd1885189e6fe86270635453e0158c1ea28b10bc2088eb6a207037c3b850dd885e3aa2852c4430a693c4e01d8f129b730dec20383751b721002845c67b0d0e3ab26f3c0151cd50b4e355869f1bce0b4a82bc01d071a0bba0e3c185062600ac28e80271866071a829c3dd0d9d40f627b84f120a6440a694c0811a512e06145881a96d728bc5b583a317013f9636283af1ef13ede231844683ff0acc0ff4c298a2a30a2744c3251d11399673285709f670e844384f97807620fa7bcc03b17aa3fbc3628f619d9211a479fc3b709f13bde01d8bd507120fcc1bb4deb882e10ec1fe4c8f801a1e9401d8009062e422c71484f917520dca0cac32f08720c6203fc14100b604040ca407380be272a01dc03b00fe3d82035c0c100e6265a01dc03b00d62bd2451c05b1c2d1f161c482ee83ff08547c240c789e6119c67d86e680cb01940ff80c68cb3155431e42479b4e323c673406ba28a144c58d865900d60674451824680d701ac55747a5865e37aa2e0cd2d0b57119c67d42dd80be0b0c81e4247a28a143c5898b0b048e01ac5578fb705ba106e1618b0085bb037c7db8a47229e2c02123c9f700d645142878b13228a144c12342899c32054c273831a848f2c6c557819d03ce36ac81c867e82a311ec23e8b0680d701ac7c98f7880d73de40868e0f03de07a46c3914509fe01ac8388fe507661e747cb815106661e8c20d84390f4905466c391450a1e145c27f800d0012036c77b82bb22760e24144406b9ef2383c0f791450a2e144c1148d87001a13fc2e0831b062e336c82b843f07f20fc416e8333048e18ac03586591e7e17048a284ff001a0c6c21690570a262c6c58f8b1d02a217442d5406b8a021f1408691450a2600242ff86070996072c6f6806a97730b0c5dc406b9e7e01ac4cf45c1a28a13fc00685c11b6e1f2c16e82e1112633da7cbd1450a263f943ce849b0ec63ac41c38f969ef33de45238d870a02037c58589f7058a155c58090a51f662f4486e8b1e8aaf155c78b46598cb245127bccf7922892a8e0cb8f7115460acc11f468f871e0bba2e0c3010836137c1cb4151a28a144c28b84ff058a0b0c407873314362dc404d80df02a1))) (q (q (ReplayFast.packedGroup 6 0xce063803322f20a3427a84190546110c1f7853916620bcc176856f1bde15dc5e782d08a73031c14684f522f20fbc2fc8033054600ac27683010a720b7c8a78d4a844b08943d94539a2f20a3420c82a308860cc426183ef09ea031c54b43ef80660a8c063850f0a2e0b4647881c2851b0b0c16091790066031c1468b59087e00ac1dc84f919b2336c196852505e6070a146c0c71b1200cc8bc8199058610b420e82a3088643cc1dc832d1c3a00ac66c8b77051a1e541618b83011245ac5c2428d96fe3ad456640c79b1200cc168828d0032118c23080c6851b00cc6c482d122f20a3487982a2851b0a348bc879305450b4600c80230682033c025428d8ae245e2019c2c3057e2cd48bc82a3087200cc8798d89051a1c141ee83d711590a3615191790066362420e83ef0b6a0a3416180d504ae14e4080905b05a22ddc3c587728dcf001c17845398586253212bc2c30dcd00ce8bc82a3087e10e42da828d05861e4c06a803306620cb427c84c3200a14e42638d8904ae1b9e4a789bd0f2a1b9c392425784ae0b0c49482c313321b9e16180c313e1095e12b873e8a7316d41518033066245e421f8439065a13e42619005051a1e4c18e81991876362429c44c38a2615dc46284c7097a01c2019c5b5054645e4146879301aa1b9c01982ed000e10fc261839719b1130e2da82a322f20a343c980d50dce00cc17682f3087e070c1cb8e1c806745e46c4800716620bcc04484ff0a02144c287831708060b440e18ee100660f54261403385861d3c5bb80330ee61d84295876e80670b0c3ca8777108a1d2c019894c8eef160c3bb47958202253a3bbc85d0a5620ea3a7c2c30eee21f43a7884710ee00cc295894a8dcf2cc417987930e1e302417781c30a0237bc70e83d10dcd1e4e00c8333105e337459882ef0dce14046f7468f82823152304c4f90bf21a3c28783528b6b0b0c160917908862d62184c01d0a26107468385f90c123022146d17906120a345bc8571854610e421f83330d1e13e40688d890e090a368bc82c3057e0af4160893d126e10e421f828d0d1e15c427c838d1af115c621f8571038600b43478792861345e415e802f0b6a0a8c21c843f06122de434784f9071a35e40e1802d0f251a3e00e84190d1d1e4e00e8439087e13e46249056861345e41518b79051b0c2421f8439057a007419684f9051a17e22dac2c3058216d45ac45f988321e222dad179087e2de42b8c3311991130e2b88e21042e3e92146c03b0025022616282c30b5e02245b84143828621cc422852f0fb9050e0a187d10a561f6a0a1c5310a5a2102044c143088615f404484f5090a161426384c31a2a00ec682828c8b0b181444585fe851b16bc5bc42578e96160c3a742258f86160c3e340e5865a30241768007101502260a1843f088615f42d7808905860afc3e283ed01ca18ac15782b104ae08943c98ae084af050c0728585087e110c31582a71aea02242be87c50bf20fb42d782c3057e095c294905b20360a347bf42578286039421f84430c56022415885b50afa1f142fc83ed0b5e1e52072c0890afa050c21f84430f8a16bc072860116f2416c1f6808902861e4c21685af08860b4412b8c910f2b0b0c3ca8b7c93630b0c5bb482f865a009c66e87af09fe202e1e88cda84af0b0c405879504ae093412a8d350d662ddc1618823153229c48af891690472dfc7638acc90170b0c5be4795858616245bb878b8ba22dfa2c4c85f103a162443e428d857e0b0c59c8ab7046a090441788230b12202a072c0890afa050c21f84430f8a10e427c85af05860afc6888617056e0ad4072905b15c103960448143088610e42f4828d07da16bc161856d16f20cb462985e716ee0394295885d103203a43ca40e58ec220ec072878a8bcf217c40e80e90f2d16be0a180890bce16bc2be843f0886126c3e2cd13111634022d7c5e70286460483889b10286179c8c08f2f0b5e41c421e808914b2417c2318461166244842c3801d0f89161e16280d7222a0b145c48a1d137e254c0618586a243009c8ac5115972243ae2e88b8e9e5f41c40158673076a19c47b98dc309ae128436284ff19ba352a2d7c1430bce460452c907120be15ac43985af09f2137c27088550ab222022d7c2c50286460483885e714b2417c2b58873087a2e44216846308c2119c59882f3108a1dcc2d7883f19ba035c3a5803312a9039e11480e7103916be15f82bd058a3cbc54d8a1d21d600b40138ad112a6066c2d750eb857a0b1400980190202254a797c52f1e5e3ad4569802d002600640808954887b111421e505f8a3a0cc4287889094b341c423289b189f2135c70945878e7e161c2c187331a221d3a2d7cd97046a16ba2f3c2c5057e179c2be89b08bcf050c24485e70bfe0b143029175057e26c676783871679179e24484c706ed050e2f38d670afa417c24281430bfe131c3b14143a0be359c2be848509e613b42f382c3057e0b141608b27083235bc2018a59001200ec3c482f5089a26c426384c90b4204bc301879b0f221e647cc848102861df282fcd670afa179c0448d131ace126c1514dff85ea39646044d71868213e22f3c2c50582179c5b04b31801200ec60445e7966213846ff800900760fc422684631812179c6b88db09bff0b04161877116b13156097877c986b43fc20c911518aa0bc259bc141147d) (ReplayFast.packedGroup 6 0xdc41e88089065246041fd8aed09e64184234846b082e20c46d885210afa327c120901b0ad610f47588d12887b0afc3f887f910021fbc3ff852b0b4e2d221fdc4f3076a0ecc1b881e507f615f441890611b62105c29081d304d641021fdca0d03ca079c7078abe87971e343cd85a30f2d0ca6788808906e20ecc1e884f9099213041949180871f00ec2854329876a0ecc15f83ff20c2037c50689af14ae054c34742038a7a21da0b3c3d90695022615f808902ce2d3c16282c116562cf42218b4d0c363f541c787e9221e21ec01987e307f600bc10188491cb20c0438f4203857e0b04297820307961bec348832887f70e3c16282bf02ce0b045958089167a110c7ea8b4f169a186c3f480330fc610fc21c8e71135624ec2688751018600d45038f7310910e3e0b382bf058a07541c781d1039e0a6459e844307f62d321c7c0c702cf0e0c1c3816718ae39ba0c3c38901be3a5a0c2c2c30faa1f7c3ee87530b061e520b3c16708c20b9417390c11ff606148799182830b0b0c160818507122d620c2c16709820b9417390c11ff61c7c1ca416785860b040c28167030e1c3c0038cd916b1061e0b381851662061c1c787ad18b245e420185050a020c5c0038cc6871f06140c38e1d02ce2cc4179808905860b14216801d071e302421e84ff0a02144c18b802708a2100c5488b6f15922dd45b98f451d69114626b84a308721b3a0c3c2a302cf061c0c2871f226e11941c38451079a00cc0b3445188a244dc7094451806611942a68d771a7e073a0c3c185058a0b040c3870f000e33645b04187870e06141799163058a0b045b0846708ca00cc04482c51c3a10f43598fd50ad6050c5c6895315362e2c568861b03361f8a0c2c185030e137c87f846500660b141608b6106160c3482f915305d3050c5c34187a2f2061626f8b3105e60b0c0c28387097613246f782010a02331c00c82291eaa09cc0c38b7c84e70b0c54a4187843e1e148218810830b137c27c84390546137c27c843908ca2cc401983711ffe1d9c0b3c1850582073c7108166830b0b04558816782862d9a019c0890066059c139818509be061c1f682e907120e1c1b890ff18ae38b42328b311ffe100c2808cc70032162410781e3056a11422c4c37103a2073c61082091d2e44ec228c89103910ba60b38273030a137c0c383ed00660ba42318c57226e42a21f6c46121e10ba60b38d7905da1ebc28781c302ce061c0c284df006609cc1e68d870785061e0c2803302ce09cc04483d307a235e40c3906f05da415c3d7849d0a1e44ec77783f6830f06141e8803304e60fb41bb4185811200cc0b3827308a2118c230871f030e1b14287849d16620bcc15e837505d2004c89d83f7041206140e043f79c82073c73382b303c5061e139803302ce114427b846308c21c7c1fb849d05e6022415e8dff213a006428585890386061c89d8d171c8116260b3845108c200cc13984f708c61c7c6ff83f7093a427400c82f3011240b489d81bf05660824720445182ce00cc228838322c5161e60088c48a7b22142ac885688a30dd401943cd887210fc87f82eb087e10e487f83ad060243cc89b906e85d741c489b837284e7059c0198d671c5e41c42b782eb04e60dd438f8f8d0d9e3fec7228cdd038509ce17580331ace059c838856f09be0f342248e4504e50f36180830d20e210f48778ec905d909ce0b38d6700660af4319907105d60c0486080191c5e070c70782090392095412e82b50112137c75e83b51a561124279845108c2185409e82ed0b32161c3cb8ea5108a220443e886b0b121d2c40e827307990bae6b3816700660af431990711c5e022427f85010076144c28786710e1a137c1868ebd1cd6006417582e903860ddc70782090dae072429e82b504aa44ec2e287070916161c2f3470d9d563e3401381c28c673e5c00e8013061a1b122f8c03b1cd50fe65c8861b172503561628a1f170e0fe42898c3f12aa16d406a89c101861d422dacf970ae3007473543f9858a2e4477a8b8e8623006c73542d181be3c220b3c2c1057e2cac1628167057e110c59e41678066059c18882bf05822cb41d682c501123f545a0843f0872412c16883db07ba0fe401584d487f30afc52a8a0b1c3205043d887c907df15643df4311811200cc16282bf0582059c5968fd5168210fc21c8b5509f244dc82582d11d7645a470c8a55141605043dd87c70be21f220b5cced19de0dd20b3c2bf058a2cf4063843f087200cc15e904b05a2059c0e981d104120fbc1fb8ea520a60dc40b584ff062214741fc84d502d230cc0e0416b84123aac338850b004e07dc0b582b1037d0fbe019816703a20b44044843920963aec21f8e71057a19cc70987b50e3e3ff470c830b061a0c0429c8013040205a4386913b07dd14e601d863282cf00cc16880890872412c75d843f1ce20af47cc853907f60abc15882b3111a078c0b5816902ce0fe470987b50e3e3ff418583010c660fba1fcc3f707f241721fdc439209610fc1688f990a72022413782b7056a3c141fd8e668a7319cc829872e87f70b44044843920963aec21f81f70a4a38ac75283ad0602384c7fe83ef00760fec64f43ef81123f5415f82011bde330c5298501112216242e88ae485a310e4825843f01be12743398e13051b132436c40c7857e0b0456f403396f245e401984390545)) (q (ReplayFast.packedGroup 6 0x3445945eb98ea0cb417590050bda1484868857b04a60bd42e6841911662d0c006910c830b041c139818503421d922e8c08905d603d421f844307da13e42618a96890310648798899223a376418942eb882a0cbc59882ed05de001c77840f5a0e20bac89b83b322e502860f280a101ea1202266ca19099a02822d4c5171d3116861f98b3087eb0b0c26683f50ab3174425a43f587ea2192266c101129512d6080895088a70b0c55440f581ea03cc3d544378982428a1fac0f30f850fbe681906084b3141411285eb056a096476142258a0a43a41128594879f12ec26083fe8113022420d43cb883a17940a18b7685cb04043a94203803236fa0e3c55f0aba21ea044c089026f0afc573409b804e0c52044c13701120b141c48383028a1b442b5820305b60c4c18a8521004e00ac38f80d70652071c87f8b4309ba12541e5809b10f60b9421e409b858a287c04d83f910b5026e2ac809b0f910f2e39e87470ab21d420e3c313062a1c7c19480270056035c29086d109de107c236846b110e071c1b8c2c5143a254c37d89be838f0c5401580270626148416286d10ad637d4173814310d207640e391150b110ca620a9136817319cc26e80b885cb214c3df809b0e8d02e605c8bbc850f364c30a8287113d080e0a28089026e0dc4199832909de13341c182c50da215ac1c4871f05ca136c26e84951d76381439783cb04060fd42d08a1f09020f3c2d4873c879f0b1416083ef10a6212c1e784b508a610da1fac2c507ea10f21f7c09b07dd12063a1884d01361eda1fac48107ea214a240c4810b5315643a3448181360fd43df443d9446186c51043f5858a2e442ac884d0b52168c4108d7f10a90f2e162885b0f921d4404d8a1e86e30c4c18a84ff20690ca687f8e2906260c5427f80070ee90b962478e2906262cc483c4225850e18520a2c2c115e904de21e838905ca0edc27384ed044a0dc416282c106523a5c09b8145136628443478a5a828b02241b8822505ca13b421e83890652139c74b8137076e139427782c10bce39a4886861114ba0b044da86d7025e05143cd83cb0f190ca611282c505820ca45b043cb879616a46878786865310f41c482e5076e139c27284ed044a0dc40448187026e179c36783f51a26184419482c10dae26d452e8145825e0b0c162877d0f361e443cc814509011b5e1608a1286530b041948a170dae25b2367c137058241841fe857b0d9e285c4b68a150daf45c44e946cf85820ca44dc868f14bd0ca61608b3705821f243be861b0651179e20e857707f911c620283ff0aee374a10ccd4304324572172c2e5087b089406343fb89923bca172c22506e2022416282c107120e1c87f82e516c10d563b787790ab61d5a172c3fb082a0d14846847107fe41841fe80df0af615dc30882e4865326ec0978a6085cb04dc16086230dae0b945b689bb0d9e2982172c2c1087a186c0808946844b0dc404483b30652089471483fb21fd08961b8832901120b942f783b306aa089427985e70d2314842bd91111f15179e27986911a423b8c00683ff08d6179a348c2bf15c908961aa837106520b942f783b507660afc1e8808909f2131c26083ff07fa037c2bd857702a6188c3488429140a29442f28225168d1a46083843d02020afc49d443da2de1daa1aac32907660dc41e880890a5210f434884f906aa13041ff83fd001a141418c469186e20ca417283d101121a442f783b507661c3c386846b0bce14842bd8f8a8bcf17bc15f862304822bac30d85e710ce169c419470d89e614a42f783ff07fa003406f85050af615dc0a983190c46090480286110e1a294c2e885e68e1f13cc2f783b50766149401688af20320ffc1fe80df0af615dc0a986230c221c3430d8a530ba22202386c2bf16a22954112c14104491bee06191768daf21843bc46cf825e0f2a348c2bf076a281a21ec3b5057e281c21e81e51c1e10f40f2808906520dc417285ef076a0ecc1e88ebd0f3a073c0e98d2911561a4427c84c107fe0ff406f85770bde45b40f38ada8d23009c279833b07320c6400a85050f7a012a21ec08906520dc417283b507661b3c013852907a23afc34884f3067604ec1cc83190482005428283fd08d611b421e804b1a52082a348c3d109f2130434846cf86e20ca404482e5076a0ecc6db889d06761a461ff83fd01be15ec2bb85ef0c46054c15f916d16990ca61d982c5057e02241948db71c522cf2194c3b3058a0afc19490ff16790ca68c083b507660b141e88089071238a41798ebf0652035c0018df30b061a4450f82c512aa030c4e046918e8e1ce4295874a8b070b145c34329861e2cc423686b31a561c12179cccd20be001c88542e5876a0ecc1b883d101120ca41c48e2921fe36dc1fd858305ca0bcc18780030e1e1a0e0038ccc80070e6c00182c505ce28744df8ad112a62a6c0f380c303361a0a187c02700323142173c2c501ae070c4aa8a1f15a62704061819f0e590b96044837106520ecc71490ff07f60b145c982c506520f441d990ff08d6417c2c182e718a20c3c20f82e501120dc471483fb1b6e3eac12088871722179c8758b088bcf220443285a91055162644088010ab621ca2c1c08906e20ca41d98e2921fe0fec1c3800d166243bc18c841f0a0a1144689862b0a7b0abc14e885888a30b145c943fb882a2cc41ff4329857e) (ReplayFast.packedGroup 6 0x254c0ce8918838f071c0a9419382a602240198212808b054c04481430066093c02282150d9e35e40df414382a6022408580270326050c83880d6832702bc1ba414382a6042c02387cd0d8a009c1a880470ffe0af40a986330ff20afc16083050fe21154193410b82a616d40a980e9112e318c6378dfa81d30eb466d40e78a42054c01687a50b6a08dc09b808906ea0ddc6258e0f20e2419c1d98c1b1daa405c0c18ee7112e13e43a486971d9217b42c1810b02860c0407381930f9e1f54074877e81cf217c0738772832714b43df886301e61dba0a2c08906ea051404481370326001c18282ef2301064e1d681450b5e04dc044815318761b3c66685b5000636dc197917a82a704dc8c0414581121cdc2d782c5057e04dc1ba83771d920e6c1d683b31df63524235846d1b6e05140a98d21203215ac27f85210326280c55c8a4f17ee2d020c9cdb7026e02243678fef042602bc0a1837082a716bc044837507660eb46a48db7028a0ddc77d846d0e6e04dc0038027015e4604625906300da0b9c1b841458b5e022439b83750766011c1bb8efb08da1d5c02387f902a603cc3d04137828a022407a8136830b0adc0fb40c78af642dc247840280db007440b404781120b040f280c7008e061410b8273032600741418a8f16d226d410f81cf1bf636ec09a822d0e661e14036880c8327011c0c282730e1a085c0c980c701120b046838a8f16d2087c11488190aba156c4078729103d0a0e1398185018e0224289841d0e4a0bb2116c283045a0ae40f14273808e0a8a10bc04705860b0410b8b5884b70ebc79f4217818e071e0448c4a830b011c6b340a19ef22f1a023c0c70326011c3a480890586096c10b82eb030a028417882ed21a20f2a050c0c7008e096c0c987491362085c050857d0af6022406381850326011c3a481e504b609cc19685d10bd631d41758107051221e431240a18112031c0c282170326011c3a481e504b609cc19685d10bd631d41758fa5058633e4171841909f2041c0e384050c22003406f82410512139427480bf1cce402c6f68ea70142286a144c19303ca0b0c1aa85890ab21e520e3c1850112031c10b82eb0326334c5a181c710b6156c42941858112031c023825b042e09cc17581930e9207947d285010076145c289810705120b9419682e121ea100468a84431dc240140c242e5808e07947d280c703261d2412d8089042e09cc28b82eb020e0a24289803b0a0213fc0a185e50bda110c43a82530b9a17f40e9428985862b2c549894b03360b92139c2eb003230fc4568333004e0134832850100760f5c24082ee84b7031c04480f5042d095e4f48907033e287210bc04703ca3e9404482c522f2117c50f81e715a5011e8a8804700560b0c12b82171599095e01980c70112084a07ac2eb01e9084e367821318960ddc83181c2808f022406380330d9e33340e18c4b018e022401986cf199a070c6bc832d0a2e011c10a88511d1e387a023c2bd0112031c01986cf0426004c0f280470b5a0b0c229821783ce27c2023c0c7011200cc3678ccd038635e4197832d1876145c0c981e505860b141818217159231d42f5841901be0fcc56780470c2211cc2ea828907ea0d5210bc1e7018e02246bc83030586085c2398a1a842f02240638c3b05860b1420c8b708427001c00f8ccd0385064e06380890326084c01985411af2085c36781c30a1e1b9c6664217818e022410985411af2064c0f282c30582085c56081e7141e095c1ea83e30176001c01182f10a1e070a12bc56f0425085e04480c7042615046bc821703260b14160856d06ea0ddc287869307aa1364176825b037e1fb4194825516c624fc546821f02021d6a109c193018e02241fb8007003a006400f8db304260f7c171825704e61a3c26686d70776315c2478cf6899b0b14160893f151a2b0c16082c513660794044819b06ee1f4c3968e6700da1c1c3bf43bb83260fdc00380c7003200746d9825704260f7c13980890dae13e41a18e1a84e7079416182c11582079c50780bb077602da12bc0c70e7a084e1fb8007018e0224273821306ea0f5412b83190ad6143c1768ffb06ed095e28e856a8427139c06383f7003200746d9801f000e064c0f280890586084c66c831701760c5427f8521085a0bb48bc856d083a118421f82b30572042c0ab825704e6208c2664213842633b2273c0c707ee006400e8db3000e064c0f282c3058215a456081e7141e02ec05b83d50777139c1dd45698ad233b43474569818e022439f850f05da0fdc00482b90ad2359c20e8419082a0ca427c8fff214e17a4448473f81121d3a1fbc0c701120fdc178850f0ada084e1098dc487ef031c1fb873d8662386a1fbc2a30112031c39e83df1ace0ca41bb419383ca02241fb873f0ea6001c0c9851f0e9d1d4e39f81e507ee031c04487530ec2064c28f8e1a8ec3031c044873f0ea61cf4170802921311d4e178850f0e9f3afc1ba473f83ca0fdc7d282a28e7b0bd42878e1a87ef031c04485411af2085c0f2856d0a1e06c4178801d07ed031e063808916f2117c0f28e0f057e2af40f38a068e73148414a4535807614d2397c4f122c9109627684ef08491c9604486d718ea315c1ba470f801200ec178470d81121d8a37dd09905e11b5e24190a906e51b3e61f84ff0f451a3e04483748c2314842bd910d0b86))))) (q (q (q (ReplayFast.packedGroup 6 0x154c09846ef8a0a2f44377473f89fa2e7c0ce8d568e7b0c8c785472b8aa61caa39dc37b063a1c3a399c1e718c91c66800871921f500fe1908f51007e1a8a398c5530dc91cbe3558fb28e5b0dfc02c863c8d1f1a3c7a8472b87421b4a394cf711c6a08fa392d13d0bed1c8e016845119c233641ea8ff08e3310b423a8bb68e2f359487c47158866363a386c71919311c1e0cc870687f31554638853907361b1c1fc8df48e0f15b42a082630cea366a375c4790f3d1b4e5d686d31c1906ce0d98d5e850715dc14146e7989e13f2372c68f1f651b8e1d08c708dbb0c746e34631888615ec318800d1ca51b3e7d085388b13087c2c446b58fda1652354c01900760b1c38b468f974e13f226dc57b09e613bc2548dea858b0b14221857b10ea100420a84db1af519e60f3810a89b7136c01844f589ea12a2333c1990c45196623c85550a721b1c39d463d8fd633ca31dcbb50a8101a60ce831f07421b3403491228c67110c2bd88751bb218cc200463586ce1a1a319c82d1af6009c397463188862efc43a462d89fa3a1c2a040038006456a313c0032105189600188a280ff000c03f462380063b32308c003197517f6001903e8aaf000c2ab45f78006432a2f5c003182917960018bcc8ba3000c83b45c380061d022cbc0030b2d16ee00190368133000c04c45af80063eba04fc003013d169e0018fac8347000c0d145a380063eea2cfc0030f81162e00187f48b13000c5d843c580060f122c1c003174515b600185f68ad7000c70b4569800618c22b1c0030c5915760018bba8ab7000c5f1455980061b922a7c00317851506001854e8a73000c7bd44fd80061b72274c003184901de001807680a7000c02944e79b3a3c92266c6eb09f912f611a83ca890306647f64473883a40bc62f82ed09ae404a22bc3310a1e402420e8b3319b240541764453833e0c12228c749186239142cf4445883a400487d84c321b10c5e00c80270f460ccc74a8316887b000c814441b80063b4a193c19b064d0b1616282e08807103c03343f9885a363a07dc19b01f50fde1cd910686cf000c31d435b86fe44046ad869880cf019c1ad8fb106ce38921f1c003085e0f8a1fac42f07e7154c00183e39ea61b721efc19d06090f2e0cd8304877700b400943b997361afa1b8c42f21290d567d486a886a3000c7d28d8d03ca08bc1e28fad0736379218cc0190a420ccc013831921aa1114663432f858e310a193c411043e369c12386b50cf2169c37143058006319a181c57b0a22310208bc003022e3d5a180c52320e90bbe2f38c5f18ea348c26d8c6085d715dc166872a82c72f1464e816285d3000c2c542e7859a14e2172c10121250b8e232889085c340242f38c75032a432418d42c5888610fc21c8513083a130c07284f88587000c7f442c1859a30a215fcd7d0e2a375a15ec3b906290a8e25e84a88513145474c42838a1a406a139ccd10742158a12bc0030cb108f62428200845b0d146b84217863a10b462f421386ee1ed45eb40fb98261a1c326866701f5075e23684690095071e2be8399072a107420a8ff71a25064e1e88cc483070c8c19289a682b3101c75b415389ae439a0a2ce470bea170a0a1c4d71f1d04de1d091068217000c31a40e98e4604aa073c4e50c45035e0018d9081ab101c72e408981be34b47928cfb09e613bc6c4846d1c163b94799406f800a2c2a023c0030c79011602f904e806b36f46c5403396ae041a018c5c31f361732001c41b026e0b041628b610112117c044815320e200d400180d701b608540a185b509fe426c2e9400381120dd401a808902a641c41628137076600c4003802d060a34242b58d7905de070c0018ec91e2a11ac1744031806600d4018808902a605141628137199a011c02285251aea2d946db8115065e071c0e4825d0b8e0fe406a404780623634022c1c702a600cc666803520e204dc2da8002806700d4018808902a641c41628137008e0af401986330602115c6c680030e92417c80b8d3f1bee1fcc398888f0fca01bc480403582a6022400c88ad004e1b3c832803302161a5a018c08902a600d40a281370062114201ac019187e009c2f84031808a054c0a28137006a00b429280e90b6a189c06b8031030616340c98d770e9205647e380e682b30b140ac87510c362e420c9c1830b1a14940168627058a36dc6fa8ce1065e388c6bf80e702b21d0c3a587470ea21cb429685a31715039e16280e712a61f8c43d852d1101056616281930186287421e815913c1064e16289c3137e262c30d815983421f8a018c153006a149401680e90b6a035c02281450c4e0b1409b80471ee200c440387311b6e33843fc843d01ce030c60389c30b46200201ac1530112312c0228035053e07dc15c823c806b054c09b8047058a00c401a84ff0a3a20fc83881c301ae1f3439882570426030c4c7819f137d00c60228153028a0b1409b8047057a00cc3198dfd03ae1f34403875701ce00c401b87311d4e1fc2073c61b12b101160a982bd0a42039c02281930d2e071c01a86330b76054c09b808906ea416c8388002806b01140c981c702a61a5c09b808902b2342401a829f06ea07dc838800303b602320acc153026e001c00e80e9199a000c18d4035808a011c39881930f9a071c0a98697058a04dc0448d09042600d401887f10eae0cbc0ac42139242) (q (ReplayFast.packedGroup 6 0x1c7c27784f709e6146c12a862b1cb5163e165858e827304e41ba871f092a39c209cc3b704b639c476741038102046203ec0bb00960b2c03e871b09363bdc3b1871f0f6a0dec34d864902063e0409c805b13e91a6e1cd857d00760bdc62d83c30d36137c6a8469b8d36322c4f6469b85b21dfc34d89fb174e21c238dcf9300fb02ec050804b059604343b889f300b615a43a5866316121d6c03e814118b6310c7b78427161a08a489388e08c933f147b689f48b1f03843ac40a1809602ec050858f021a0f940368ae68bab0c740ea8c951e49163e165800503261d6449740a181760f9402582f7014200741c48f5f0d89028602580a10b1e040c16589ed15d6162c62186c911ea2ba22c7c4310e9e27b2050c04b086214fc32880a113ea103c2ea40a1859602842c589fb1886163c4fc40a18d5a1a8479d839b06ea0dec64d406d803a0e243628c6b06ee01b405040db9bda192406d466b859619ac3ac45d580b61dfc6f48bac8b1f12dc7b689f6817702ec4cf433b89c2267205dc04b00ae02ec19d858f161502ee02580570b1e1d0405d8b0902722b9205dc04b0b1e02ec585458f8096175402b87411626015c27490dd0a1e0b2c2c746419266310c49845d580ae1d04589805709d243743a082cb15ce12dc79c858f98b62c7219dc77100762f9419d44e19346310c4d044679eda437219dc49b0afa1d8c123824285c73f7465e8d38848f0e0c260849b038d082e2708d1283270c846a3908a8273126c2be87630e3e0dec1cd8fb11aa62eb205dc49b0afa1dc43b185d520e901f658782351c6501466678b0e809704340c98af500963ed402886710e3601f45734051821a2bd40258fb51caa02ec09c80510416040a09cc4f709e600741c481391bd9082e05d804b15ea3ed43ad824700a301440c940bb80962bd47da8193004e1dac78985b501760014081c103140d046610581ce81770cec27b851d05c610a2025caf5032605ec02581190ce200ac22f83b50ce61dbc28e847508ce24542c783d907ba0c5405d81e5085a19022c7c76f22d20e6422f446795ea04643b7804b032600143c5411988ce2bd43c3917b21fe012c08c893b03361d44503446782322bd402584670b1e1e543a089f48b1f016c3a5875312b9119e0e08247848e27b20e0c4f709e6070482f424780b6147427b84f30ea61d440cc89250ece070652c82f28233012c0c9804d120a25a408c908a80a327dc026c05b1889012e57a8787021a009c025845f076a45a40268bed09f1013622f876f22d232da025caf50f0e064c025917b21fe163c028804d02071d2c5a240518b1e0b2c28e8ce5140e016c214842d0ab62f446738b4a8097064c57a817b0b1e009c27b833b1c060144025801909ee380c123804d92d61d5c502404b8096013408190c30381091e3a5875103321a5c572405186760b2c28e8ce5085242fc216846700a206643a8824714111d4602d87508b1f1e343c9917b06f61e44207858f05b2015c3508fc512e51e4e27b8e030f26103c2c7879580ae25a23c9c33b004e016c0f381fd0d0e05f40cc805108ce1d8418a4791881e1dfa3c6c6df073627dc3c2c1e700a501f61da845f005613bc0028e3700fa13523b7c673092a0ed422f802b1e5e38a418a40ab803a0e2484c8fee80db02ac036475b803a0e2436283770a1e20f2116cbaf045a1c3a39ac2070f09174e39a85d28e37007439a45d389fe174c00e83890e361b1239ac4ff0ba62f543628c3d1ec1064e3b781930eb61cd23c2c1f7055e461a3adc51d0eb61e123c5c02117791e1e1d988888f0b2c243ab899a8eb7147427f883f0f0a117c3ad478586f62c24571806f0ed624ac748869f1eed0b0e02d82c28e6b2d840c9c76f03261d8c282852106c2183424d871f0f6a0c2c1fe860f9d92071a306c49b1f6a396c1bb84ef0eed0d86282849b0c1a1c7c3da830b07660d82306c4391ef9064e24d81930c3a18341bb837b0716183c38f861d0a0a05ec2938deb1c26096c3c2460f8936064c30e860d06ee0e2c1bd87b50e3e141412a87871ce1095628284ff082e178c1fe859521d2315c30782230572095439a4787876e137c3c2c3fd080e2b7c509877f80b63ec230ed0bb0bcd18360c9849b02f61d8c3da85d50a4e14146f5839909da18341b085bd0bfd17563da85050a36084c1cc86050bfe13b46f04193893614140bd85d50c3a1dc472d83770012003438f8389224a139456f852703261dfa30ec49b0a0a1dc43b187b50c3a0e1c0e38b311fea0ff230ec771224a003400485d502f61874293477f8b7a0ff230ec49b0e3e1d8c282877d15be064c1fe85bd042617fa0c9c37b080e3b24613819308da18740cc819d0336013c4a0477d8882374c1fe45d58936141428d85d51cb60ddc38f84e50eef18ac157829d17f5175624d85050eee1dc400487630e3e1ed43b683870baa344a3bbc51b09361ddc1bb871f0f6a0edc3bc84f307311de60c9844d07dd1dde24d871f0f6a0f0c2778dd309be0fba183cdef060d1dce31a8c128edf1d24585476b804e379a312c62503363f623b2c67b0d0e3ab44aa47618736014a3adc9f303ce2c246d5868700b60d9a3abc0570e811d4e0cd87518c6a365a3a7c2350b451d2e02d87408e9336c43a3c03b0ee11d0e02c8e0c8e830d9c7bb46ef881e0dfc8364685846a333c37786848263) (ReplayFast.packedGroup 6 0x2d62948ddb03aa31e40f280b1009602d40a18ddb03aa31e40f28cfd1249050e67e892b080624a205ac0b50a52376c0ea809f04da02c40258b01028609cc57490fd0c8509ce13983a11b060c740de8403161a266c1bf8c22837b305c0de8f2484e7449c2078b0c8287012c29480b51602376c0ea8c7903ca02c42ba814315c6154c1d083e3080e10c4340827315d6186423b43e38742154c28683e315d6146c7d184cd043a19dc0b24143809614a458080b108062c2a05ac5291bb6075463c81e5013e09b42ea8601059200ac0098021010612640948123091a02d46908d1b066a050a300ccfd124d1756294809f04da31e457a86df222e02d430044998932052c09245898aa6441a07fccfb1e4a03fc0cc8768826f154c09b4529948e01cc16e44d3858e2eca1cec01d14dd051e2ea8bc8814b029456f40ef8a1a0d1c00c8802814b17bc164917f014a451c10f86bf0cb619d436a80ee814b017c39a8ae8813f0294523809f0a52027c0528a4704c2037c4f98261013e012c0528a47000a00ec008800d001227c44f68a6f18f227bc62d81e5086227ec5f88d3d046a1a040a38be90812102c323839d09a5027e04f80a5148e0984317804b014a291c130809f0de6017437b409f809602945238261013e037c01d8011148244f4343805198f2316c0f28050813f012c0528a4704c2001401d8011001a00242c4805d15c229bc62d8625013e2c122c4c0050da635a428e8edf1bb62ba40ea85888def0d9c34384e90d5a1d0463c81e5199e2c5c06a8af3048a3cea379cbef15fd1b4e1b3868709d21ab406f803b002231e462d81e50c4a1b4c37e8ff919411b4e6678af88c4b1894577462f81be2fbc5844601855a03a2130c0a5148e2fbc1308b128a532fbc4fa426185ba012c0528a4702f6098417b82450a5227dc23a805d205509860528a4702f609b463c8ddb04c214a410381e103ee0ac41538af5059214743ab917f204206fc30085010af23cf48628cc30a92405c189452984da31e476b8dda896b17f45e540b18162353a23bc51b08ed0b760258b00814f33f449440a5814a012c05389f505ba27c2053c0a7096904ee1d0902a81ab00ec7e540a7874a1e12052c073009604ec05280a7191627c2053c03b014e18bc50740a780b615745fa805b15de029c3bb40a58276012c06a8529014a3cb450f466587423722294c9f1014b14a401d80090cca446402d84e90d761ab405285530e25199657e805b09d200ec0088c5b0c4b001436486ad0076002457082e31609035609d80d500de27bc6b489ec8c3f154c83440d58276012c30f805f0ea604ec025861f00de017c27486c901aa35a44928ae3085210b437f40d5924e2b7c57880d519a9187e30f800d00122b845378aee814f1b7c0a081e7014d187e0028b70827701cc09d45c38aa60d6a2b0c19d03fb18d46ab413b8276012c50d413b8c4a07f409d874b125912d602d83670c3d07f609d805b03fa012c25a856100b61dda25ac13b03fa012c2e184b48c5f14747ba45c382761d4449744b580b615f4577851d0b8618bc0a0855b0cca12d42008405219a001c570850f19a61b422e1c57d0a3a016c31781410b16156c3508665096a1004202840708ea0b5c18e83130736170a25ac42d088612d407c462f80b615a45cf8d57033624a209dcc8b027515861d185530da504ee0fe85610de615f43a58027059a2f8402d8569173e04ec3178b168de715843a58af28277009c43a8443027641ac200456183fa2bd4214842d08861d3c58e44778bae348c63b85c488ab24943ab899486fb067433c40a5a2ae328422a85690caa1fac37986bb07462b8c0f385530c7a395c2b080a506fa11dc37b41fd83fa1d940258a1b00be154c31c476783b60aea3b2cc8b03f9187e7bb8afe88f7143c176436f88f60dba0fec61f13e6012c30f81fd15fa2d843ab913d0ec9187e4fb81fd0096187c02d804b0efe1d5e1648da28c3f016c3ab41fd9616012c30f860d03fa3b6c50d461f8c3e012c30684e90d761d9c3c5903303462dda3c5d0bf0eff13a435d90330eef1d4c4a64767809618343abc4e90d7640cc5ac475183ce154c3084735a172397437f8407085a1a0c813461f8c3e2b9a34dc2c922fd187e585804b0c3e1a6a38dc553118d1a6e30690488c571aec819461f8096183423d89990ac62ed4207907d05b1183602f805b12dd17ae1bf840f0bd5021e2be849b010d16fe26f830b0785091e28783431fdd00f601e856284371dc401d8db10afa086c1b0860c810f1c7c1bb8247070e2cc462b83fc809716fc02587371c12128430f826d18f2376c05a8087024d187e0bd8737071612841368c790e9a3c740fb46038e6e3a7c0438dda8b7f163c025c04b148d163e250826d18f2376c5c090a1054e180a29ec1c100d910ee3bb8d1284c3074c39a81d084ab37a4402406d8f0e01b210dc5211f5508660cf8e88827343e4065c6c70d5610bc75740bb8642351a050c51d0ce101f63f590dc8097012c53e406da1fe45ea025c17b021a012c17b80bb00fa04e427b806d093615f43b8876320ea002400680a10432149c21d8deb07fa396c235846d0c9216fc30f81c304c2395415d878f0196076c10d40a189361c7c2be84f709e60954315853d1cb501b605d807d0142012c086806d167a064c2c789548c9303240eb462b8936))) (q (q (ReplayFast.packedGroup 6 0x132480c828389f210e41ff408b85c20a0c045830d13fa27744f2838f8592110c4fd83138a4215ec1c78312888715442fe8528861b0c3453e43bb86260b14540430d85c20a0c045830d090a0b2416283bb088600ec06f84510e72292a228c5510b3d110e16281e70aa215742288a4b0a42110c2bd863110ea10040138483080e243434882bf223e35cc5228335226d15760f3805b0e96014c3a9839b06262c5c36f893287772bac2ae80df077515762ae8875093a28f22aec05b0ea624940138e6a890b0c34552848501be121e0df8a34890b15440df8a3508a31144735430d956a2bb40f381a3149a037c6dd837b093a39ac43a8b25199e1a1c34f82d9080e0ffc186871e8347079c02d80530ea6068c1cd89350dbe2c62228c49d1b760dec34c840707fe0c3439043138a42110c2bd88750f3a10042478375062635cc63042e785a2233c63d42e18506022c17089f705ce037c01685251c1e3aac3ce81e50736014c1e28a4a877706fc51e42e781be00ec2928aed149a162c35082e7193e36dc2bb831d1c762c8a1c8ce0f07361c5a170c02d1cd50a0e045873b05060b8406f8a4715522c1c4f88a770e960b1457f8b050a3a1142170c73b14ee0a0c045873b15522c1c4f8855103ce0b841628b0485c31cec5548631004e184449442c5846a1792141c73b01160eec06f8a47160e27c40dfc5510b161562045c08b037e126c141803b0e3e1f643b18db10b7e183c83042838ee206fe2be8283037e00ec64f428387761cec53b82611599022e10d808b037f1cec078ca7701830144554408b811600ec2928f748117086c39d83bb01e20304290844310ea234c23a8a470b5e165c02d814104c604b42ae8bf503a60e440f291490115030639d821b077603c405880c081e3279c13089de8183086c523873b07760b14120857d00b605042c582e10aba1a842168bf519ea100423a8485080e16bc2cb8263025a39540e98f1d0eae07940fb80a30562225406081bf0c2e022c20b828306f6041c07882d912290b861708aa887770b241dd432d8b46325c02942e180a21d3c54c421581b20ae410a8d410d650b1670c88e319e900c62bd8521059242f4018838f058900c6290844305c242f42bd80df10ea10042498415090e00c4196911f0c523e2c15885ec8e77155c4fb4453846a114a376c1771dfa05e2368cb131a1624ba31dc63b05ad14a611a85a707961bb42168905085227d2262cfcd0a71114685e857b08860034262831a85e7079c1e240e581ca114417985290da11cd62aa8b1e8e5f08d458e452987aa14a237cc4f309de10e469046339cce1be21c8c3cf07220f641e88312858b0b14319471b86fe44d238bc1e500a506562bd90a50a15034e0168525059206543d1831700320ccc21f803b1c3a322462383c101a6338a389c4e90ded1bf600d8c1e8def000c58f46f3803e29ba36bc2c917e51b5632785628da7105461a46c18a362efa072c3cd01c91afe02c88c088e7144c239422589fe0892179c4f705e5130e20e84c283ff08240ff46858a42323a340c03b2225114628e84508cff0e0c5e9465b8a3a34da143c4c7050d061e24e81868c9313bc4574647856e3a72320c4d70ef509266de82488c6315ec86745d3803a174a317c3870dad189602c89648c3f14843d246198aaa3d62005c00b1d3518067748dba8bd300ec82a45d58a221d12028c15d00a1039685e851d01ca114421f85d481cb143c28e900901c917562ea8007225633622eac3310a1e437c68445298a3a114482f8ced057217a20d9c51d036513163e5851d0c62224c3be83c08403037c100448789f2037c24383ff098a1b62100c487040103966668cd9083a10fc07283c089330d9c2fb43f787ee1b7a1d8c3b119b501ae006800900d512362ed859a8163037c0584039820200e223bc9950eb22492193c32713510f8e4cb8759124d0c9e3ac893885bb01644e54051809601443a08bef148e017c58040a7933a1d6449640a5885e1c5a028c051162501ae3248d2c80a30b74053803b0022029462d806b064e291c06f8051161e1cbc343432785ba017c0358367016b154c87c409f89d21ab435d80b480d7029416e80a70076004404f806b148e037c6ed805115e2075433f917f0cea190c586406b8076004462d800d021a017c193857d20362be411a85690ac62e7c3278b9d1aae07940cd81cf03a6249c0ea826b228201ac7c2432795e235a438d8ae2816b0e84227873b0d99029616e80a7007600440028c5b016a02942188f2d148e376c0ea8273064e335420383a11961029605a80a70076004462d800505ba02945238c7903ca09cc6b48af915ee1044340427387ca2ba48938aeb037b154c7cf40a5814a050e6b48af4814b001405240b5814e00ec0088c5b000a0b7404f85811dbe02d42188f2d148e09b463c8ddb03ca0754342814315d60d1c0de83a11346016482840b5814e00448bf8edf0076316c16e809f04e6291c57c826d016a31e2139c0050076003400483e3165a154c13943e39cba101c30f82f484e710cc37f87e10d820e6c3318b9f19bd02d621981e50d09029e294809f0162012c05a82c70a1e134c62d80a704e6134c6ed81d5064f154c20d85591e1a24c2139cafd12522c0c1938b04814f0b1c6ed81d518f207942c0917f15ea029c0a18cfd1255050e67e83f50c81) (ReplayFast.packedGroup 6 0x2c0204dc073148d00c6018802b0592026c2908194814308d42d3409b963a028404d803111e20b2401580e70de609840ff8aaf0062007c8a7802b0de6038c4cc8aff1252298c0cf805703f9038e11a8031003e453c01586f301f6038c02c83670d0e1b42071c99d12fa067c07140fb8aa6420447f40e7806202844788241013600ac0bf8aaf036603ec28e86f90a223dd408380e7041a24a45838235046108360d9803100561be408385110a3a3dd404d8235041a0e4c497821b06fe040445e421b84622692106c92516a6086a07dc0a1006223c4120817f155e06cc04d80fb046a0c2a07dc031014223c4120817f155e06cc07d8b13046a2f9c49740fb932a2494572823501f506ce04d8031002e453c1c98a47133e08d4097907d026a23420bfc2c9006200ac082c6f500763a62071c05f03f902860508b1c819f15645f582351aae120437340039f8a000a050c0a101c6033c580803100560ed422f8673091e1c845f68d4a819f2c04018826100560ed422f867322d2123c3908399019e135207dd03b1a15038e16a82e101c60b541198235085210b402885a7163d038e16a8a7d046a0144589817f0ded028616a803100560b6c16b80a101c616d458040a1806200ac28e80a114ee24a411a80fa81c70b6c16b82d502f600c40158241046a0c2c1da820d08be19cc8b4848f1d7a0a0c39081d11e2a0fec70881b3111a10e411482b5062a041460380f71142038c45f430b92522b845f38afe85af00c488b80df05ae2c0216dc2d505b60b54170ca7d046a0d5c0288ceb079624ba16dc3570062098488b80df148e0d9402f8d2d067a29f42b08b1285af0ed433542d5806209e455741ff8dfa006c37a81df007605d40ff8178813700c4015809a8587006c7b342bd8aa62b32146c1f10e5231f204dc671076a117c3399169091e13fc16884d51d32026c1ee839884e3311c00a80c901be09c40844283806200ac1da872108be3be426884d484f31494655427185623e12130c03109a600ec018802b0666134c66e8419082a0fc415e42339a4e29f2118c61b0437040446140a1814200c2073cfd501ce0c6a04dc03100560ed4838809b0ce616d42478d4a83ff07fc699420d80620ed445c41b3806219c4018802b076a19cc8b4837506c2123c26a83dd226e10e420b8315032f11bc11240f5841a06ca078c23f029204aa069c02b076103160ef81190d9500c601889f6812b015c0234031806203140cb80f101ea0f340698601012a09c452540958062065c06283cd01ea0e240608601149900c60cb80c50062026c43481d5079a03d41c480d306f602542a8859f123a01dc4c64095832e031407883cd01ea0e2406080d3012903160cb823104c208cc525823104c2086c0628a4d04e30b1451a4261832e00c424e8dbb01be233c39087b51d320ecc38e86d8818b08c40cb823304360314535802d0a4a0c345344231832e08c4119c2c9062508c6119823100b636620c2c1cf03a20a640c2888c846308c410d8095964a025455a423384622bac04a8aa48437065c10d849b0ee21d8c38f87d9007636c41cc830b09824182118c1971c1e07943b08f8c83472d3c1e28b4c818b00b40cb80df0189065e39d8b0081cb015424c408b80aa011a03fc02d0a4a09e46fa4031811600c403f8601079a03d4078809b0712034c06080e5155e278c0cb823513f5065e4848ed1060901fe39d8a1b0063022c03f8031032e03c4540804b123608d425a419788a200c603f808b00a200c430080f101ca065c525874b162d065e3008196813703d41e69071004e0064199809b0a6a30241d98436832f0b14028809514d500c603f805101161cec01881971609028e0ce80a2832f01fc39d82c500a22c1a03fc07f0116065c1e680f501a629b20cbc07f08a103c61e680f5071203041c390710d221a1488f82db018d01fe045807f079a03d40698aae81cb115c07240d39b6e37d41d98e288183021c734407f80fe1cec55480b101be022c39d802d178e2c1c54e80d280ff1cec03f80c101e2291a060c03b0afa327c060407f948e01fc078c73b00b62c1c069c56b0bed01fe045873b01e215f439d84b901a610b403f892881f30eb419a8e1c812b08d4161408b8116001c00490d1012a277439d89f10ee227f44fd838f08862792051c1e70aa2042a04ac08b0012001c04a877101462a0c1dd8a6d018a025c51940a38116002404a877121a2028c07c81970aa20b145758dbb06f60b4424e8009000e3aac3da83b30db21a6426484070505065e3b88b1e81f303e4162855d149503e60d18a4c814700243b88007014612746dd837b018a2a9456e8699080e0ffc21c843f0f6a0a3427c40c585a20b82051c0090ee2434405184870a4a001c18680971495028e55a8a4d012f149400383911d55025604590d100121cec5828a77012a2aa413082c5160d0256045873b14ee43445828ae10146291c0588b0706a206642fb83670bee193454e8015125200e404b80950789028e29290d1160a0024003805b0282162c2b4856306ce1a8432a86630cea17dc583857d097210b42d1832d01f208bc119823107360eac1cf8d8d032e38740cc81e5063a010c311816101460b5416b892904e20314259845d0d290b8624e8dbb1f1a1ed41d982e088a31cec54a44438a4a0c367078eab03ca0e6c1e242e18db2)) (q (ReplayFast.packedGroup 6 0x2c1c23e8e3f01fa07d42918f8518fa0714020822f15de12d449440fd88fa3134131856d160903c60f880290e02074c5458e670a3e021613782b10566385414d8c7e80431c2c010808508f231341318edb0ada1aac6ef8af8810b00840988afa8043120401080850a4631f41178aef086241642ac8669027e03f2042c481004207c40788c4d1cce083c13482bb010a134c0d7822f097e2ce45bd86b116b5021657f85f70d562bbc25c8cb9125100860f8870103a60f24042870b1cce083c1348021057606bc117854f0a8212fc5e884c5976a3e2457544bf8866169a240c70b164a2c1c1e4848115d902160f881cf03a601ec0428e31023e0dda25cc4331609124e4528ae086cb10bc1b243f78192005402440f18a3e00a46058f710926397c7a683f701e112d62188bd88967015c7df44a7a29613f224cc9331ea22baa1a1c91f23090c4e287851f062613dc2ee83431121124e0148cad017d121e01480b721220374674900c890b08d46574481881e3e7a238c0251bcd117e1bd906c88bb16fc826906088af00642be841d1a0e2cc41a083451a060fbc22085bd061236842ff445183e2073c626826b005202c43b184d11f09110e3b88fe5010d039e29e80e6887f019c5394439881e1312212c0190acd0f36018818682270f3401d8bae80eb016c09780c30226392403a422d87121b141bb8c6b0916125c11683c2883f103c1d2805d0c7d105628987891db23f5c30a43fb8a4237047ca43f789b2128a1f8c1e5073609e21f6c01d1ec61b121e4ca8b0ba60f221eec4bf09450f361998cdd20e2370a1ddc57707750dae190837f00b20daa1e4c1f1041e18ca1e2c3210783351c2fb4385870a438a1ddc0c70775065e3b88ef7010d031e20e85130c3a31ec317867f018e065c2d042d58af6007406f86e9082a0b5488684930c120e3478d42d588820b5466442b980ba32846c08e0c841f313413481f1039e0ae410783c920190eee17b8513083a15dc30e83bb0c5e2cc433f9075032f123c0cb84f88777144c1dd418781be12743908dbb0f6a0f0c83d84df030e11c21ddc41d0aee43ec800862f18f6123c22683b188ca08921d5c029189a07c454581cf1cce0b4428f826f05620acc70a829b0392078c1cfc0c91c610e4e29c840d1cea3f3a1c8c42f11990e3e1bb871f0f6a3ae41e1437383b6073a1b3cfc30b890d96190840f196504fe1cd813f190901f602a807c86ab10d411a835510e1028621a80a086c3210c5444001874200021aec81b03c6074c159826e86a300340f88c4d1bf602dc2d6811b0536423a19fd0d31db5000623c800119961b8219ac2af056e07dc733427980aa09e2196c4d91e0e129a18dc5130ae6176435a43198c06163a18ac3af1c090c4e816851f04c215fa187c3750e3e125c87f430b874242aa171c31f05c50bf619082e389fa2e9c17e8d550c750b862a5837285b73ff420242d7880e11d48034239885e08e216ac33f07d90a0e02f809e84f3030c6e8856884e7107c21087ed04b62222130c51309ee0d0c2f1889084af037c24e90fa81df146c2878019068e1a4c077854b0bba361211cc3a903ce31a2118c3a90e65086e1d48d60841b1b2417141bd80ae156a0d9c51306e106b629c86c70862330482c417f8a721aac34f8708818f1074289867f018d041e1d482f2819f10cc06740e78a1e147416484fb069a1a6c3914083810613ac09140439602000e00180e70062010c00190bf02fe00ec18c81b306662cc4203870f06f6009c2a981bd020e39ec02c81ac837b0ccc598806b041906ce53c8b09161e154c39f41ad931201444d2417f861e000e00180ff806201bc57340038dae010c0bf8003000a29cc0288aed0aaa11e407f800508520cf436f842d0736232c3a1805d132a17044f640ff94e6014457685550c5a2b92001c17f00622b8c53c803100860144588855501c600ec01380031f0e1474214833d0dbe406c21684df019e2c3c1ae85b3161a3d3c32d821f0d7e0f0407f899a800700c40288003162105fe02181ad02fe17ac0d6805914e6014412b8aec835b05fc01382c9188e26544c480510cb226920bfc03115c600c453c80511622155401382c9188e266c0bf83f7161105fe0188a7900a22c442aa899b06fe0164608803114f206742908b0f1e2e2fac6ab404380860ccc018817f00762cc418c911b080e2acc0de8aaa82ff0c3c021c21b01c6291c0218005154a00140d6899500b20014292803b059205fc2a981b315d906b6002852500760b240bf8aed08f21e7c4f681ad03e231f413c8f0f047105fe1a68c1904e5010e01382c9188e086c0bf804300b223c44c640438592009c0098c4704c208c429082c91b0e07145ff80431b6e3874216839b0d862c7a130c0270592311c13c82308467017402c896882ff009c1648c47043608c42ab89ed02fe25a2118caa50aa61bbc4c6421b80622aac571803102fe266c01382c900de311a073c51701cd085681e8314841b05ec00c8333004e00c429c86c70d52302461f840707ce10b418a839709de1094644810303fd075e70181d71911041e083865683ff00641998027083e32241ee8214836711e46d641958f1e074a07ac42911be16e407a417f80b2154c38d41079a620d8a073cc3f1d3200641998c090982009c018839518d60f7418a86970e0a06dc62940e380e6) (ReplayFast.packedGroup 6 0xddc6dd83bd06520f5c40b407f87121b141bb84d907d901364fb804d03c600c403f872515f901fe026811503c601fc021808f059e00b401886eb081e02bc33080f51d16358c10e821f093e2c0a07ac551059e12e424940af8d921a8478c408f883e24a203fc1e3009a0454016807f073a023a03fc1e3009a045403f808f83422b8203fca9d005a0cc46708cd9085a137c1cb815908f5013608a81e3005a149401882c900fe03d4026892b023e2b8c1868b0f1d16310c1ac8b0d1e9e109c10f8eea809b04540f1813f01ea00b42da852500fe383c75581e5073602bc0d8805306b2023c186804c811f14940168eab0766383c0f481ef01f20b24745822b18863e9c73882bb0c26306c0f0808f051d01360268a4a80a7014c51e413f822a03d403f811f027e00b40a580052039052e292802d1d560e6c70781e504f2265209fc02d0062025c80e411f81f21494287833119c2076c3aa85b3112104560f1803100fe045408f855715f9047e03f81e3022a1bac580411580622c2c016811f0b6a045406a8470822b00b42928e0f1d560454497802d0b6a14945738551061a10e458b840f1fb613a4330805b1ac629140a58b14823f3fac09f8ae7005a149408f413f925e04fc4cf41e380fe2c7a0edc02d0a4a00c419883131925068602e83f8807b068401e40f5806203d469741b19c1e07a40f78525005a3aac7f98e8105760ce432481b1216100f602a803c82c300c45c9413f8a4a00b409f414b87f63a0209fce0f07e23aaa08fc0190be20c5a08dc27f194d03fe00e856681870dfc595403d818600f2073c4a10e6e3f04094407f80fe2bd2040c49b0ec61c7c3da837b08b901fe03f808101fd03560028ae6812f24ac0028924810327dc53e807f1ad2149401d801118320354018911b027e025c5238ddb03aa020433d913d15fa2bfc4948f5b1605025e02d855702c101d6643807480ff2bd407389f700fe020e0188b0a80ff01fc34d8097005a046c2bc822b0106291c63c8ddb04da07bc0f48d1d057617d47dc411b80fe1a6c04b80430236291c1368c79005a14940a58df50f961694758889310fd046e02d81db09d21aec81984b88107016c0ed84e9085a1a843158db716061b74570407f80622c2c04b8043005a0b2408d807f085a078c5238c791bb609b408f80830025078e02d84e90d921bfc580411b8592046c28c834c83b7016c27486c90dfe0f9c581840d15c1046e04b8043005a149408d8a4718f209b403f814b806213ac09586412022112427b88928237046c5398a7f14ee103421f411b80b6010c03f8161085a239204bc9f7005a39ac18c8097148d039e53e89f70062052c021811b15fa149461b8031161a039c0188b09125606848a6411b805a052c02180e70a4a30dc08d805b09d2300c580411b948e376c5e381d5153a046c040416195fe2c0c582856b0a66011a0a5c02d05920c642da8e6b18e614940168eab0736383c0f2809712fa09e448640ab807602aa09fc525007600248388f8d07661a046a48c5c823f376c63c869b11de01fc27582ac819b02c44e940898e160106000804114fa022406f8a4700be2ee2020c1610081026e74286cc80f72b9c17e892e8083022400085530a72010406f913f148d0106000803101362bec57c8a750112154c16680290c8a010403d802f09a60f8c1468adf0a0a0d6a020c1f1148e010423f87070389026e0448001019a037c04d40cd80020b340448553019a1d6429c86ab1f663efc02c89a2819b033403dc001059a19140f8802903b62a8c2828c4d039e047c718807b027d047e018814b023e3a3420241db8a3e32aa066c001059a19140208a8a811302245808581019902260448b7d019b000401881db0afa126c3b1871f0f6a0edc3bc84f308750226000803103c6022410780df14fa2bbc582843509f607c40e78e67189a2bfc0ea826b0e1a0334494420f82c2078a044c0010aee00c424d84430ee21d8c65a871f0f6a0edc3bc84f3082e0e6483088b5011211420f1c00103c632ac0ed8ceb0a3e00c427e8ba715de2c1487b8afe83c700040ed8cab0a3e2cd427f8577083a078c20083fd19f2037c25d84a909de09620f1c41d09fe130c1d8825883b70eac000c00103b607c463c80e0819b450406681e283eb154c5ac41ed8aa625320edc00102c307c471e81cf189a09ac63c8e67005219146368f84819b00a40f680cc824316c438184fc823715ac33d40fd886214e41b186ab024102060b084b102c900861908255203d0006478800100423f445788afd0e161b945874021804202041a8400191e2046c01080050002055456f40018236000457d8aef08f21c2c07e40018236008458f8001007600242a8870b06e22c12000c555007600240004121880e3f84598411b804200140fa820f15be15440d6408183e2399c0e781d30052076c040826f05623acc70a829b073e3032040c1f1039e074c08d81211c6202041bb420f83ea00840028b4e83eb00847f2835081db2b7c493899715e603b4577415595da2f74570413f83e2321471883d7090d03c612e8253201902160aa8c84804323c40108b0a808307c4014851f189a399c0424021804215442a9804101e22c1a020c0211516147c2a98551160e0f2457d8b191e562bb2010c021148e01cc02040fd989a098c2b68af8808303c452381f10052)))) (q (q (q (ReplayFast.packedGroup 6 0x2c4675801b00f70c5c0ef8ae7022e24bc35e807a862f140474c43138b520c0e0188303062626845818af70e5a2ba2189cb010606267c02c907d1bc62b9a181c11100620c0c00f851716020aae155899e861f23fc39e899c861b00c460482f518b20f643d683951e024182181caef060342044cb42fb933e0b9e2dd8a4685c3117c3b1409f8a2e027a0c3c0311b7e061a16dc44107f90b5627486a11a1a33c47a48b5e8423104c22f4209841207da06cc027002e145c8388333022633746c290e508da084406c42b988220ee447a42b385ea30241a290fe85570164155409f810e159c04f42ad851e0d4a04fc57d010e027c45342ab874218f41bd8838852315d420e85671a0e30240438c5907b21eb41ca8da10bce13cc2ca844d0bae0d4a147c4ef08c612a42f3428d803e159a13ac0090ee102b615b827d015909ae166830284c318343128a6283af0aac09581230c420f72046c78f03ae073a03dc1df03d209841bd808d00f603244fb4261859a0bf40f4817f125a30b44fa40a7814e27d210cc2191255096627484b716350956021892881cf09b4073419591ce0652116c9cf148a22c4486422b8c3634ea114c4ef076e0c3a10dc0570c71085e29b81ce8137015404d40d39e6e00ac290861f01a613e2102c4fd0a9e2f445d3827483c726dc03b894483af074c0ec8269057504560188114818f15ec06341c789de0c6a055cfe5015506fe01183f6836b00c40374167852200da0acc089006d0106020803680070d5c001415782ba00da000c001006d02e61db80b882a713040e341519b0a16cc341413f84ca390a07ac2cd0aee144c20e861d0a1619fc3179137044a11bc0a98c5e8103107420a407f8aaa07a2029c4f10731013626e8156806f29f44fb807f01ea013401b8053010204fa029c2f7030e014c52381bf163d020602d81511539014e01282f7093603e43b887630e3e1ed428f800907360f0c2778167191234a40e781e500a603e40408bdb1f91054645d8a4681eb2c2c03f803701ea054402e8b0082a300dc03f813f01eb03d402a8ae7000a11c44cf40f589d21b2435080c19f122b9a03fc07f13ed027e20c849b0182082c369409b89d206d203fc0f5006e013403f809f02220cfc0a8407f806e03d40128019009a436c73580b505ee1bec11683830b1e026c18e834500fe0c3c60284fc8137026c59840f581ea291c02d813f808e04462a98b0081eb00dc07a804d004a00640d88e6b032e436c77b86fb22760e0c58d899f1c06087c02a8667021103d6026833f006e013400c802516020b1c73590db015603d409f834d015604444cf8055007904fe29c80471b2a047a07ac1e3148d02d606f8e6a813f0b1c07a409b8032075a01bc03713ed00f62188f22806f155c01e804d006e027c04d813f0aee081417389288137027c01e804d04360ea4106892f05ee14e43558f5105fe026c05a8ae3085e147c0ac8aea840b0bdc106821707361c84102421785ee14e43558f51030e2b82106c551163d00f6026833f042e00dc01e8257160100f610b8037009a086c01e41b58d5a083201ed0670079054617b8afd040a416201ec03d045101fe088899f00aa2eaa01ec03d008e015403f8afd036a2c1203fc2f700fe266c09c89a2807b0bdc675811100fe267c02a803d02a22c4c1cd851f04c20c3a0a8cbad085e0542114c92b126a0e44499421b842e00dc026813f8aea04fc5804217813e0cfc026409f813e00dc1e68b00813f155c04f420f91b643fa04fcb0b009a027c58f84311199027e01b809f160107a61d182b882770fcc6c0813a83b7175c2bb85951fae2d720dac5390d56086a0d0c3670b9105662eb850d0ae60bfc366842d063a1b047c582e082a315445cc413f86320c0472741158a1e0b5204fc58f0e6e0e2c70484a11caa09b43a68617104d00de523803713ed01d604f8718806f013403a8037027e056402d8f6d0d7605441d1811503420bec0da8b110e6a0dba0dac575205a3cb458441a19e5a24aa0a8c2f7040a2bf47b686ad0a260b1c02d8d61160a0d340a89046806f01d40268037027f3db4356805b139602d6494813f15c100de05a804d036a01346ca867b00b60bdc1d48e4d077e0bec11481a113960c7457f851f043e369c0cc803719fe37dc45b41a19eda1aec02d8b03022a068459141b59eda1aec02d8929022a068449a40b5809a02d402d8f6d0d92076c0f48ae3036a2bf20f4cf6d0d5a04fc7968ae083b724a4498892b1b9a249205ac04d1b2a076c05a8afc83b701347b681db1eda1ab46ca82c700b60ea4796821b05f62c1457f850f0a720d3467541db8d7624a4332892a80eb013417b807503d2076c1758217009a083c49241db83d201340ed858105963db411588831e723e04573422b9eda1ab41d4813f0932119c57142179d0a39320edc2cb03b62494621820f9eda3e0449641e9809a06c483381e39616119c58e41db9266119c49541b1832e0eea03ac04d00b624bc03a802115cd01d649782f700fe016c6ca855b0ac619ec336864f1636267c03a8642807b0c8c01e40db81b6381c6f641a1813e1caa0acc05b1c9a085c818414b801a1dc209fc3a91ea1047e02a8984822b0e8c70040f98afa41d43b8404d94fa013457a40f581be31ca057c57705b6401a047c513083a2f5203fc01d07121b14055857100fe) (ReplayFast.packedGroup 6 0xe3c23a8b1d13ee320c585407d80ce01bc0a780fb011a09ac2ba82cb1886393c04d814d01f62b8c4ca8aeb147a437402b8c1c80df2bd407d82cb00ce0234621809b00de025405e81f501f62b8c575807d13d90256037809501662bec07289ee8167023403380fb00de0b0416882cb188602ca04ac06701f6083416082d100de25a42cf897c80df2bd407d82cb00ce02346218095024e05340378c2c829b2c744978365161502f60cf8994812b019c07d820d05820b4405e8997012a28fa05ec06701f6023404d80bd029a16ec1068538829b0b041688a46824f026c57340bd932a26941e0831d04222ff400b81bb004605ac793854c8137023407d8067003e312c43481b9070e07640ee82bb02a6026c24a874c8137019c07d886918961ff40ee81d9011a007c0dc82bb02a605340ea837b017a026c18189968137019c07d8195003e0b2c6218515024e02c45218a4b0136273a0a9c3830fda083a093c0fb0596019c2c084e112d2266c11c89a4817b21a40ee81d9003e06e415d8c4b070e0e0c3c7817103a6134414d80bd076e096c3f688da811b2bd407d80670a2a023409380a916262b9c07d831f1e862c2a0a7c51502a5049e57a808d1626083407d860b15cd02d61ba83770906096a046caf501f621a40ea8c4b06f6019c0ca801f02f602d42938c37041a0a1c4cf8b0b0162049c046811c824f06cc525408d90d207746258383045202343f690ff044237cc2cc40b581f621a40ea8c4b0ffa0e0c1bd8067029e036405a826d1c1212847f3812681b315cc6258383003e145413980d9044212320a7c0fb10d207740ec81d518961ff41c1837b00ce007c0bd8287038e43fc0db80ad0576053405ac0b5133d053624b814d04d2049a05fc02304b6053c3c780be836f312c1c18287038e21a40ee81d91c5e007c28a81b706a6088460490c70576164475985c683eb2c2c3288b1c833f266c32889a2832b007c04f80f481f72c0403385151d32065407d851d0592019c28a8c19033e1c4a07dc1f501f5067e02c899e81f706540218031055603ec0fe8111033e267458b80590909067e0cf82ad00b2114c4d142ad8e5e1dca0fecb09033e266c587805903f90aae1648c3900cd096614f8efe836f15cc28a8179036e1bb20b8c6bd037623dc66a83471a7e05c210bc5671a0e10742fc80df071a0ab46044195832a07d6144806682b727cc4fa815b120906560fa819516b107d60ca81f50601084e2a9863705ae41b20a9c01702a506560ca8b00836f176c6514195832a267c02c907d0c7906565808af5003e019c28a82aa82e316442a640d981b20764861817482a70e0405680d981b203e60ee819481b3085c0bc40ad836e30ba054c763093615f47ba87b5042618140a990610bfe16f44454083870610dc159406782f6019c041801b03be3a643af81cf09fe02a433881f71a9a191a054c06701063a6401d81df039e1d7c165817b01b203e404180671d32077c149851110d2006c0bd80ad015205c45b48b4b20fe39cc4b0417180ce020c0ef8e99052605ec00d8511015a02a407c81cf03ca21a417d40f98106019c74c803b03be073c28888690ebe0b2c0bd80d901f22bd418b8ae681f3019c04181df1d320a4c0bd801b0a220b2c3af81cf0076036405680a903ca21a483f8b3d170e0afc4aa40d98eb207dc6a68170815b0ad478280ac815300ec46787711119020e06c80830152267c03380f915ce27dc02a825881f3394457340d980ce02a428b801f189600c406c886909a202e41c38c8d03aa0dec4cf80b501f2083408ec08b13ed02e60188673076a1dbc5de80b9023a403a041c083015302a457a4303816228fa054cb1b133e0c0c03382cb01520c4c28883190636316c1908057228a09645754321947a1944525431b88222b9c1068fbc863307cc10681ac86270c4c58d431788223cc434e839b1e8e24b20f9c26d1c12128463c8213071e07cc41343138152019c1898af50d3a2c4a189caf515ce0c0e054899f00ce145c00f8c4b10d20e1c1bd81d5191a02c418180f9148d0c0e1068204815302a458d42fb96c62e2459f895701762aea108c997134a0f1447f40a981520844585806704d6104c106906d0a720dec6dd82fa842302a45858af500ce0844135c26b04ea15f424d809f0ec61ed410981530b0a4182108c06715ce09ac00f8e2f189618bc3b6838300f644dc38f825b016727dc58e8b1f05f61bc411840a996262c2c0548af50826019c18f8d8307361c841ba871f026a120c10840a995ea019c0bd80b304ea126c04f87630f6a054c05440b3933e02cc5738c4b10d20dec0ea80b58162291a059c20d0596037c1e6849d1b761c846168e97073602cc27e80b5174e007c84386cc85873b74521421188260b3c1cc88f307b223544cf812f148d03e625090b28163015c36a8078815315f424d80f920c2084c2ff85bd0a4d01ee06f849d216a0ffa033cb0100ce02a403d8211059e02c45c742118b522d2a033c07b0422104c0338b0a84232b9c2d480a8816341fc0338b4a81532c0416e899e80f72c040188af501620c0c0ef801b059a01ec72a8105039e3c7c0f280a904210a1602e8e82842327dc7c88a4680f72c6c181831319d6077c00d8ae700f600ec1618e8f044e0a14108809080f70c0c00d831319d601ea058c03115ea2c6c181831301be)) (q (ReplayFast.packedGroup 6 0x77c1498ca722863c7a010c1110096056403c87b508ea13dc10680a9025a00f41ba917b073600840a381e514ca435c5348bdf14b9008603c8111007a0dd41ea804b02b20f4c2ea820d09ee45ec07d80a9021e015c0108b2b188a2d8201ec06f005e0444025815900f203ec10680a90f6a0dec1e88ea507b20f6c2ea8077021e015c0108b2b1e620b52010c0570222012c0ac80fb0f6a11d4062820d015201bc010803d0ba2280a087c1110096056407d80c500de26d44e381831c9a25d203bc07900960f6c0ac83d90baa04443da8ea506f603ec10680a914ce299403b897f05f2260203bc06f022601dc02a81d509d2073c35081e51d22051c1d48b2a81f713dc27890ff189501e610681110096056409680c5034e02a403780791f1a0dd438f837b08ea12241cc801f10d2116465481d5043a03ec087807713a6275415c89da821f260c4c082b9130d03ee088804b041a0564096801f1952069c22c821d10d2075406280a900de03ec087805b0222012c0ac820d0152266c037855b17a200bc4658f9d0862078a087c96d12ee0ae44b840fb80960564058811080f303140258159041a044409681a7056a02a4037839b00f213fc28b85110a2a399407d81a51ee2043c09a842704a607940a3814b04f22894097907f11b2232429688d681f7012c0ac80790a2e03141068111005a043a03cc04b02b201e4003802d1d46012c0ac820d022204b465480c5056a02a4037802f01f60f0c0878387094a13bc2728ea11b0a3b041a940798222012c0ac820d015204b4165834d073603140d3806f00f2043c7078d8d03ca08bc0a3814b00ae09e450f8caf1459052e062897500961c5c707414780de044c13c8984822703144ec410f9eba0e3a062c04b02b20834088812d056201bc0178d8703e200a474c8c791fbe0c547c2404b841a0444093804b1472034c088804b021e031455e410f821e0834025811115a602a4089410f80de0b3c106804b022200bc002840f1fb6010453e908901ce264476e8a388097019c088804b041902260448443006d027e28f8748811309d484b809e802f06a46de8249002e05dc0b3824d03e24032037c551163e01bc0ac810f00de02240968e8f212e36f4844893a8283240c0588910821f01bc08780290281043e0378089025a069c158810f0282361c6e581f103e6063c1268fdf1f0a3a4c18a414180de054c497412d9bba055a087cddd10d201e44738eca80f30b2c00f80130a2e0d3405481a70316393c070406f811203e40a3892300de098c1368a3901522b4c03c80c5a12e02c44c840a98596052c08280a880f32af451c82cb000a40946168ac513ca10c4754814100b60544337810f132204b4062406f81f20a4c0548ad300de2af420780051e6240941cd8f35158901be07c829301522b4c4c881d103aa005c28b8c4b00de0dec23a849509420acc51c840700f2194c1f4415180ae0014812803d154d051e0a380888227044c53e40f980ce012a044c08901f205420abc1571d9503e604480f902a607b20abc26711b9054e6de82491d32059a07cc08902a637746c381f1189a073c07c81ed035e09dc74941538112054603382bc8113022c0a880890579054601b82bc8227014402040ff859a146c14a40eb9a520422046c0df01fd022e0288a7c80c70834046815100c601b40b0808b022603aa045c08b13920df44bc408b811628ba0a8c20d00da144c046807d083624d2046c06d041a018c0188f97003a38dc3b5808d02a219e45148a2314623d6c4854151833a066c4af40eb964624d47ad8b1880c742fc4b1820d00da12f4031832f1731018e03190bf12c5018e5cb806d0336018c0808f6a80c700c485f806d172a256c10f819b020210f46d386770cf6192c32f80391ac603ac2038063204e00744e2414d833a0532058c869189607541bd80b0829f019c5428051165d05360cd8940828f012c069c04114f901be0e982070e3e0e241c3874d06c2209c7588c8d170207dc069806e824f1cdc2508e0904da31e46ed90e1165102a63b88197007602a208ec49b0afa00c420288a708c21134276820a81f70ddc0fc837480830104557870b02ad039629080e520e200c4198905b0a1e417c0e0815081cb15cc82240db986e115c21240d98af635b2020c15d00822aba06bc6ab1a32400205fc0bf139a01544bd40bf80ae259a05ec01d01790236289808c817b0e2468440b98ab219f434c80d706f6051a059c27f1ed102b627e8305174e2e7c0cc8b9d1e4a079418e824a812b0144036ca7d00cf019c144806c811b0e245ea8fef1f2e41c421085cb0fda1e0406d406f90d207740ec8c4b070e0e0c2b98755003e03640db8287015a071c15d80bf21fd01b607d806700de00c4036808d012a02e4693869b041a02f407280b30a7103960188ae315d627b44928055090902f64ca8e27133502e607d806f00da023404a8031133e2b9c0da902501f6019c05986870a72083458985751c9e08b402b81bd1dba056c2b48bd10d42192c7c48218816703ec34f86c70132026e7c489f2812b00c41da8b0b1e622b9a046c0670a2a03ec2b98d6b00dd01b607d80670a2a007c838808d0f0e01b43f68774811b019c28a80fb00fa41c400f8c4b1c0a02e4106811d133d01f661f8cdd022607fa037c0fb0596019c0468c43013601bc1358af500fa) (ReplayFast.packedGroup 6 0x27472140758f06167434581031d321ee43d44073844a1512022c073008a0a340ac404580e601142bb841d201200c40048b311a0e01d40ac803587b2144c8828ca906a600d46d485231b2630ac2ca4075883a2cc406f8075008a13cc1474075808a03d2039c08b008a00c4563807303622b32039c08b008a00c45638577083a01cc004801d21f610044c98475085a01645db4073811601140188ac70ace037c51d805f00e9011604585132012021c0aa80191a0e01cc01b8045159900de01b8da9035232a40754045811605540398045006206045534073883a144c00c8c0906820d141f79009006201cc226808309c6137c5d04181883a144c0aa801918120c74683837b025105560c081550aae01120c0c155008a021c20e8d6f14c6023e02d8046810f1074453808f010d055680482c702aa04140694155883a35bc2bb8513201200c4148800921f6100411e849102aa315c89484d482ab144c01882910012110c20e82ed047a44b480490fb181e35bc24884d48117019c0458b1e81b7037c89985e88107109400c8513083a021c18640738032159c59883450a260d0403980da8047008c566820302aa291a011c57b0046006486d82f50106123c16d41558af6017c78184e9063a1aec5988d5906d902e60aa8ae280f701ec6dd4021804202e2067c021019d05fe010862c82ef00846ea417580420e4a056c021015905ce0108fbc82e300848394167804207a20b0c021094d0486010812081fb008407e40a5804202920afc0210bf5056e010817e82af008417e4153804218ea0a5c0210999052601082e8828f00841e541458042440209fc02120b104e60108d9e826b00842cf413380420d8a095c0210b0504a601086a4824b00842a7412380420da208bc50100fd042e01081ac8213008409c40f380421a3a068c019030d03260108204816f00842ac40b38042045a037c06f0eb1025604a88ed11d614ac4744095812a23f429788fa812b14c447c404d82520134091406f8a063a64037409187520e94560406f801e034a027c02106090126010810a801f00540378091016e025415885090a0e0684010801500de024405b80b314fa003c2848503045e0934128824f009e03cc024834908d2118c2cd80c907be2c52024c09100de005405b800f04a2093c027804901a20b1c16485030a0e0d2c730854681e7142428381448193204c3d380f30eb902de00782c70592097412f85e10bbe42ba059c2cd0a120b2428380b3029617241f084471f6e16aa059c25d04be06fa048c2cd026a0b24225824101222c72037c06f163a0b34037813504820b242258091859a0b2411a8825086a10cc578406f94fa02cc03782cd026a003c28482c90a0e014404880c9178202dc0a4823b1cc644c2048c06f02ae0144059806f059a14241648507002a3f4c084809106e60aea048c2cd0022142416585070266048c092827d012212ec2518e7909ae1732084c2cd0a120b242838fd300a202cc0378011059609a40eb40b380de042404a80b282130b3400785090592141c0649109016e051c1549130816701bc523802102be142428382c905960b34255815703a6399c137829d0b8a1734232844709be02cc31c868c81671fec437855f109d01be1668135001e0054059809502a604fc09581d1023201bc084412b859a004428482c90a0e081c0e582bb053e0a94153812a816700543c781e1016607420a9c2cb059a12ac2838a4703ca14241648a7d02be054c10381cb03c20aec14f82a7077e1734790861502b620d4436884f10de17cc5b54153948e057c0e8913904f6054a0afc2cb00b6017c4f841538c6a29f452382cb059a12ac0ad8d4502a5056e01082cd058e0b2c4638b3a825709642e6812b08ca20220abc1d31cce073c14b876682a720543eb815f0fcd054601081808297094412781be828f003c14f82a1016d04d628185071b160002097c0210d9d001e0ba8173000e1c9c113411d834e1c9c0b94113804213f205fc0bf008d044633a810f8042150207dc0210a7103de010841a819b008430540c58042086a04fc09f0012019c4f58ca90491027e03389eb05d600c44f7828d13da15dc05489f48113008432e40739a0e020c89b84410bcd011602280310112283c03980cc808b15f4022803b013e0fcc09d842d00be353c4ec409f808a03ec01b85110a2e00ec044857d140202a450c404581f60114166834c808b03ec01b8045013e022401083a1003e145c29c83f30d561ae421686cd1a9e0c74178837b089e3a64130404581f600dc022851f0a223dd2022c0210a721aac2ac809f07420fcc2168d4f018a189c02289d6818b3ecc505409f9436022624d87471b62022420390610f6a16fc38f4089804200c404f80fb01120b844ff409f81f6031401891030936022413a80370afa2fe404f8435021e36c43b187b50e3e0dec1cd83c30b7e139417f84ef07fa17fc30386a31dda132c5da8ca90b26350472588a113da20a407b410f8076145408e40c5811200dc2be8523058241d4062409f91720e6c01080fb0112282c04f8627144d03ee04a89ea818b15f4018849b114e39a485388f3060e10aa054c02105c5011e010804680f3065c07a407793de02644cb406f85320822025ce9902b10086088820d024e0084062804b02b2083409682b51bba01bc017803d8036))) (q (q (ReplayFast.packedGroup 6 0xb2c1a6804b002e37742828e4f011627dc02fc2b1005207c402f407d871e282c23a80a513fd01ae0148645154207c40b48e1500bf3f7c7c283af01b9015e00283e5000200b42928dcb1cd6007c02f810d0116015c503405f800a0f94000802d1cd6007c188805f00fa039c035807280fb00140168e6b003e372c04589d080e7001401683111c1e3e342928009056a047487081cb01d101ae002802d1cd6007c70781e51f1a0e6c03c816d0012363411b81a280bf00b42928057881e04ba027c1d9018d0116289807c80773b2c0ac400f80ce003a008c0051c6d00362b281608013427c1328eca800b0034008800500be013c56f851d07ca00245398057008a00ec80d80f7012e10a436f833d00860eb406788910b662baa02fc01101fa050c006c05f16250026008805700ce003402f8aad00120f940228a6f154e00ec064405780be004400283e500760034004800103122b9402b80c915e5017e02f8af5009f004407e804e80bf015c04e8aae80af013c00883e501ad013e06a8011961600ec00880ff1626027402b402183364212008c08700ae03e40338b0b01be00c4008800d14fa008451f8afb15f217dc1628235022603dc2dd89ef009e2e7c49389970332017c66740219616015c0338a7d0142021c06f803b0a7e02245258b17191627ec0c9893301f6043c0628d470cea268c18e8385015a00847928cfb09ce104c2b78da50a96226c01d8057010e03e4792806b1a5a14ec039408980ae08d421a80fb02a20484355855f10e1021e58580df01c6291a02fc1e504e1015e58580eb155e056404f8b0b00be015c0ac80df01c2021c4998a4b06460a0c58280ab016203d2043c15901be10d408983f3174e32e4043892880af003400481590312015c044405f8112003400481590312015c04f805e80af00ec7c380570096267202fcb0b0062421c066815901c2040c02f815f1609040e7c18b0a819b00c4843815901be00ec070804b01ea015c0668a3c81eb057c4d140e1801a002401d8ddd018e05e473b8ddd0a46408a06bc00101c216340d380d6818f148c06340a1961600c40ae803b01ea2b7c0ac8aa500a22bb40508aeb01fe05fc57240f581be05740758159155e291c02380c500be267c0558b0081d700c457a40dba072043a06ccb151b9e043a029c3b500a619ca04fc03b013e005a06bc86903ba427a063c1dd2045027e0d48db480e713cc039409d82fe01b2048c27b0501023e2078172811b377403c81ab02d637c428f81ab0a8e3b0473e8eca811701e474c804700b6047a043c0791d320502041c38f065a014e1ba900f0976014a03cc0791e9502061d4813880f301e46de8d870a2200ec2808081010e020c5128157011e243a043c079010200c46c38a5d011e284a040c0811e7202040ba8a9e8103145458d80791b7a145428b817512aa0c9483f815280f301e404080671589020604580870102019c28a831f01f62b54169408b810e0204033851515b214440ba8ad0810f019c2888ad700f202040338ac5010700ec280831f01f6056c3558db905a5020628b8067154901e60338517157a020401d902509fe19c484480788103019c27f8671017d01e60ef818480e32684581893106d62ba2001ca771226000c53a40458d5e2aaa020c4ed027900de2188132806b39f42a34023808a17bc2bb8513083a4024018808100f2008c62f90010bce33e416f80df097601041478a7d006a0a1c03891330b2a150c6da40238106020401180450bde15dc289841d006e021c27684f109ae40bc0208a7d050e0e542c38db4806f01142f78463006e11ca043c02300621132041c081083a30ec069408182f6008c20e803100e23354040841d02f601c466a803700ce29f401180450bde06c42398a47063a020c1858b0481071a2421a819b0e2224a2040c06714fa249c57c8075846a051a038c037004601142f785770a261074018852718f6111423980091a0e01c42f390031b2602740e84071808a17bc01185770a26107446284c3106d00de01185770a26107401880df0402095c2b390fb0802135c22684f708c636ba011c41d0a2601142f7802301be076c1468a7d0aee10042128201011a031c03887830b2a167411187b90b6e0d7c15782b704f6072402681cd038a079401b4071883a144c02285ef0046037c0ed828d14fa036404680c7194a2d7404e82af051601340e681e503e200de0208031084a0a3453e803700e236ac0be8a7b125901c6212868700e2035c49440718d0e0a3453e8577083a1004216851302c6035c5bb4037829a0122011c0450bde031c20e84db00460bbc76c84410102020a011c41d008a17bc06384db08e6144c2bb803100ea10b4220830901061e0c2ca859d0b6e16e4038837b1cb20f641a9803718fa008c53e8a4704461ee4020827b039a0794043818d00622bba043c0450aee144c20e82430d4e1ab435b8beb0c3236ac5bb4023883a00c40338023154d00de01880450bde031c23984db00ea110403883d906a60b7c1bd8577083a144c18480830b3a1e0c18e9009006e3c141118067159a027c0488129215628da038c0450bde144c20e803100e213d46404083808a17bc2398083054601c2041ce59098e43b203ac0450bde031c2398513083a15dc80480312002179c67c8009225e2ea406d83d9042e3d0401b80750c2a) (ReplayFast.packedGroup 6 0xd5457540258012010c00f800101ee24ba00fc06d000100565888b0f020e27ca004c009002a007c00080f913de2bec014802515e500a6000812517a2043c5da80fb13de01dc09a875b147e2b7c1e68f8915e100960008067014629f200fc015003e00040338a7d022603ec05b8b9f13ee00046cb8fc50042021c04c899c803f005400f800100ce29f4087867502262e7c756812517a22ed41658c4300620094014802b03ce026c4f6402b999e0002012c0f9017a01140318933058a241200fc00101f214740188015003e32fc072857e803f00040338a7d021e19d40898b9f1d5a04945e88bb501f600c45858f8913da02640444015801200040338a7d000203e457a8031076a00ac08781130cea2e7c756892f00e601ac0298343066e0852004c035005a007c000806714fa0bdc07c82cb02f6043c08980fb016e19d45d38b9f1f8a3ab40248335030a07541ae816500c2009410e80151886143400480290196013a00aca45026a029a004c0a1091e15dc00080f900ce0d740048ca3009639c42eb8817002a24b2027ca43026a27ca025c0a1091e39c41ba88170736005417f843512650126000806714fa043c33a8113173e3ab405b8fc5024a2f445da80fb006a00b400f804902ca087402785bb147a29147c482c30a1a012a027c0930596029c046850d1f12012c495804d80d6266a025c00101f215dc00480b506f63aec71c82d88093024c000806714fa043c33a8113173e3ab405b8fc5176a03ec01a802d003e03e416581d505ce073c0e89139014e02340f281eb0a1a351c024816b063a06642a685490bc6141404884071d92108c16c837b016900d6016800100ce29f4087811301f619d45cf8ead006a0b9c020c99f007b01ac497403b80d6268201ac00100ce29f407c817b030a075432189f71b2a2922016c01f0002019c53e82cb005a0f3446787211b761274168839b075e0dec050810f022602dc33a8bb5174e2e7c7e282ff0d9a3ab4216831d00ae02042038eed08d60e6416c889100c2023a016c01f021e04945da8bd101822c2a014cb0f024a2f44262810e804b00040bd81191a5207ec1ba401f803e00040338a7d004a000407b80c51616291c068892e804b00040338a7d0002267c0bf80f707122c4c349892e803f0f94000806714fa05fc08480f716262c74077892e80370e8408981e700fe02c4282814a802f0164055400b81ee0002002c09d0003011c0698aaf0002377400280170016361c6de801f007609840ef801b023644e2005c005155e000401281df003636d4005809f050a298c02d89f0804b2abc01280051bba00041308e3d00be027a012c017000a2abc00082b1056a3a3c1378c4d04c1005e0028aaf000204b415881a7003e36d400b826100522a840f88f850fee13c41eb8084803f2abc15a80051bba00046c38dbd007a0982002caaf003e09b46268293025a0ad41588c79015a00140208ee6803f2abc6ee801f0a3e06ac2888db5004a0774760802d057607bc0c882a1015900b628880351cfa35746fc4025955e007c0d58ddd1cfd007e5578001003e2a84025802d004a013402e89f6809b0914577892902722bfa025caaf003e2a84000804d09fe3a64025404d955e007c5508001009a047428181050095013655790ad003f2abc00081df002e01340148d8703e238f404f804f003e05bc0b48fa5038a403470a8505047e094c65180ed00e201bc02c830e80df24a40598ae0809b077c000804b953a08cc4f840078222190a000c0d3009a012c165806f079a0004003804d009601e474c82cb00de02fa026c04b009a034c74c8079919e01e2026c001000e012c02680fb0d5600c45628923147202ec3908abd0736347c03d404d81f6000400385bb13190016002804c8153001405440b1800a045a057c005042502b600280e880ff001403f40a7800a029a019c005006502ae002813a814b00140b340a1800a02ba04fc0050c89025e0028156812b00141f1408f800a0c9a046c00508ed022e00284d28113001422a4087800a1daa041c0050b85020600283ce80fb00148864073800a2eba037c005185901ae002806e80af00141ff4013800a004a025c001000e2b4a004c0050aee105c2cd84650801001e00381591bba05ac025808d006a0022025c057000e012c039807d01022a2c168806a81030f3450980fb13b212cc4ba407d82b2024c1e6808a80e72e1c0ac8ddd02d6015c003804b002e0b2c039800900fa287c4aa808116c101f60028159034e19145458aa103e203c400f850502de31e4651834f084e459c04a407382b2001c025808b143e01ae0028159002e3774165806a80af001c0ac80311b9601cc0458a1e800f056403c88cf161500061f28aaf0002023c7a5800500ae0f940008ddd0096021c04480070012020c71f805f80522a840b481dd1fc5001e04483e50002015c0478097000e3774025801700fa00a40f88c4d01f61aac5758adf00be0de41cd8870812f001c044808f0e16281a003c00501120f94000804b011e015c165809301160e3c004847509160ac415a81a7027a025c4418523000e435c0e5804c812f025c0234035834e147c01a409780aa269c64189ac8113012c044804700aa267a044c00507ca000400f870100ae0222043c3e50002015c0438a8b024e022c044c10b13dd021e1f28001025a)) (q (ReplayFast.packedGroup 5 0xbfc12282e50005005600f800f000203ec3638043002a1c5400d401580ea0002007c00b04a9000e0028003001224ac5788afd00d6022c4cd813715c5000e0338009002a005c0018021164e003c543402180ce022c49e8917001f03ec0bf800e800700541fa80028037019c48980511269000e00b8009002a000c00d89430116053c4d384790186051200dc06b1a4a252200bc009002a100c00b400380ce0144001401782ee2bba00ac009126601ac0458015002e2ce459689ad16aa0164371401788062c1200ac06700a22a02007c42f0d561b1c69c82ff1fba0fac22d83c7099e12bc195400581d6006c2bd801f001e029400280970106267c01e89f6800b003c00d857b014a007c166800513da02ac02c800b01190016007804700b2001407d86b9003615ec05282cd07420fcc216807d08ea048c1bd8015005e1a4c05340158002001400780b71d8a291c00a801b003e005c01080d8802f04544cf4015801e005416e8023003615ec000801f22aa00940ce80a9002e27b2012c01f059a002c053401b801e011c02c805d003600943988aeb134627ec1d0806b01e624ca012c00f008e016402e801f000200c41668af913de08d40a3809480370004033800f008e016402e801f00620b34011801b046a009489289ef1eca0252012c73100372c844d189fb01b601ac0cd8932802f019c0bd8031059a2654046806b02023a141a781c3006622a200ac33f001f0024580400d801624a2003c025003e0024003800d15be007c0038009004a0034000805107ca002405c400d80020144207803715f619645774007804a007c0048029000e2bbc578800f00560b340008113016e00345cf867d1d5a0252007c2cd00122bbc000805115f62be408980b7173e19f4756800d012a091417989ee801b0dfc02c8171015e2bda003c0091602007c014800100a20e84034803f025616245d28007059a003c00d800d014e2c641188b16801f007c01483a1000201a42c48017000f000401f8051161224ac4cd8007001e01ac5868c430029006e1d0800100a2162400d892b009a005200dc001024a1b6c2c082cd0aee02944fb803d134a08ac19d400d80020e8401f80510b12001c591802d003628aa003c0fb0d561b3418e80b70cfa087c20980070292369c0ea85cf0332073c2a681e50019005e00083a10052007c01f80250af600ac00b8040805b00ec498402b801227dc5808af500ba15ec0554029804a007c0048adf15c62b84014857b005602944f6402b8af62b8456f802b002e2652015c2cd00020184046819b2116036c3268e6d15d2310c742402980122b840128adf0742000400f805115da) (ReplayFast.packedGroup 3 0x38005001a2bd405b801f00020024163800300163f144958b090032022c2878c43068e011c4f9833f1b0a015457e824713350026000801f001e00240458093001a2bd408980b7008e2e9c325867d002224a40cd8cd7027e00dc7948039078e0e9c205840900c90046006813115e9003e0068af50012091409f400d801a1cec004800f003d00360048043003e003416e8011003a267a001cb1d000a001c16380010006005c4f980150032004c01384ad15e90056002800100ce005453c4017800a00040338a7901160056005892a8007002400a8af5085e00040898ba70cc6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27613 : (runProg 6 (evenMask 217) (s27613,get4 s27613 0) p27613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z6513 := (m.poolC false [24, 53] [15] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6515 := (m.poolC false [24, 53] [63] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h25 h50 h51 h54 h55 h57 h69 h74 h75 h85 h89 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u25 := negOk (f:=f) (i:=25) (fun eq => h25 ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u16 := (R (R (R (R Z6513 u25 25) u54 54) u89 89) u118 118)
  have u80 := (R (R (R (R Z6514 u25 25) u54 54) u89 89) u118 118)
  have u64 := (R (R (R (R Z6515 u25 25) u54 54) u89 89) u118 118)
  have u128 := (R (R (R (R Z6516 u25 25) u54 54) u89 89) u118 118)
  have u11 := (R (R (R (R (R Z7348 u25 25) u54 54) u75 75) u89 89) u118 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s27613 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4411,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z1216 32),Z7129,(R u32 Z1216 32),(R u32 Z1216 32)⟩,Z2133,(R Z3153 u117 117)⟩,⟨⟨Z289,Z4727,Z289,Z289⟩,⟨(R u96 Z1549 96),(R (R Z7520 u25 25) u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2316,Z3500⟩,⟨⟨(R u11 (R u10 Z567 10) 11),Z6724,(R u11 (R u10 Z567 10) 11),(R u11 (R u10 Z567 10) 11)⟩,⟨Z1796,(R (R (R (R Z7707 u25 25) u54 54) u89 89) u118 118),Z1796,Z1796⟩,(R u113 Z2508 113),Z3848⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z6937,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1948 u54 54),(R (R Z7811 u54 54) u118 118),(R Z1948 u54 54),(R Z1948 u54 54)⟩,Z2946,Z4133⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4483,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1348,Z7156,Z1348,Z1348⟩,Z2179,Z3256⟩,⟨⟨Z320,Z4924,Z320,Z320⟩,⟨(R u96 Z1604 96),(R (R Z7558 u54 54) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2341,Z3641⟩,⟨⟨Z663,Z6811,Z663,Z663⟩,⟨Z1822,(R (R Z7730 u25 25) u89 89),Z1822,Z1822⟩,(R u113 Z2615 113),Z3885⟩,⟨⟨Z1005,(R (R Z6989 u25 25) u89 89),Z1005,Z1005⟩,(R u55 Z1989 55),Z2999,Z4199⟩⟩,⟨⟨⟨Z179,Z4575,Z179,Z179⟩,⟨(R (R Z1410 u75 75) u89 89),(R (R Z7436 u25 25) u89 89),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,Z2227,Z3328⟩,⟨⟨Z353,Z4999,Z353,Z353⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7597,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u112 Z2385 112),Z3699⟩,⟨⟨(R u11 Z735 11),Z6850,(R u11 Z735 11),(R u11 Z735 11)⟩,⟨Z1857,Z7752,Z1857,Z1857⟩,Z2673,Z4025⟩,⟨⟨Z1037,(R (R Z7017 u54 54) u118 118),Z1037,Z1037⟩,(R Z2027 u119 119),Z3044,Z4241⟩⟩,⟨⟨⟨Z247,Z4671,Z247,Z247⟩,⟨Z1463,Z7460,Z1463,Z1463⟩,(R u112 Z2269 112),Z3420⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u89 89),Z5240,(R (R (R Z455 u74 74) u75 75) u89 89),(R (R (R Z455 u74 74) u75 75) u89 89)⟩,⟨Z1752,(R (R Z7689 u25 25) u89 89),Z1752,Z1752⟩,(R u112 Z2433 112),Z3771⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R (R Z6875 u54 54) u118 118),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1885,(R (R Z7777 u54 54) u118 118),Z1885,Z1885⟩,(R u55 (R Z2810 u51 51) 55),Z4083⟩,⟨⟨(R u85 Z1129 85),Z7088,(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u112 Z2074 112),Z3088,Z4309⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4421,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1232 96),Z7134,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u10 Z2140 10),(R Z3181 u64 64)⟩,⟨⟨(R Z294 u69 69),Z4737,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1559 96),Z7525,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2329,Z3506⟩,⟨⟨(R (R (R Z614 u74 74) u75 75) u80 80),Z6742,(R (R (R Z614 u74 74) u75 75) u80 80),(R (R (R Z614 u74 74) u75 75) u80 80)⟩,⟨Z1800,(R (R Z7712 u25 25) u89 89),Z1800,Z1800⟩,(R u113 Z2518 113),Z3856⟩,⟨⟨Z972,(R (R Z6948 u25 25) u89 89),Z972,Z972⟩,⟨Z1957,Z7820,Z1957,Z1957⟩,Z2965,Z4149⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4501,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1357 u74 74) u89 89),Z7162,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,(R Z2187 u74 74),(R (R Z3261 u119 119) u128 128)⟩,⟨⟨Z332,Z4942,Z332,Z332⟩,⟨(R u96 Z1608 96),(R (R Z7580 u25 25) u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2345,Z3647⟩,⟨⟨(R Z669 u69 69),(R (R Z6831 u25 25) u89 89),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1841,Z7734,Z1841,Z1841⟩,Z2628,Z3981⟩,⟨⟨Z1018,Z6995,Z1018,Z1018⟩,(R u55 Z1996 55),Z3018,Z4205⟩⟩,⟨⟨⟨Z188,Z4587,Z188,Z188⟩,⟨(R u32 Z1425 32),(R (R Z7441 u25 25) u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R Z2238 u75 75),Z3351⟩,⟨⟨Z380,Z5081,Z380,Z380⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7605,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u112 Z2389 112),Z3706⟩,⟨⟨Z764,Z6855,Z764,Z764⟩,⟨Z1864,Z7757,Z1864,Z1864⟩,Z2677,Z4037⟩,⟨⟨Z1041,Z7026,Z1041,Z1041⟩,(R u48 Z2044 48),Z3049,Z4251⟩⟩,⟨⟨⟨Z257,Z4693,Z257,Z257⟩,⟨(R u85 Z1506 85),(R (R Z7481 u54 54) u118 118),(R u85 Z1506 85),(R u85 Z1506 85)⟩,(R u112 Z2279 112),Z3430⟩,⟨⟨(R u10 Z478 10),Z5375,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1757,(R (R Z7694 u25 25) u89 89),Z1757,Z1757⟩,(R u112 Z2437 112),Z3799⟩,⟨⟨Z921,(R (R Z6890 u25 25) u89 89),Z921,Z921⟩,⟨Z1892,(R (R Z7788 u54 54) u118 118),Z1892,Z1892⟩,Z2885,Z4097⟩,⟨⟨(R u85 Z1175 85),Z7100,(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R (R Z2108 u9 9) u57 57),(R Z3101 u128 128),Z4367⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4443,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1241 96),Z7138,(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u10 Z2146 10),(R (R Z3205 u118 118) u128 128)⟩,⟨⟨(R Z298 u69 69),Z4816,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1572,Z7539,Z1572,Z1572⟩,Z2333,Z3613⟩,⟨⟨(R Z640 u9 9),(R (R Z6788 u54 54) u118 118),(R Z640 u9 9),(R Z640 u9 9)⟩,⟨Z1811,(R (R Z7717 u25 25) u89 89),Z1811,Z1811⟩,(R u113 Z2552 113),Z3866⟩,⟨⟨(R Z984 u81 81),(R (R Z6966 u54 54) u118 118),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1971 u118 118),(R (R Z7825 u54 54) u118 118),(R Z1971 u118 118),(R Z1971 u118 118)⟩,Z2988,Z4171⟩⟩,⟨⟨⟨Z158,Z4509,Z158,Z158⟩,⟨(R u11 Z1370 11),Z7171,(R u11 Z1370 11),(R u11 Z1370 11)⟩,(R u11 Z2204 11),Z3319⟩,⟨⟨Z343,Z4969,Z343,Z343⟩,⟨(R u96 Z1644 96),(R (R Z7585 u25 25) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u48 Z2351 48),Z3656⟩,⟨⟨(R Z695 u16 16),(R (R Z6836 u25 25) u89 89),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1847,Z7741,Z1847,Z1847⟩,Z2648,Z3995⟩,⟨⟨Z1024,Z7001,Z1024,Z1024⟩,Z2010,(R (R Z3025 u51 51) u57 57),Z4223⟩⟩,⟨⟨⟨Z192,Z4633,Z192,Z192⟩,⟨(R u96 Z1445 96),Z7447,(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2242,Z3375⟩,⟨⟨Z392,Z5129,Z392,Z392⟩,⟨Z1723,Z7612,Z1723,Z1723⟩,(R u48 Z2404 48),Z3758⟩,⟨⟨(R (R Z771 u75 75) u80 80),Z6861,(R (R Z771 u75 75) u80 80),(R (R Z771 u75 75) u80 80)⟩,⟨Z1868,Z7766,Z1868,Z1868⟩,(R u55 (R u49 Z2692 49) 55),Z4047⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z7072,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,(R u112 Z2058 112),Z3054,Z4275⟩⟩,⟨⟨⟨Z267,Z4709,Z267,Z267⟩,⟨(R u32 Z1530 32),Z7493,(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2286 112),Z3456⟩,⟨⟨(R u11 Z518 11),Z5591,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨Z1761,(R (R Z7698 u25 25) u89 89),Z1761,Z1761⟩,(R u112 Z2474 112),Z3824⟩,⟨⟨(R Z930 u81 81),Z6894,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1899,(R (R Z7798 u54 54) u118 118),Z1899,Z1899⟩,(R (R Z2892 u118 118) u128 128),Z4109⟩,⟨⟨(R u85 Z1186 85),(R (R Z7120 u25 25) u89 89),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2113,Z3108,Z4383⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4455,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1247 96),Z7146,(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2167,Z3211⟩,⟨⟨Z308,Z4909,Z308,Z308⟩,⟨(R u96 Z1600 96),Z7544,(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2337,Z3632⟩,⟨⟨Z651,Z6799,Z651,Z651⟩,⟨Z1815,(R (R Z7722 u25 25) u89 89),Z1815,Z1815⟩,(R Z2574 u118 118),Z3875⟩,⟨⟨Z989,(R (R Z6984 u25 25) u89 89),Z989,Z989⟩,⟨(R Z1976 u118 118),(R (R Z7848 u54 54) u118 118),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z2995,Z4183⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4557,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1404,(R (R Z7418 u54 54) u118 118),Z1404,Z1404⟩,Z2217,Z3323⟩,⟨⟨(R Z348 u69 69),Z4984,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u96 Z1652 96),Z7590,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2375 112),Z3668⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z6842,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨Z1852,Z7746,Z1852,Z1852⟩,(R (R Z2652 u50 50) u51 51),Z4011⟩,⟨⟨Z1030,Z7007,Z1030,Z1030⟩,Z2021,Z3035,Z4233⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4645,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1452 96),Z7453,(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2249 48),Z3395⟩,⟨⟨(R Z403 u80 80),Z5175,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R (R Z1737 u2 2) u50 50),(R (R Z7624 u54 54) u118 118),(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,(R u112 Z2429 112),Z3764⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6867,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1873,(R (R Z7771 u54 54) u118 118),Z1873,Z1873⟩,(R u55 Z2795 55),Z4069⟩,⟨⟨(R u85 Z1122 85),(R (R Z7077 u54 54) u118 118),(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u112 Z2067 112),Z3081,Z4297⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4717,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1535 32),(R (R Z7515 u25 25) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2312,Z3493⟩,⟨⟨(R u11 (R (R Z534 u3 3) u9 9) 11),Z5770,(R u11 (R (R Z534 u3 3) u9 9) 11),(R u11 (R (R Z534 u3 3) u9 9) 11)⟩,⟨(R Z1787 u3 3),(R (R Z7703 u25 25) u89 89),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3830⟩,⟨⟨(R Z934 u81 81),Z6900,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1923 u69 69) u117 117),Z7805,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u113 Z2930 113),Z4119⟩,⟨⟨(R u32 Z1209 32),(R (R Z7125 u25 25) u89 89),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2122,Z3134,Z4399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4413,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1219 32),Z7130,(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2134,(R Z3155 u117 117)⟩,⟨⟨Z290,Z4729,Z290,Z290⟩,⟨(R u96 Z1556 96),(R (R Z7521 u25 25) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,Z2326,Z3501⟩,⟨⟨Z611,(R (R Z6726 u54 54) u118 118),Z611,Z611⟩,⟨Z1797,(R (R Z7709 u25 25) u89 89),Z1797,Z1797⟩,(R u113 Z2509 113),Z3852⟩,⟨⟨Z967,Z6939,Z967,Z967⟩,⟨Z1951,Z7815,Z1951,Z1951⟩,Z2958,Z4137⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4487,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1354 u74 74) u89 89),Z7157,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,(R Z2184 u74 74),(R (R Z3258 u119 119) u128 128)⟩,⟨⟨(R Z321 u3 3),Z4929,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1605 96),(R (R Z7560 u54 54) u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2342,Z3642⟩,⟨⟨(R Z665 u69 69),(R (R Z6813 u54 54) u118 118),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1828,(R (R Z7731 u25 25) u89 89),Z1828,Z1828⟩,(R u113 Z2616 113),Z3973⟩,⟨⟨Z1010,(R (R Z6990 u25 25) u89 89),Z1010,Z1010⟩,Z1990,Z3005,Z4201⟩⟩,⟨⟨⟨Z183,Z4577,Z183,Z183⟩,⟨(R (R Z1412 u75 75) u89 89),(R (R Z7437 u25 25) u89 89),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,Z2229,Z3333⟩,⟨⟨Z354,Z5001,Z354,Z354⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7598,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u112 Z2386 112),Z3701⟩,⟨⟨(R u11 Z736 11),(R (R Z6851 u54 54) u118 118),(R u11 Z736 11),(R u11 Z736 11)⟩,⟨Z1858,Z7753,Z1858,Z1858⟩,Z2674,Z4027⟩,⟨⟨Z1038,Z7020,Z1038,Z1038⟩,(R Z2028 u119 119),Z3046,Z4243⟩⟩,⟨⟨⟨Z249,Z4679,Z249,Z249⟩,⟨Z1466,(R (R Z7463 u54 54) u118 118),Z1466,Z1466⟩,(R u112 Z2273 112),Z3424⟩,⟨⟨(R u10 Z471 10),Z5241,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1753,(R (R Z7690 u25 25) u89 89),Z1753,Z1753⟩,(R u112 Z2434 112),Z3773⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R (R Z6877 u54 54) u118 118),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1886,Z7779,Z1886,Z1886⟩,(R u55 (R Z2813 u51 51) 55),Z4085⟩,⟨⟨(R Z1147 u118 118),(R (R Z7090 u54 54) u118 118),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u112 Z2076 112),Z3092,Z4311⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4423,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1235 96),Z7135,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u10 Z2143 10),(R (R Z3182 u54 54) u64 64)⟩,⟨⟨(R Z295 u69 69),Z4743,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1560 96),(R (R Z7526 u54 54) u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2330,Z3510⟩,⟨⟨(R (R Z616 u75 75) u80 80),Z6747,(R (R Z616 u75 75) u80 80),(R (R Z616 u75 75) u80 80)⟩,⟨Z1808,(R (R (R (R Z7713 u25 25) u54 54) u89 89) u118 118),Z1808,Z1808⟩,(R (R u113 (R Z2521 u81 81) 113) u117 117),Z3859⟩,⟨⟨Z979,Z6952,Z979,Z979⟩,⟨Z1959,Z7821,Z1959,Z1959⟩,(R (R Z2970 u50 50) u57 57),Z4151⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4503,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z7164 u54 54) u118 118),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,(R Z2188 u74 74),(R (R Z3262 u119 119) u128 128)⟩,⟨⟨Z333,Z4946,Z333,Z333⟩,⟨Z1624,(R (R Z7581 u25 25) u89 89),Z1624,Z1624⟩,Z2346,Z3649⟩,⟨⟨(R Z670 u69 69),(R (R Z6832 u25 25) u89 89),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1844,(R (R Z7736 u54 54) u118 118),Z1844,Z1844⟩,Z2645,Z3985⟩,⟨⟨Z1019,(R (R Z6996 u54 54) u118 118),Z1019,Z1019⟩,(R u55 Z1997 55),(R (R Z3020 u51 51) u57 57),Z4207⟩⟩,⟨⟨⟨Z189,Z4623,Z189,Z189⟩,⟨(R u32 Z1430 32),(R (R Z7442 u25 25) u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R Z2239 u75 75),Z3352⟩,⟨⟨Z382,Z5089,Z382,Z382⟩,⟨(R u113 (R u65 Z1704 65) 113),Z7606,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u112 Z2390 112),Z3716⟩,⟨⟨Z765,Z6857,Z765,Z765⟩,⟨Z1865,(R (R Z7760 u54 54) u118 118),Z1865,Z1865⟩,Z2678,Z4039⟩,⟨⟨(R u85 Z1070 85),(R (R Z7030 u54 54) u118 118),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u48 Z2047 48),Z3050,Z4257⟩⟩,⟨⟨⟨Z261,Z4699,Z261,Z261⟩,⟨(R u85 Z1507 85),(R (R Z7482 u54 54) u118 118),(R u85 Z1507 85),(R u85 Z1507 85)⟩,(R u112 Z2280 112),Z3445⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z5399,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨Z1758,(R (R Z7695 u25 25) u89 89),Z1758,Z1758⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3820⟩,⟨⟨Z922,Z6891,Z922,Z922⟩,⟨Z1894,(R (R Z7790 u54 54) u118 118),Z1894,Z1894⟩,(R (R (R Z2887 u118 118) u119 119) u128 128),Z4103⟩,⟨⟨(R u85 Z1177 85),(R (R Z7102 u54 54) u118 118),(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R (R Z2109 u9 9) u57 57),(R Z3103 u128 128),Z4369⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4448,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u96 Z1242 96),(R (R Z7140 u54 54) u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u10 Z2156 10),(R (R Z3206 u118 118) u128 128)⟩,⟨⟨Z300,Z4829,Z300,Z300⟩,⟨(R u32 Z1577 32),Z7540,(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2334,Z3616⟩,⟨⟨(R Z643 u9 9),(R (R Z6795 u25 25) u89 89),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1812,(R (R (R (R Z7718 u25 25) u54 54) u89 89) u118 118),Z1812,Z1812⟩,(R u113 Z2556 113),Z3868⟩,⟨⟨(R Z985 u81 81),Z6970,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1973 u118 118),(R (R Z7826 u54 54) u118 118),(R Z1973 u118 118),(R Z1973 u118 118)⟩,Z2991,Z4173⟩⟩,⟨⟨⟨Z159,Z4511,Z159,Z159⟩,⟨(R u11 Z1379 11),(R (R Z7400 u25 25) u89 89),(R u11 Z1379 11),(R u11 Z1379 11)⟩,(R u11 Z2205 11),Z3320⟩,⟨⟨Z344,Z4971,Z344,Z344⟩,⟨(R u96 Z1645 96),(R (R Z7586 u25 25) u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u48 Z2359 48),Z3658⟩,⟨⟨Z705,(R (R Z6837 u25 25) u89 89),Z705,Z705⟩,⟨Z1848,Z7742,Z1848,Z1848⟩,(R (R Z2649 u50 50) u51 51),Z3999⟩,⟨⟨Z1025,Z7002,Z1025,Z1025⟩,Z2014,Z3028,Z4227⟩⟩,⟨⟨⟨Z193,Z4635,Z193,Z193⟩,⟨(R u96 Z1446 96),Z7450,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2243 48),Z3380⟩,⟨⟨Z398,Z5132,Z398,Z398⟩,⟨(R Z1734 u2 2),(R (R Z7613 u54 54) u118 118),(R Z1734 u2 2),(R Z1734 u2 2)⟩,(R u48 Z2409 48),Z3759⟩,⟨⟨(R (R Z772 u75 75) u80 80),Z6863,(R (R Z772 u75 75) u80 80),(R (R Z772 u75 75) u80 80)⟩,⟨Z1869,Z7767,Z1869,Z1869⟩,(R u55 (R u49 Z2693 49) 55),Z4059⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z7073,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,(R u112 Z2061 112),(R Z3075 u64 64),Z4279⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4711,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1531 32),(R (R Z7512 u25 25) u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2287 112),Z3467⟩,⟨⟨(R u11 Z519 11),Z5592,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨Z1762,(R (R Z7699 u25 25) u89 89),Z1762,Z1762⟩,(R u112 Z2477 112),Z3825⟩,⟨⟨(R Z931 u81 81),Z6895,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R Z1919 u69 69),Z7800,(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u113 Z2921 113),Z4111⟩,⟨⟨(R u85 Z1188 85),(R (R Z7121 u25 25) u89 89),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2116,Z3109,Z4387⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4457,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1250,(R (R Z7147 u54 54) u118 118),Z1250,Z1250⟩,Z2168,(R u55 Z3222 55)⟩,⟨⟨Z309,Z4915,Z309,Z309⟩,⟨(R u96 Z1601 96),Z7546,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2338,Z3633⟩,⟨⟨Z656,(R (R Z6801 u54 54) u118 118),Z656,Z656⟩,⟨Z1817,(R (R (R (R Z7724 u25 25) u54 54) u89 89) u118 118),Z1817,Z1817⟩,(R u113 Z2603 113),Z3877⟩,⟨⟨Z992,(R (R Z6985 u25 25) u89 89),Z992,Z992⟩,Z1977,Z2996,Z4187⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4563,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R (R Z1407 u75 75) u89 89),Z7422,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,Z2218,Z3325⟩,⟨⟨(R Z349 u69 69),Z4985,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7591,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u112 Z2376 112),Z3670⟩,⟨⟨(R Z721 u80 80),(R (R Z6843 u54 54) u118 118),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1853,Z7747,Z1853,Z1853⟩,Z2663,Z4017⟩,⟨⟨Z1031,Z7008,Z1031,Z1031⟩,(R Z2024 u119 119),Z3041,Z4235⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4647,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1456 96),Z7454,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2253 48),Z3412⟩,⟨⟨(R Z404 u80 80),Z5196,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1749,(R (R Z7625 u54 54) u118 118),Z1749,Z1749⟩,(R u112 Z2430 112),Z3765⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6868,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1879,Z7774,Z1879,Z1879⟩,(R u55 Z2796 55),Z4071⟩,⟨⟨(R u85 Z1124 85),Z7079,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u112 Z2070 112),Z3082,Z4299⟩⟩,⟨⟨⟨Z285,Z4719,Z285,Z285⟩,⟨(R u96 Z1546 96),(R (R Z7516 u25 25) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2313,Z3495⟩,⟨⟨(R u11 (R (R Z536 u3 3) u9 9) 11),Z5771,(R u11 (R (R Z536 u3 3) u9 9) 11),(R u11 (R (R Z536 u3 3) u9 9) 11)⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z7704 u25 25) u89 89),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R u49 Z2501 49),Z3831⟩,⟨⟨Z936,Z6933,Z936,Z936⟩,⟨Z1924,Z7806,Z1924,Z1924⟩,(R u113 Z2933 113),Z4121⟩,⟨⟨(R u32 Z1210 32),(R (R Z7126 u25 25) u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2125,Z3141,Z4404⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4417,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u32 Z1221 32),Z7131,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2135,(R Z3156 u117 117)⟩,⟨⟨Z292,Z4731,Z292,Z292⟩,⟨(R u96 Z1557 96),Z7522,(R u96 Z1557 96),(R u96 Z1557 96)⟩,Z2327,Z3503⟩,⟨⟨(R (R (R Z612 u74 74) u75 75) u80 80),(R (R Z6737 u25 25) u89 89),(R (R (R Z612 u74 74) u75 75) u80 80),(R (R (R Z612 u74 74) u75 75) u80 80)⟩,⟨Z1798,(R (R Z7710 u25 25) u89 89),Z1798,Z1798⟩,(R u113 Z2512 113),Z3854⟩,⟨⟨Z968,(R (R Z6941 u54 54) u118 118),Z968,Z968⟩,⟨Z1954,Z7816,Z1954,Z1954⟩,Z2959,Z4139⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4492,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1355 u89 89),(R (R Z7158 u54 54) u118 118),(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R Z2185 u74 74),(R (R Z3259 u119 119) u128 128)⟩,⟨⟨(R Z323 u3 3),Z4938,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1606 96),(R (R Z7578 u25 25) u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2343,Z3644⟩,⟨⟨(R Z666 u69 69),(R (R Z6829 u25 25) u89 89),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1834,(R (R Z7732 u25 25) u89 89),Z1834,Z1834⟩,(R u113 Z2617 113),Z3975⟩,⟨⟨Z1016,(R (R Z6991 u25 25) u89 89),Z1016,Z1016⟩,(R u55 Z1993 55),Z3006,Z4203⟩⟩,⟨⟨⟨Z186,Z4579,Z186,Z186⟩,⟨(R u32 Z1414 32),(R (R Z7438 u25 25) u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2232,Z3335⟩,⟨⟨Z359,Z5061,Z359,Z359⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7600 u54 54) u118 118),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u112 Z2387 112),Z3703⟩,⟨⟨Z738,Z6853,Z738,Z738⟩,⟨Z1859,(R (R Z7754 u54 54) u118 118),Z1859,Z1859⟩,Z2675,Z4033⟩,⟨⟨Z1039,Z7021,Z1039,Z1039⟩,(R Z2029 u119 119),Z3047,Z4245⟩⟩,⟨⟨⟨Z250,Z4683,Z250,Z250⟩,⟨(R u85 Z1500 85),(R (R Z7469 u54 54) u118 118),(R u85 Z1500 85),(R u85 Z1500 85)⟩,(R u112 Z2274 112),Z3427⟩,⟨⟨(R u10 Z472 10),Z5330,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1755,(R (R Z7691 u25 25) u89 89),Z1755,Z1755⟩,(R u112 Z2435 112),Z3774⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z6886,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1887,Z7781,Z1887,Z1887⟩,Z2840,Z4087⟩,⟨⟨Z1148,(R (R Z7096 u25 25) u89 89),Z1148,Z1148⟩,Z2083,(R Z3099 u128 128),Z4315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4435,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z1236 96),Z7136,(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2144,Z3190⟩,⟨⟨(R Z296 u69 69),Z4755,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1561 96),Z7532,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2331,Z3531⟩,⟨⟨Z618,(R (R Z6782 u25 25) u89 89),Z618,Z618⟩,⟨Z1809,(R (R Z7715 u25 25) u89 89),Z1809,Z1809⟩,(R u113 Z2550 113),Z3860⟩,⟨⟨Z980,(R (R Z6960 u25 25) u89 89),Z980,Z980⟩,⟨Z1963,Z7822,Z1963,Z1963⟩,(R (R Z2971 u50 50) u57 57),Z4167⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4505,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1359 u74 74),(R (R Z7165 u54 54) u118 118),(R Z1359 u74 74),(R Z1359 u74 74)⟩,Z2189,Z3317⟩,⟨⟨Z334,Z4953,Z334,Z334⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R Z7582 u25 25) u89 89),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,Z2347,Z3651⟩,⟨⟨Z671,(R (R Z6833 u25 25) u89 89),Z671,Z671⟩,⟨Z1845,Z7739,Z1845,Z1845⟩,Z2646,Z3987⟩,⟨⟨Z1021,Z6999,Z1021,Z1021⟩,Z2004,(R (R Z3021 u51 51) u57 57),Z4213⟩⟩,⟨⟨⟨Z190,Z4627,Z190,Z190⟩,⟨(R u96 Z1440 96),(R (R Z7443 u25 25) u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R Z2240 u75 75),Z3357⟩,⟨⟨Z385,Z5095,Z385,Z385⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7607 u54 54) u118 118),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2401,Z3739⟩,⟨⟨Z766,(R (R Z6858 u54 54) u118 118),Z766,Z766⟩,⟨Z1866,(R (R Z7761 u54 54) u118 118),Z1866,Z1866⟩,Z2679,Z4041⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z7069,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,(R u48 Z2048 48),Z3051,Z4259⟩⟩,⟨⟨⟨Z262,Z4704,Z262,Z262⟩,⟨(R u85 Z1512 85),(R (R Z7490 u25 25) u89 89),(R u85 Z1512 85),(R u85 Z1512 85)⟩,(R u112 Z2281 112),Z3446⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z5400,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨Z1759,(R (R Z7696 u25 25) u89 89),Z1759,Z1759⟩,(R u112 Z2472 112),Z3821⟩,⟨⟨Z925,Z6892,Z925,Z925⟩,⟨Z1896,Z7796,Z1896,Z1896⟩,(R (R (R Z2888 u118 118) u119 119) u128 128),Z4105⟩,⟨⟨Z1180,(R (R Z7118 u25 25) u89 89),Z1180,Z1180⟩,Z2110,(R Z3104 u128 128),Z4373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4452,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1244 96),Z7143,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2164,(R (R Z3208 u118 118) u128 128)⟩,⟨⟨Z303,Z4904,Z303,Z303⟩,⟨(R u32 Z1582 32),(R (R Z7541 u54 54) u118 118),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2335,Z3619⟩,⟨⟨(R Z644 u9 9),Z6796,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨Z1813,(R (R Z7720 u25 25) u89 89),Z1813,Z1813⟩,(R u113 Z2557 113),Z3869⟩,⟨⟨(R Z986 u81 81),(R (R Z6982 u25 25) u89 89),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1974 u118 118),Z7831,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z2993,Z4175⟩⟩,⟨⟨⟨Z160,Z4536,Z160,Z160⟩,⟨(R u11 Z1380 11),(R (R Z7412 u25 25) u89 89),(R u11 Z1380 11),(R u11 Z1380 11)⟩,(R u11 Z2209 11),Z3321⟩,⟨⟨Z346,Z4979,Z346,Z346⟩,⟨(R u96 Z1648 96),(R (R Z7587 u25 25) u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u48 Z2360 48),Z3663⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R (R Z6838 u25 25) u89 89),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨Z1850,(R (R Z7743 u54 54) u118 118),Z1850,Z1850⟩,(R (R Z2650 u50 50) u51 51),Z4001⟩,⟨⟨Z1027,(R (R Z7004 u54 54) u118 118),Z1027,Z1027⟩,Z2016,Z3031,Z4229⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4639,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1450 96),Z7451,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2247 48),Z3384⟩,⟨⟨(R Z400 u80 80),Z5150,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R (R Z1735 u2 2) u50 50),Z7615,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,(R u48 Z2411 48),Z3761⟩,⟨⟨(R (R Z773 u75 75) u80 80),(R (R Z6864 u54 54) u118 118),(R (R Z773 u75 75) u80 80),(R (R Z773 u75 75) u80 80)⟩,⟨Z1870,Z7768,Z1870,Z1870⟩,(R u49 Z2698 49),Z4065⟩,⟨⟨Z1095,Z7075,Z1095,Z1095⟩,(R u112 Z2064 112),(R Z3077 u64 64),Z4287⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4713,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1532 32),(R (R Z7513 u25 25) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2295,Z3488⟩,⟨⟨(R u11 Z522 11),Z5632,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨Z1763,(R (R (R (R Z7700 u25 25) u54 54) u89 89) u118 118),Z1763,Z1763⟩,(R u112 Z2478 112),Z3828⟩,⟨⟨(R Z932 u81 81),(R (R Z6896 u54 54) u118 118),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1920 u69 69) u117 117),Z7801,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u113 Z2924 113),Z4113⟩,⟨⟨Z1191,(R (R Z7122 u25 25) u89 89),Z1191,Z1191⟩,Z2119,Z3115,Z4389⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4459,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1307,Z7152,Z1307,Z1307⟩,Z2170,(R Z3234 u64 64)⟩,⟨⟨Z310,Z4921,Z310,Z310⟩,⟨(R u96 Z1602 96),(R (R Z7547 u54 54) u118 118),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2339,Z3637⟩,⟨⟨Z657,(R (R Z6807 u25 25) u89 89),Z657,Z657⟩,⟨Z1818,(R (R (R (R Z7725 u25 25) u54 54) u89 89) u118 118),Z1818,Z1818⟩,(R u113 Z2604 113),Z3878⟩,⟨⟨Z993,(R (R Z6986 u25 25) u89 89),Z993,Z993⟩,Z1978,Z2997,Z4189⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4565,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1408 u89 89),(R (R Z7434 u25 25) u89 89),(R Z1408 u89 89),(R Z1408 u89 89)⟩,Z2223,Z3326⟩,⟨⟨(R Z350 u69 69),Z4993,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1659,(R (R Z7592 u54 54) u118 118),Z1659,Z1659⟩,(R u112 Z2377 112),Z3679⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z6848,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1854,(R (R Z7749 u54 54) u118 118),Z1854,Z1854⟩,Z2669,Z4019⟩,⟨⟨Z1035,Z7013,Z1035,Z1035⟩,Z2025,Z3042,Z4237⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4659,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1457 96),(R (R Z7456 u54 54) u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2255 48),Z3417⟩,⟨⟨(R Z405 u80 80),Z5202,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1750,(R (R Z7626 u54 54) u118 118),Z1750,Z1750⟩,(R u112 Z2431 112),Z3767⟩,⟨⟨Z883,(R (R Z6869 u54 54) u118 118),Z883,Z883⟩,⟨Z1880,Z7775,Z1880,Z1880⟩,(R u55 Z2797 55),Z4072⟩,⟨⟨(R u85 Z1126 85),(R (R Z7084 u25 25) u89 89),(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u112 Z2071 112),Z3086,Z4303⟩⟩,⟨⟨⟨Z286,Z4723,Z286,Z286⟩,⟨(R u96 Z1547 96),(R (R (R (R Z7517 u25 25) u54 54) u89 89) u118 118),(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2314,Z3496⟩,⟨⟨(R u11 (R (R Z538 u3 3) u9 9) 11),Z5847,(R u11 (R (R Z538 u3 3) u9 9) 11),(R u11 (R (R Z538 u3 3) u9 9) 11)⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z7705 u25 25) u89 89),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3842⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R Z6935 u25 25) u89 89),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1929,(R (R Z7809 u54 54) u118 118),Z1929,Z1929⟩,(R u113 Z2936 113),Z4123⟩,⟨⟨(R u32 Z1212 32),(R (R Z7127 u25 25) u89 89),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2130,Z3147,Z4405⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4419,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z1229 96),(R (R Z7132 u54 54) u118 118),(R u96 Z1229 96),(R u96 Z1229 96)⟩,Z2136,(R Z3157 u117 117)⟩,⟨⟨Z293,Z4734,Z293,Z293⟩,⟨(R u96 Z1558 96),Z7523,(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2328,Z3505⟩,⟨⟨(R (R (R Z613 u74 74) u75 75) u80 80),Z6741,(R (R (R Z613 u74 74) u75 75) u80 80),(R (R (R Z613 u74 74) u75 75) u80 80)⟩,⟨Z1799,(R (R Z7711 u25 25) u89 89),Z1799,Z1799⟩,(R u113 Z2513 113),Z3855⟩,⟨⟨Z969,Z6943,Z969,Z969⟩,⟨Z1955,(R (R Z7818 u54 54) u118 118),Z1955,Z1955⟩,Z2962,Z4143⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4497,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1356 u74 74) u89 89),Z7161,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,(R Z2186 u74 74),(R Z3260 u128 128)⟩,⟨⟨(R Z326 u3 3),Z4940,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1607 96),(R (R Z7579 u25 25) u89 89),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2344,Z3645⟩,⟨⟨(R Z668 u69 69),(R (R Z6830 u25 25) u89 89),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1839,Z7733,Z1839,Z1839⟩,(R Z2626 u119 119),Z3977⟩,⟨⟨Z1017,Z6992,Z1017,Z1017⟩,(R u55 Z1994 55),Z3009,Z4204⟩⟩,⟨⟨⟨Z187,Z4583,Z187,Z187⟩,⟨(R u32 Z1420 32),(R (R (R (R Z7439 u25 25) u54 54) u89 89) u118 118),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R Z2237 u75 75),Z3339⟩,⟨⟨(R Z377 u16 16),Z5067,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7604,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u112 Z2388 112),Z3704⟩,⟨⟨(R Z748 u16 16),Z6854,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1860,Z7756,Z1860,Z1860⟩,Z2676,Z4035⟩,⟨⟨Z1040,(R (R Z7022 u54 54) u118 118),Z1040,Z1040⟩,(R u48 Z2035 48),Z3048,Z4247⟩⟩,⟨⟨⟨Z255,Z4691,Z255,Z255⟩,⟨(R u85 Z1501 85),(R (R Z7474 u54 54) u118 118),(R u85 Z1501 85),(R u85 Z1501 85)⟩,(R u112 Z2275 112),Z3428⟩,⟨⟨(R u10 Z475 10),Z5357,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1756,(R (R (R (R Z7692 u25 25) u54 54) u89 89) u118 118),Z1756,Z1756⟩,(R u112 Z2436 112),Z3794⟩,⟨⟨Z920,Z6888,Z920,Z920⟩,⟨Z1891,(R (R Z7782 u54 54) u118 118),Z1891,Z1891⟩,(R (R Z2866 u54 54) u64 64),Z4093⟩,⟨⟨(R u55 Z1167 55),Z7099,(R u55 Z1167 55),(R u55 Z1167 55)⟩,(R (R Z2107 u9 9) u57 57),(R Z3100 u128 128),Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4439,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u96 Z1238 96),Z7137,(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u10 Z2145 10),Z3191⟩,⟨⟨(R Z297 u69 69),Z4785,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1570,(R (R Z7534 u54 54) u118 118),Z1570,Z1570⟩,Z2332,Z3534⟩,⟨⟨(R Z639 u9 9),Z6787,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨Z1810,(R (R Z7716 u25 25) u89 89),Z1810,Z1810⟩,(R u113 Z2551 113),Z3861⟩,⟨⟨(R Z983 u81 81),Z6964,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1968,(R (R Z7824 u54 54) u118 118),Z1968,Z1968⟩,Z2978,Z4169⟩⟩,⟨⟨⟨Z141,Z4507,Z141,Z141⟩,⟨Z1360,(R (R Z7166 u54 54) u118 118),Z1360,Z1360⟩,Z2203,Z3318⟩,⟨⟨Z336,Z4959,Z336,Z336⟩,⟨(R u96 Z1643 96),(R (R (R (R Z7583 u25 25) u54 54) u89 89) u118 118),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u48 Z2349 48),Z3654⟩,⟨⟨(R u10 Z676 10),(R (R (R (R Z6834 u25 25) u54 54) u89 89) u118 118),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨Z1846,Z7740,Z1846,Z1846⟩,Z2647,Z3993⟩,⟨⟨Z1023,Z7000,Z1023,Z1023⟩,Z2007,(R (R Z3023 u51 51) u57 57),Z4221⟩⟩,⟨⟨⟨Z191,Z4632,Z191,Z191⟩,⟨(R u96 Z1444 96),Z7446,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R Z2241 u75 75),Z3372⟩,⟨⟨Z386,Z5118,Z386,Z386⟩,⟨Z1712,Z7609,Z1712,Z1712⟩,(R u48 Z2403 48),Z3756⟩,⟨⟨Z770,Z6860,Z770,Z770⟩,⟨Z1867,(R (R Z7762 u54 54) u118 118),Z1867,Z1867⟩,Z2680,Z4043⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R Z7071 u25 25) u89 89),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,(R u48 Z2050 48),Z3052,Z4263⟩⟩,⟨⟨⟨Z263,Z4708,Z263,Z263⟩,⟨(R Z1515 u89 89),Z7491,(R Z1515 u89 89),(R Z1515 u89 89)⟩,(R u112 Z2285 112),Z3449⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z5436,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨Z1760,(R (R Z7697 u25 25) u89 89),Z1760,Z1760⟩,(R u112 Z2473 112),Z3823⟩,⟨⟨Z926,Z6893,Z926,Z926⟩,⟨Z1897,Z7797,Z1897,Z1897⟩,(R (R (R Z2890 u118 118) u119 119) u128 128),Z4107⟩,⟨⟨(R u85 Z1185 85),(R (R Z7119 u25 25) u89 89),(R u85 Z1185 85),(R u85 Z1185 85)⟩,Z2112,Z3105,Z4375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4453,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1245 96),Z7144,(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2165,(R (R Z3210 u118 118) u128 128)⟩,⟨⟨Z304,Z4906,Z304,Z304⟩,⟨(R u96 Z1599 96),Z7543,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2336,Z3620⟩,⟨⟨Z650,Z6798,Z650,Z650⟩,⟨Z1814,(R (R Z7721 u25 25) u89 89),Z1814,Z1814⟩,(R u113 Z2558 113),Z3874⟩,⟨⟨(R Z988 u81 81),(R (R Z6983 u25 25) u89 89),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1975 u118 118),(R (R Z7847 u54 54) u118 118),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z2994,Z4179⟩⟩,⟨⟨⟨Z161,Z4537,Z161,Z161⟩,⟨Z1395,Z7414,Z1395,Z1395⟩,Z2210,Z3322⟩,⟨⟨(R Z347 u69 69),Z4983,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u96 Z1649 96),Z7589,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u48 Z2364 48),Z3665⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z6840,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨Z1851,Z7745,Z1851,Z1851⟩,(R (R Z2651 u50 50) u51 51),Z4009⟩,⟨⟨Z1029,Z7006,Z1029,Z1029⟩,Z2018,Z3033,Z4231⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4643,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1451 96),Z7452,(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2248 48),Z3385⟩,⟨⟨(R Z401 u80 80),Z5174,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R (R Z1736 u2 2) u50 50),(R (R Z7618 u54 54) u118 118),(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,(R u112 Z2428 112),Z3763⟩,⟨⟨(R (R Z775 u75 75) u80 80),Z6866,(R (R Z775 u75 75) u80 80),(R (R Z775 u75 75) u80 80)⟩,⟨Z1871,Z7769,Z1871,Z1871⟩,(R u55 Z2789 55),Z4067⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z7076,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,(R u112 Z2065 112),Z3080,Z4296⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4715,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1534 32),(R (R Z7514 u25 25) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2310,Z3489⟩,⟨⟨(R u11 Z531 11),Z5687,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨Z1765,(R (R Z7702 u25 25) u89 89),Z1765,Z1765⟩,(R u112 Z2481 112),Z3829⟩,⟨⟨(R Z933 u81 81),Z6898,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z7803 u54 54) u118 118),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u113 Z2927 113),Z4115⟩,⟨⟨(R Z1199 u119 119),(R (R (R (R Z7123 u25 25) u54 54) u89 89) u118 118),(R Z1199 u119 119),(R Z1199 u119 119)⟩,Z2121,(R Z3131 u57 57),Z4397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4467,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u10 Z1327 10),(R (R Z7153 u54 54) u118 118),(R u10 Z1327 10),(R u10 Z1327 10)⟩,Z2176,Z3250⟩,⟨⟨Z314,Z4923,Z314,Z314⟩,⟨(R u96 Z1603 96),(R (R Z7552 u54 54) u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2340,Z3639⟩,⟨⟨Z660,Z6808,Z660,Z660⟩,⟨Z1821,(R (R (R (R Z7726 u25 25) u54 54) u89 89) u118 118),Z1821,Z1821⟩,(R u113 Z2605 113),Z3881⟩,⟨⟨Z999,(R (R (R (R Z6987 u25 25) u54 54) u89 89) u118 118),Z999,Z999⟩,(R u55 Z1987 55),Z2998,Z4197⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4573,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R Z1409 u75 75) u89 89),(R (R Z7435 u25 25) u89 89),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,Z2226,Z3327⟩,⟨⟨(R Z352 u69 69),Z4996,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7596,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u112 Z2378 112),Z3697⟩,⟨⟨Z724,Z6849,Z724,Z724⟩,⟨Z1856,Z7751,Z1856,Z1856⟩,Z2670,Z4023⟩,⟨⟨Z1036,Z7016,Z1036,Z1036⟩,(R Z2026 u119 119),Z3043,Z4239⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4663,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1458 96),Z7459,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2260 48),Z3418⟩,⟨⟨(R u65 Z450 65),Z5235,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1751,(R (R Z7688 u25 25) u89 89),Z1751,Z1751⟩,(R u112 Z2432 112),Z3769⟩,⟨⟨Z894,Z6873,Z894,Z894⟩,⟨Z1881,Z7776,Z1881,Z1881⟩,(R u55 Z2807 55),Z4081⟩,⟨⟨(R u85 Z1127 85),Z7087,(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u112 Z2073 112),Z3087,Z4307⟩⟩,⟨⟨⟨Z288,Z4725,Z288,Z288⟩,⟨(R u96 Z1548 96),(R (R Z7519 u25 25) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2315,Z3498⟩,⟨⟨Z565,(R (R Z6720 u25 25) u89 89),Z565,Z565⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z7706 u25 25) u89 89),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R u113 Z2506 113),Z3847⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z6936,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1931,(R (R Z7810 u54 54) u118 118),Z1931,Z1931⟩,(R Z2942 u89 89),Z4127⟩,⟨⟨(R u32 Z1215 32),Z7128,(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2131,(R Z3152 u117 117),Z4407⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27613 ok27613)
