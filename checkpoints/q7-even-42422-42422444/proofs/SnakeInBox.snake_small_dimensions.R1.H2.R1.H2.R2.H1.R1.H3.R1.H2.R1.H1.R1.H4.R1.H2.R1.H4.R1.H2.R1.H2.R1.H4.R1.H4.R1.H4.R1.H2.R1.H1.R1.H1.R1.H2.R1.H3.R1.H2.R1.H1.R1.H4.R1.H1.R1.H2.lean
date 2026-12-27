import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s44463 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3522875) (lf 1126027458379579442) (lf 286731)) (node (lf 127005875364007) (lf 9371765730346996776988) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 725157614459142152) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 639588116256112652) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 112711552835717) (lf 3211631) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226791) (lf 8043735266125826129950) (lf 12819226791) (lf 12819226791)) (node (lf 14027432137) (lf 1098956382188871694) (lf 14027432137) (lf 14027432137)) (node (lf 16175145169) (lf 747675606019391502) (lf 16175145169) (lf 16175145169))) (node (node (lf 10537345157) (lf 927828389891694622) (lf 10537345157) (lf 10537345157)) (node (lf 3825655861) (lf 7600959373956556062766) (lf 3825655861) (lf 3825655861)) (node (lf 8120901657) (lf 1125990077601628196) (lf 8120901657) (lf 8120901657)) (node (lf 13946297033705294348346) (lf 891802890870751254) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 51129237069837) (lf 7896026197850478526480) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325179) (lf 9298122885732774887482) (lf 17114325179) (lf 17114325179)) (node (lf 6375989279) (lf 6124958618387998687240) (lf 6375989279) (lf 6375989279)) (node (lf 3178765) (lf 8781695098869074690074) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355835527) (lf 3211591) (lf 9224416987425234813010) (lf 13355835527)) (node (lf 57727112224777) (lf 9150566931048665137180) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698537165) (lf 1071945231127920648) (lf 14698537165) (lf 14698537165)) (node (lf 16175112397) (lf 1125976880844029964) (lf 16175112397) (lf 16175112397))) (node (node (lf 43433863536651) (lf 3342709) (lf 43433863536651) (lf 43433863536651)) (node (lf 7583703081) (lf 7379517376979811090472) (lf 7583703081) (lf 7583703081)) (node (lf 133605361377491) (lf 141300532297750) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028083) (lf 9224065669270903930894) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 30238650343447) (lf 963872580610506787) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416524441) (lf 9372080992216517935150) (lf 12416524441) (lf 12416524441)) (node (lf 67626341195803) (lf 108862456250418) (lf 67626341195803) (lf 67626341195803)) (node (lf 114852675792889672658288700) (lf 130849266090006) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 52231030431771) (lf 8043483061248158040088) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564857) (lf 9150548940839411433544) (lf 1564857) (lf 1564857)) (node (lf 729169) (lf 1098953083653898248) (lf 729169) (lf 729169)) (node (lf 3326231) (lf 1071946878650040356) (lf 3326231) (lf 3326231)))) (node (node (node (lf 110511187370119) (lf 3162451) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560118009301034123428) (lf 6862963501421172195358) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695823) (lf 76969169657868) (lf 1695823) (lf 1695823)) (node (lf 62129856929871) (lf 9002749775282748817420) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 927837191354318991) (lf 3219847) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1378133375436873762) (lf 7896134297435675148328) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 14564368595) (lf 1157516374034399258) (lf 14564368595) (lf 14564368595)) (node (lf 8523817015) (lf 891790796242960398) (lf 8523817015) (lf 8523817015))) (node (node (lf 14564139161) (lf 1144052852273938467) (lf 14564139161) (lf 14564139161)) (node (lf 4094124077) (lf 9297996782744185028662) (lf 4094124077) (lf 4094124077)) (node (lf 14698569883) (lf 1098987171535028294) (lf 14698569883) (lf 14698569883)) (node (lf 1153061708313116862) (lf 1126030756914511894) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1319071) (lf 9371909843336049639448) (lf 1319071) (lf 1319071)) (node (lf 178126521466952) (lf 9150666037728258162766) (lf 178126521466952) (lf 178126521466952)) (node (lf 2105553) (lf 8781388844198808289288) (lf 2105553) (lf 2105553)) (node (lf 3408159) (lf 891803990382493734) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1155085) (lf 3473761) (lf 1155085) (lf 1155085)) (node (lf 1450157) (lf 7600896314765679738910) (lf 1450157) (lf 1450157)) (node (lf 16040714383) (lf 141296773808142) (lf 16040714383) (lf 16040714383)) (node (lf 132507191861423) (lf 8560181039900245147660) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 79724190736521) (lf 711647908310794256) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 9150395803058917769260) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 1157562553523453978) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410180837560) (lf 9003056021156922195982) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10404369013426366930954) (lf 7895918111459421437968) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12684992669) (lf 9371927874227233570870) (lf 12684992669) (lf 12684992669)) (node (lf 16980353243) (lf 1157562559563251828) (lf 16980353243) (lf 16980353243)) (node (lf 3260675) (lf 9224119719063502241818) (lf 3260675) (lf 3260675))) (node (node (lf 1026919682631073957) (lf 9297870667660967264284) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 118210990497927) (lf 9372026973210245202010) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 8560181037701221892104) (lf 15638257863) (lf 15638257863)) (node (lf 3457325) (lf 9003056034351061729318) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 8560235114981610897478) (lf 1204359)) (node (lf 1035927981128999046) (lf 8043618171436002656284) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 99135754527527676485877768) (lf 725164211529007112) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803273) (lf 8781289767206029213708) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 918828891648401540) (lf 3309935) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040583343) (lf 9150566932148176764958) (lf 16040583343) (lf 16040583343)) (node (lf 14027399313) (lf 1125977980355747854) (lf 14027399313) (lf 14027399313)) (node (lf 16443662547) (lf 1044913185855029262) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295441541) (lf 1144001175226703902) (lf 14295441541) (lf 14295441541)) (node (lf 3825639449) (lf 9371846805035894243374) (lf 3825639449) (lf 3825639449)) (node (lf 14564384921) (lf 891803996489564198) (lf 14564384921) (lf 14564384921)) (node (lf 139105067032763) (lf 1098968476816801814) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10537361549) (lf 8043618164838932889616) (lf 10537361549) (lf 10537361549)) (node (lf 12819226783) (lf 9298140900131284402234) (lf 12819226783) (lf 12819226783)) (node (lf 17114587355) (lf 8559928836122088685576) (lf 17114587355) (lf 17114587355)) (node (lf 3211535) (lf 9224443978236673507354) (lf 3211535) (lf 3211535)))) (node (node (node (lf 22541666230281) (lf 3342663) (lf 9003083092232709718120) (lf 22541666230281)) (node (lf 101716168335525) (lf 9372062967922403770396) (lf 101716168335525) (lf 101716168335525)) (node (lf 1786062) (lf 1125988426656464904) (lf 1786062) (lf 1786062)) (node (lf 16174915757) (lf 7305604284502109274124) (lf 16174915757) (lf 16174915757))) (node (node (lf 9961593105864873598986) (lf 3277175) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11879702673) (lf 8043600163634562908200) (lf 11879702673) (lf 11879702673)) (node (lf 981902380739747986) (lf 141302814277654) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 134706483601589) (lf 7748371179367729233934) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1252030385236410391) (lf 1144026463994478627) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 34638576115739) (lf 9371864822732938641460) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832853203) (lf 127554154201138) (lf 14832853203) (lf 14832853203)) (node (lf 16980549853) (lf 1044943972181000214) (lf 16980549853) (lf 16980549853))) (node (node (lf 86441664369572614550765582) (lf 7895918115857467949080) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1548473) (lf 9372026963314640552008) (lf 1548473) (lf 1548473)) (node (lf 106390194915959185433296928) (lf 693629112761401352) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473689) (lf 8560181053094384680996) (lf 3473689) (lf 3473689)))) (node (node (node (lf 92919001391241) (lf 3293523) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560118009301034107016) (lf 7600842271570151194654) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12322848423588720590862) (lf 891801246301208588) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 62129856700463) (lf 7748380185467472363532) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 26939175854093) (lf 3375485) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412517) (lf 8855392010868080934952) (lf 64324987412517) (lf 64324987412517)) (node (lf 16443449557) (lf 1157533966220705818) (lf 16443449557) (lf 16443449557)) (node (lf 205617131094070) (lf 1098956382189010958) (lf 205617131094070) (lf 205617131094070))) (node (node (lf 17044376608779) (lf 5829873768000938803216) (lf 17044376608779) (lf 17044376608779)) (node (lf 4094074909) (lf 9371846809433940754486) (lf 4094074909) (lf 4094074909)) (node (lf 6241869909) (lf 1071972170840522834) (lf 6241869909) (lf 6241869909)) (node (lf 1056889) (lf 7305649328194964455450) (lf 1056889) (lf 1056889))) (node (node (lf 303139) (lf 6198817663272125448220) (lf 303139) (lf 303139)) (node (lf 21743960140) (lf 9372081009808703979598) (lf 21743960140) (lf 21743960140)) (node (lf 23757406242) (lf 7748380183268449107976) (lf 23757406242) (lf 23757406242)) (node (lf 3260709) (lf 1098969576328544294) (lf 3260709) (lf 3260709)))) (node (node (node (lf 42334217674763) (lf 3162467) (lf 42334217674763) (lf 42334217674763)) (node (lf 12684992653) (lf 9150422816960100646942) (lf 12684992653) (lf 12684992653)) (node (lf 7583965263) (lf 1157515273717448718) (lf 7583965263) (lf 7583965263)) (node (lf 140203773255855) (lf 8560235083095773691916) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7674638256168252850316) (lf 927820693310300176) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3691405351) (lf 9150485875051465343020) (lf 3691405351) (lf 3691405351)) (node (lf 122060287959250) (lf 90170758414372) (lf 122060287959250) (lf 122060287959250)) (node (lf 69827377979499) (lf 9224470993237368012814) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 102814874558611) (lf 9297870661063897497616) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228341815) (lf 9372062982216054931510) (lf 4228341815) (lf 4228341815)) (node (lf 14832803997) (lf 6051162634893771505672) (lf 14832803997) (lf 14832803997)) (node (lf 3326211) (lf 1071941381091901466) (lf 3326211) (lf 3326211))) (node (node (lf 1368103) (lf 6862963500321660567580) (lf 1368103) (lf 1368103)) (node (lf 127007486173319) (lf 9372063014101892137072) (lf 127007486173319) (lf 127007486173319)) (node (lf 15503777959) (lf 8560235080896750436360) (lf 15503777959) (lf 15503777959)) (node (lf 3457327) (lf 9224471006431507546150) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 11074084997) (lf 3547567) (lf 8781695123058330501190) (lf 11074084997)) (node (lf 31338833174565) (lf 9371783744745506291740) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147913) (lf 88519813251080) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063176) (lf 738667307118805004) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 17043571204107) (lf 3441009) (lf 17043571204107) (lf 17043571204107)) (node (lf 1450033) (lf 9372062969021915398174) (lf 1450033) (lf 1450033)) (node (lf 1522266157846528083) (lf 88521021014038) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727597867093) (lf 6051225688587089690638) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14295670941) (lf 963865983540641827) (lf 14295670941) (lf 14295670941)) (node (lf 8120639513) (lf 9150539919346505515054) (lf 8120639513) (lf 8120639513)) (node (lf 16711885001) (lf 1044926383820439590) (lf 16711885001) (lf 16711885001)) (node (lf 1144052860663513306) (lf 945847186716147734) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 14832345229) (lf 7896134284241535614992) (lf 14832345229) (lf 14832345229)) (node (lf 516153) (lf 9372062984415078187066) (lf 516153) (lf 516153)) (node (lf 14967038111) (lf 693629111150755848) (lf 14967038111) (lf 14967038111)) (node (lf 3440913) (lf 7748380198661611896868) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1188972293469110281) (lf 3539273) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 128104984289447) (lf 6862945487022662680606) (lf 128104984289447) (lf 128104984289447)) (node (lf 1495245659191222284) (lf 88520081457164) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16980222125) (lf 9002704739286475030540) (lf 16980222125) (lf 16980222125))) (node (node (lf 113811198713999) (lf 3408249) (lf 113811198713999) (lf 113811198713999)) (node (lf 16174686381) (lf 7379535391378320605224) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 134151224066070) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 9224110705267177717774) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1253401) (lf 1144027563506122787) (lf 1253401) (lf 1253401)) (node (lf 11585104751533025091610) (lf 9150539922645040398388) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14832853147) (lf 141303619682354) (lf 14832853147) (lf 14832853147)) (node (lf 8523833455) (lf 1044950569250865174) (lf 8523833455) (lf 8523833455))) (node (node (lf 999903581619609754) (lf 7895963151853741735960) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1515697) (lf 9372062994310682837068) (lf 1515697) (lf 1515697)) (node (lf 1826977) (lf 8781343808202534502408) (lf 1826977) (lf 1826977)) (node (lf 3244315) (lf 8560235096289913225252) (lf 3244315) (lf 3244315)))) (node (node (node (lf 6198790635083801870468) (lf 3391835) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1523884) (lf 8043591150937750011934) (lf 1523884) (lf 1523884)) (node (lf 14027448519) (lf 1071945231396356108) (lf 14027448519) (lf 14027448519)) (node (lf 69826438094895) (lf 9224119711366920847372) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 26939175837705) (lf 3473789) (lf 26939175837705) (lf 26939175837705)) (node (lf 11363716799950966136868) (lf 9150548923247225389096) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 48934106587159) (lf 1157552657918656538) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121131113) (lf 8781541969884674048014) (lf 8121131113) (lf 8121131113))) (node (node (lf 50029725442059) (lf 7895909104260166680592) (lf 50029725442059) (lf 50029725442059)) (node (lf 8389107741) (lf 9371873831031705026614) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 1126015366369067090) (lf 6241820749) (lf 6241820749)) (node (lf 2105593) (lf 9002749782979330211866) (lf 2105593) (lf 2105593))) (node (node (lf 29140078370853) (lf 6862900449926877265948) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468220762757857351) (lf 9372081013107238862932) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16242229476) (lf 9224119709167897591816) (lf 16242229476) (lf 16242229476)) (node (lf 3211559) (lf 8781541983078813581350) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9887797112474236461066) (lf 3309923) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1433647) (lf 8043681222930297585694) (lf 1433647) (lf 1433647)) (node (lf 5436448785) (lf 141296774037518) (lf 5436448785) (lf 5436448785)) (node (lf 1144046262788145326) (lf 8781695091172493295628) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1728659) (lf 963853888912646168) (lf 1728659) (lf 1728659)) (node (lf 93694038668630720082395158) (lf 9298276000423524368428) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777753) (lf 1157533966891794468) (lf 1777753) (lf 1777753)) (node (lf 68727732002875) (lf 891797393312530454) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 120409073901723) (lf 7379454313390888255504) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228309023) (lf 9150485882748046737466) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 7748263089678137262088) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 8560181047596826542106) (lf 3482023) (lf 3482023))) (node (node (lf 1324087979945549858) (lf 8043564128240474112028) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1035941177416278150) (lf 10805583894) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66528037642281) (lf 8781695088973470040072) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309875) (lf 1098987168514752562) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 9597689991) (lf 3260741) (lf 9224444002425929318470) (lf 9597689991)) (node (lf 31338833174537) (lf 8043708243428550230044) (lf 31338833174537) (lf 31338833174537)) (node (lf 1044949476249747592) (lf 945844441561317384) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 9150666052579047833768) (lf 945832893064855564) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 43432789811215) (lf 3539313) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288703017) (lf 7895990182247599030312) (lf 3288703017) (lf 3288703017)) (node (lf 120410953392339) (lf 141298384551958) (lf 120410953392339) (lf 120410953392339)) (node (lf 1675407239156768852) (lf 7748326143371455447054) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 954862087519273106) (lf 963870381587218467) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16711622839) (lf 9371909855430677545006) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 1098969579348983846) (lf 1794139) (lf 1794139)) (node (lf 1144052310303523002) (lf 1125991174495322134) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 34636696870935) (lf 5829873772398985314328) (lf 34636696870935) (lf 34636696870935)) (node (lf 466993) (lf 9371873840927309676616) (lf 466993) (lf 466993)) (node (lf 778333) (lf 891787497707847688) (lf 778333) (lf 778333)) (node (lf 3211543) (lf 9224119724561060380708) (lf 3211543) (lf 3211543)))) (node (node (node (lf 84122371432583) (lf 3539277) (lf 84122371432583) (lf 84122371432583)) (node (lf 128105521160357) (lf 8043537107742221467678) (lf 128105521160357) (lf 128105521160357)) (node (lf 14832738445) (lf 738678858970333196) (lf 14832738445) (lf 14832738445)) (node (lf 138554572898476) (lf 7305649320498383061004) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 113811198828687) (lf 3506553) (lf 113811198828687) (lf 113811198828687)) (node (lf 32439284441139) (lf 9371783751342576058408) (lf 32439284441139) (lf 32439284441139)) (node (lf 7852466261) (lf 141304022384662) (lf 7852466261) (lf 7852466261)) (node (lf 9150688575524852891828) (lf 8560036925811680657422) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 84628054252200188107210760) (lf 1144031961552699427) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16845889723) (lf 9372080995515052818484) (lf 16845889723) (lf 16845889723)) (node (lf 16846151899) (lf 1157540566243360838) (lf 16846151899) (lf 16846151899)) (node (lf 115457138711704186097745982) (lf 1071984262045827094) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 270367) (lf 8855256894083166552088) (lf 270367) (lf 270367)) (node (lf 2105521) (lf 8855401038958056620110) (lf 2105521) (lf 2105521)) (node (lf 1810593) (lf 738665109035188232) (lf 1810593) (lf 1810593)) (node (lf 3473693) (lf 8781695104366632828964) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7379454317793767399556) (lf 3318163) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1351112876781576204) (lf 8855256897381701435422) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 16040714439) (lf 1157559254048997388) (lf 16040714439) (lf 16040714439)) (node (lf 132507192058063) (lf 1071933684510507020) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 82209907356971112272592904) (lf 3383707) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12685058213) (lf 9298275998224501112872) (lf 12685058213) (lf 12685058213)) (node (lf 47834326425623) (lf 1098966830100152346) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955257345633878072) (lf 8781596013080202592270) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 50031738740763) (lf 6715326490739862650896) (lf 50031738740763) (lf 50031738740763)) (node (lf 16980091067) (lf 9150548930943806783542) (lf 16980091067) (lf 16980091067)) (node (lf 6241755165) (lf 1157562558757945448) (lf 6241755165) (lf 6241755165)) (node (lf 3195139) (lf 7748380193164053757978) (lf 3195139) (lf 3195139))) (node (node (lf 1315079681447600162) (lf 7895918118056491204636) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 118211393167559) (lf 9372026971011221946454) (lf 118211393167559) (lf 118211393167559)) (node (lf 2007269) (lf 1071931485487251464) (lf 2007269) (lf 2007269)) (node (lf 3326247) (lf 8781596026274342125606) (lf 3326247) (lf 3326247)))) (node (node (node (lf 112710479126669) (lf 3260777) (lf 112710479126669) (lf 112710479126669)) (node (lf 91277957943850287122137102) (lf 7896134291938117009438) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448525) (lf 1157540562485264398) (lf 14027448525) (lf 14027448525)) (node (lf 13577380161132323012656) (lf 9224443970540092112908) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 14295441555) (lf 756691601501478942) (lf 14295441555) (lf 14295441555)) (node (lf 12349530278) (lf 7896026214343152943150) (lf 12349530278) (lf 12349530278)) (node (lf 8120901717) (lf 1157552658589745188) (lf 8120901717) (lf 8120901717)) (node (lf 69827243499579) (lf 1098962979258581014) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 981886983818403986) (lf 8855220860888101011472) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8523341855) (lf 8043735281518988918842) (lf 8523341855) (lf 8523341855)) (node (lf 6376087583) (lf 9224002615577585745928) (lf 6376087583) (lf 6376087583)) (node (lf 3178761) (lf 8560235090792355086362) (lf 3178761) (lf 3178761))) (node (node (lf 127005338443943) (lf 6863008536317934354460) (lf 127005338443943) (lf 127005338443943)) (node (lf 5436416071) (lf 134151224172660) (lf 5436416071) (lf 5436416071)) (node (lf 1621361844068098088) (lf 9224470989938833129480) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3359031) (lf 1098993765584617522) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 17314365450) (lf 3350935) (lf 1099009158747635762) (lf 17314365450)) (node (lf 819750800968704134) (lf 7379535384781250838556) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 7047094345) (lf 1157503178686709768) (lf 7047094345) (lf 7047094345)) (node (lf 136904835915945) (lf 7305550241306580729868) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 112711552966797) (lf 3244399) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745419407) (lf 8043744273325080887326) (lf 11745419407) (lf 11745419407)) (node (lf 16174948557) (lf 1098966829294845966) (lf 16174948557) (lf 16174948557)) (node (lf 16175145137) (lf 78068681195534) (lf 16175145137) (lf 16175145137))) (node (node (lf 12147990681) (lf 963857187447529502) (lf 12147990681) (lf 12147990681)) (node (lf 3825655833) (lf 7896107279136445759534) (lf 3825655833) (lf 3825655833)) (node (lf 14564384981) (lf 1157562554194542628) (lf 14564384981) (lf 14564384981)) (node (lf 13946306040904549089338) (lf 945846087204503574) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 10478164982626875817996) (lf 9297978747454954586128) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12819292335) (lf 9371909862027747311674) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 639585917232857096) (lf 8523603999) (lf 8523603999)) (node (lf 3244301) (lf 9003056027753991962650) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3227975) (lf 9003083080138081812562) (lf 13356032135)) (node (lf 89462576903014139050622984) (lf 9298140883638609985564) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14631420108) (lf 1157555955245629448) (lf 14631420108) (lf 14631420108)) (node (lf 16175112365) (lf 6051225687487578062860) (lf 16175112365) (lf 16175112365))) (node (node (lf 43433863667727) (lf 3162487) (lf 43433863667727) (lf 43433863667727)) (node (lf 7583703057) (lf 7527091329569755938856) (lf 7583703057) (lf 7583703057)) (node (lf 120410953375891) (lf 115459526115350) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641320629) (lf 6125057700878335901710) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 47830836387863) (lf 927851479636181027) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622825) (lf 9371765743541136310324) (lf 16711622825) (lf 16711622825)) (node (lf 67626072694811) (lf 141300532297778) (lf 67626072694811) (lf 67626072694811)) (node (lf 14020102025499227422780) (lf 134148203626518) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 34636696838159) (lf 6198817661073102192664) (lf 34636696838159) (lf 34636696838159)) (node (lf 1564849) (lf 9298122893429356281928) (lf 1564849) (lf 1564849)) (node (lf 1056857) (lf 1125974681820774408) (lf 1056857) (lf 1056857)) (node (lf 3375385) (lf 1098968476816916516) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110512261111943) (lf 3195219) (lf 110512261111943) (lf 110512261111943)) (node (lf 8560081976655523119240) (lf 8043555122140730982430) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 61029271330887) (lf 88520081686540) (lf 61029271330887) (lf 61029271330887)) (node (lf 62129856929839) (lf 9224110704167666089996) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 927837191354310790) (lf 3244411) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1482805) (lf 8855364989270316662824) (lf 1482805) (lf 1482805)) (node (lf 134705007206611) (lf 88521021210650) (lf 134705007206611) (lf 134705007206611)) (node (lf 8120885303) (lf 945833992576712718) (lf 8120885303) (lf 8120885303))) (node (node (lf 119309428007049) (lf 5756068777307456864272) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094124061) (lf 9371783759039157452854) (lf 4094124061) (lf 4094124061)) (node (lf 138003407855771) (lf 1157559257941311558) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105473) (lf 1126034055449444374) (lf 2105473) (lf 2105473))) (node (node (lf 1319069) (lf 9372026936926361485336) (lf 1319069) (lf 1319069)) (node (lf 178126521466952) (lf 9372026966613175435342) (lf 178126521466952) (lf 178126521466952)) (node (lf 1712289) (lf 9224110701968642834440) (lf 1712289) (lf 1712289)) (node (lf 3490079) (lf 945847186716246054) (lf 3490079) (lf 3490079)))) (node (node (node (lf 15944059559947) (lf 3490145) (lf 15944059559947) (lf 15944059559947)) (node (lf 12684992677) (lf 7896044219945569435678) (lf 12684992677) (lf 12684992677)) (node (lf 8781650092566125265038) (lf 725164211931660302) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773452495) (lf 8781541968785162420236) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 97316511015049) (lf 756683904920084496) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825655831) (lf 9297969755648862617644) (lf 3825655831) (lf 3825655831)) (node (lf 122609976631495) (lf 747687708901818404) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153058409375531192) (lf 9224416950041839468558) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10404369013426501148682) (lf 8043492064049366286352) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 16980091053) (lf 9150666024534118629430) (lf 16980091053) (lf 16980091053)) (node (lf 14832853149) (lf 5239505895649074839560) (lf 14832853149) (lf 14832853149)) (node (lf 3285391) (lf 891797393312727066) (lf 3285391) (lf 3285391))) (node (node (lf 1026915284316102788) (lf 9371657643955939688476) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 127007083520135) (lf 9372063002007264231514) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638257831) (lf 8781541966586139164680) (lf 15638257831) (lf 15638257831)) (node (lf 3506477) (lf 9224416963235979001894) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 9798992004) (lf 3473729) (lf 8781596043866528170054) (lf 9798992004)) (node (lf 1035927981531652230) (lf 8855274910680699322396) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107132035271) (lf 738678858701897736) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803241) (lf 9002650696090946486284) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 918828892453732493) (lf 3342703) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16040452239) (lf 9298140884738121613342) (lf 16040452239) (lf 16040452239)) (node (lf 16174948497) (lf 1125988427059118094) (lf 16174948497) (lf 16174948497)) (node (lf 16846315731) (lf 1071934784021905422) (lf 16846315731) (lf 16846315731))) (node (node (lf 14295670937) (lf 963862685005709347) (lf 14295670937) (lf 14295670937)) (node (lf 8120639541) (lf 7896134300734210031662) (lf 8120639541) (lf 8120639541)) (node (lf 14564368585) (lf 1157533967026012198) (lf 14564368585) (lf 14564368585)) (node (lf 140204578857179) (lf 1125990074983677974) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 12684861595) (lf 8043681215233716191248) (lf 12684861595) (lf 12684861595)) (node (lf 17114325167) (lf 9371927876426256826426) (lf 17114325167) (lf 17114325167)) (node (lf 14967070879) (lf 8781289765007005958152) (lf 14967070879) (lf 14967070879)) (node (lf 3244303) (lf 9224470999834437779482) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40133852274697) (lf 3424585) (lf 9224444021117626990696) (lf 40133852274697)) (node (lf 92919941079177) (lf 9372080982320913285148) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 1157562552315494408) (lf 1679437) (lf 1679437)) (node (lf 16980418765) (lf 7748326142271943819276) (lf 16980418765) (lf 16980418765))) (node (node (lf 87420906365063) (lf 3309943) (lf 87420906365063) (lf 87420906365063)) (node (lf 16174686383) (lf 8855256902879259574312) (lf 16174686383) (lf 16174686383)) (node (lf 1089988771796639890) (lf 130852689133590) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139104933028053) (lf 8560027918612425900046) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1252047977422454807) (lf 963883575726948387) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 67624193450035) (lf 7822347327737772490804) (lf 67624193450035) (lf 67624193450035)) (node (lf 138003542139091) (lf 141302814277682) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980549821) (lf 1071965570347876374) (lf 16980549821) (lf 16980549821))) (node (node (lf 105014032031887) (lf 8043492068447412797464) (lf 105014032031887) (lf 105014032031887)) (node (lf 1548465) (lf 9372062992111659581512) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 7305604282303086018568) (lf 1827033) (lf 1827033)) (node (lf 3490073) (lf 8781541981979301953572) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110511187435657) (lf 3342675) (lf 110511187435657) (lf 110511187435657)) (node (lf 12550791341) (lf 7895990176750040891422) (lf 12550791341) (lf 12550791341)) (node (lf 12322920481182758518798) (lf 945844441829752844) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 69826438324303) (lf 8560036924712169029644) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 44531361898509) (lf 3391869) (lf 44531361898509) (lf 44531361898509)) (node (lf 64325255864357) (lf 9150539916047970631720) (lf 64325255864357) (lf 64325255864357)) (node (lf 16443482325) (lf 945844442769276954) (lf 16443482325) (lf 16443482325)) (node (lf 205616728162358) (lf 1125977980355887118) (lf 205616728162358) (lf 205616728162358))) (node (node (lf 32437673631771) (lf 6641530507245635469328) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107765) (lf 7896134305132256542774) (lf 8389107765) (lf 8389107765)) (node (lf 6241869901) (lf 1157555960211685458) (lf 6241869901) (lf 6241869901)) (node (lf 1056881) (lf 7748371185964799000602) (lf 1056881) (lf 1056881))) (node (node (lf 319523) (lf 6346391615862070296604) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 9150666041026793046100) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 8560036922513145774088) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 1125991174495420454) (lf 3309861) (lf 3309861)))) (node (node (node (lf 24740957921293) (lf 3195235) (lf 24740957921293) (lf 24740957921293)) (node (lf 1548461) (lf 9297996769550045495326) (lf 1548461) (lf 1548461)) (node (lf 5436465169) (lf 747686058359308302) (lf 5436465169) (lf 5436465169)) (node (lf 1144046262788341966) (lf 8781596011980690964492) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 7674638256168252850312) (lf 963849490866135056) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3691405335) (lf 9150539918246993887276) (lf 3691405335) (lf 3691405335)) (node (lf 118761685926086) (lf 90168610930724) (lf 118761685926086) (lf 118761685926086)) (node (lf 69827377979483) (lf 738675003700232214) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 120409073885339) (lf 9371657637358869921808) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341807) (lf 9372080996614564446262) (lf 4228341807) (lf 4228341807)) (node (lf 16980353229) (lf 6124949611188743929864) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 1098962979258777626) (lf 3350935) (lf 3350935))) (node (node (lf 30239724216359) (lf 8043555121041219354652) (lf 30239724216359) (lf 30239724216359)) (node (lf 127008023044231) (lf 9372081028500401651824) (lf 127008023044231) (lf 127008023044231)) (node (lf 1071984270166769830) (lf 8781596009781667708936) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3162419) (lf 945864778902454322) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1155205) (lf 3178821) (lf 9003056051943247773766) (lf 1155205)) (node (lf 22542605918217) (lf 8043681221830785957916) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906121) (lf 141296371384328) (lf 128107668906121) (lf 128107668906121)) (node (lf 9150666052579048063144) (lf 747674506507763724) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 25839664226315) (lf 3457393) (lf 25839664226315) (lf 25839664226315)) (node (lf 3288719405) (lf 9372080983420424912926) (lf 3288719405) (lf 3288719405)) (node (lf 185823237144659) (lf 90170758299670) (lf 185823237144659) (lf 185823237144659)) (node (lf 68727597867061) (lf 6125012664882062114830) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14295670917) (lf 963869282075574307) (lf 14295670917) (lf 14295670917)) (node (lf 12416639157) (lf 9298113871936450363438) (lf 12416639157) (lf 12416639157)) (node (lf 14564270233) (lf 1157552658723962918) (lf 14564270233) (lf 14564270233)) (node (lf 1144052860663513274) (lf 1044926379994693654) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 8117414157133615939724) (lf 9372026932528314974224) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 516145) (lf 9372080998813587701818) (lf 516145) (lf 516145)) (node (lf 17114587343) (lf 738665108095549448) (lf 17114587343) (lf 17114587343)) (node (lf 3457297) (lf 8560036937906308562980) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1188989885655154697) (lf 3391821) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 101716168335497) (lf 7379454321087469649950) (lf 101716168335497) (lf 101716168335497)) (node (lf 1712333) (lf 141296639590412) (lf 1712333) (lf 1712333)) (node (lf 138554573095116) (lf 9224065668171392303116) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 96217938911367) (lf 3424633) (lf 96217938911367) (lf 96217938911367)) (node (lf 11879653521) (lf 8043618178033072422952) (lf 11879653521) (lf 11879653521)) (node (lf 5973385299) (lf 134149076582422) (lf 5973385299) (lf 5973385299)) (node (lf 9298276040563618513108) (lf 747675606824828942) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 31337759301641) (lf 1144030862041055267) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685107355) (lf 9150548929844295155764) (lf 12685107355) (lf 12685107355)) (node (lf 14967070931) (lf 137449758998578) (lf 14967070931) (lf 14967070931)) (node (lf 8523833439) (lf 1071972167417741334) (lf 8523833439) (lf 8523833439))) (node (node (lf 8191210140627843104910) (lf 7379517368183718068248) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515681) (lf 9372081008709192351820) (lf 1515681) (lf 1515681)) (node (lf 1810649) (lf 9002704737087451774984) (lf 1810649) (lf 1810649)) (node (lf 3277083) (lf 8781596025174830497828) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7379382255801213173892) (lf 3440987) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1523886) (lf 6863008537417445982238) (lf 1523886) (lf 1523886)) (node (lf 16040730831) (lf 1157555955514064908) (lf 16040730831) (lf 16040730831)) (node (lf 13503584177088541573166) (lf 891789696731332620) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 44531361882121) (lf 3506557) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416622757) (lf 9371909852132142661672) (lf 12416622757) (lf 12416622757)) (node (lf 6376054867) (lf 1071945232335880218) (lf 6376054867) (lf 6376054867)) (node (lf 8121131097) (lf 9002902898769591320590) (lf 8121131097) (lf 8121131097))) (node (node (lf 50031738724379) (lf 8043483056850111528976) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 9150539923744552026166) (lf 12685107381) (lf 12685107381)) (node (lf 8389369941) (lf 1157562557281550418) (lf 8389369941) (lf 8389369941)) (node (lf 2105585) (lf 9224110711864247484442) (lf 2105585) (lf 2105585))) (node (node (lf 10773132750418941878306) (lf 7526983236581629083676) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 179225630408775) (lf 9298140915524447191126) (lf 179225630408775) (lf 179225630408775)) (node (lf 1908965) (lf 891787497708077064) (lf 1908965) (lf 1908965)) (node (lf 3227943) (lf 9002902911963730853926) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9887797121270329483274) (lf 3342691) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 61026184060967) (lf 9150485867354883948574) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583965257) (lf 891801246435426318) (lf 7583965257) (lf 7583965257)) (node (lf 1144045712428351662) (lf 9003056020057410568204) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14161240211) (lf 1116976278524944408) (lf 14161240211) (lf 14161240211)) (node (lf 104465954168998) (lf 9372080991117006307372) (lf 104465954168998) (lf 104465954168998)) (node (lf 5973401685) (lf 945846092506480676) (lf 5973401685) (lf 5973401685)) (node (lf 68727731871803) (lf 945840589646282774) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 837756402579759250) (lf 8855193839290336739344) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8523341879) (lf 8043699252721969889338) (lf 8523341879) (lf 8523341879)) (node (lf 6376087639) (lf 8559919828922833928200) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 8781541976481743814682) (lf 3514795) (lf 3514795))) (node (node (lf 1324087980348203042) (lf 6862999529118679597084) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1035945575462789254) (lf 141300532297761) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 62129453998121) (lf 9003056017858387312648) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326259) (lf 1126008766681628722) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 11208302727) (lf 3293509) (lf 9224471024023693590598) (lf 11208302727)) (node (lf 57727112241161) (lf 8043735265026314502172) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874296258696) (lf 1157540562082611208) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9150666052578913616040) (lf 1044912086343401484) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 43433863553039) (lf 3178869) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288702993) (lf 8855220874082240544808) (lf 3288702993) (lf 3288702993)) (node (lf 133605092925651) (lf 10804936726) (lf 133605092925651) (lf 133605092925651)) (node (lf 1675407239156768820) (lf 8559982882616152113166) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 954862087250788484) (lf 1080963973643681827) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 12416622761) (lf 9150666020136072118318) (lf 12416622761) (lf 12416622761)) (node (lf 51133398278171) (lf 1157559255793827878) (lf 51133398278171) (lf 51133398278171)) (node (lf 2072701) (lf 108856349179926) (lf 2072701) (lf 2072701))) (node (node (lf 52228882915351) (lf 6715317487938654404632) (lf 52228882915351) (lf 52228882915351)) (node (lf 1056825) (lf 8855392028460266979400) (lf 1056825) (lf 1056825)) (node (lf 778321) (lf 945830694041600008) (lf 778321) (lf 778321)) (node (lf 3227927) (lf 891802890870865956) (lf 3227927) (lf 3227927)))) (node (node (node (lf 92918464454791) (lf 3359055) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447385737) (lf 8855193846986918133790) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679501) (lf 1157515273583230988) (lf 1679501) (lf 1679501)) (node (lf 138553767592108) (lf 7748371178268217606156) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 783713206245908614) (lf 3539321) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11289668611578937106466) (lf 7600959370658021179432) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 7852499029) (lf 738678859909857306) (lf 7852499029) (lf 7852499029)) (node (lf 9298262528114529304756) (lf 8781397854696597929998) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10330573028833030774792) (lf 1117024657037197347) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16845856923) (lf 7896044233139708969014) (lf 16845856923) (lf 16845856923)) (node (lf 14967070875) (lf 1044943976006484038) (lf 14967070875) (lf 14967070875)) (node (lf 1153061709118554302) (lf 1099005860212703254) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 270365) (lf 9371765728147973521432) (lf 270365) (lf 270365)) (node (lf 2105505) (lf 9150548944137946316878) (lf 2105505) (lf 2105505)) (node (lf 1777873) (lf 7305649318299359805448) (lf 1777873) (lf 1777873)) (node (lf 3490077) (lf 9003056033251550101540) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006739467) (lf 3375457) (lf 1006739467) (lf 1006739467)) (node (lf 1351112876580175884) (lf 9371765731446508404766) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 13893165199) (lf 1125988426924900364) (lf 13893165199) (lf 13893165199)) (node (lf 132507192058031) (lf 1098955282677383180) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 82209907429036952849072140) (lf 3473791) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16443220149) (lf 9372062974519473537064) (lf 16443220149) (lf 16443220149)) (node (lf 5839151127) (lf 1098962980131733530) (lf 5839151127) (lf 5839151127)) (node (lf 136905641238745) (lf 9002956941965119864846) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 50031738707979) (lf 6862900443329807499280) (lf 50031738707979) (lf 50031738707979)) (node (lf 12685058221) (lf 9298122883533751631926) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 1157559260625666158) (lf 8389369885) (lf 8389369885)) (node (lf 3219847) (lf 8560036932408750424090) (lf 3219847) (lf 3219847))) (node (node (lf 99517413531813) (lf 8043492070646436053020) (lf 99517413531813) (lf 99517413531813)) (node (lf 127007486189767) (lf 9298276023513268551766) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876133) (lf 1098953083654127624) (lf 1876133) (lf 1876133)) (node (lf 3424553) (lf 9002956955159259398182) (lf 3424553) (lf 3424553)))) (node (node (node (lf 112711552868493) (lf 3309929) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 8043708244528061857822) (lf 11879702695) (lf 11879702695)) (node (lf 14027448521) (lf 1044923633766301710) (lf 14027448521) (lf 14027448521)) (node (lf 111225898279995991730552880) (lf 9224470992137856385036) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 12147990675) (lf 783713199668355102) (lf 12147990675) (lf 12147990675)) (node (lf 104465954168998) (lf 9150404811357684154414) (lf 104465954168998) (lf 104465954168998)) (node (lf 5973385241) (lf 1157555957124677668) (lf 5973385241) (lf 5973385241)) (node (lf 67627146502203) (lf 1125984577425457174) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 981886983952621714) (lf 9150395787665754980368) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325111) (lf 9150539925943575281722) (lf 12819325111) (lf 12819325111)) (node (lf 6376054863) (lf 639585915353808904) (lf 6376054863) (lf 6376054863)) (node (lf 3211529) (lf 8781596019677272358938) (lf 3211529) (lf 3211529))) (node (node (lf 127005875314855) (lf 7896026204447548293148) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973286983) (lf 137449759055994) (lf 5973286983) (lf 5973286983)) (node (lf 1621357445551554600) (lf 639588114377064460) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3359035) (lf 1126015363751493682) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 1106053) (lf 3375425) (lf 1126030756914511922) (lf 1106053)) (node (lf 1035927981531660455) (lf 7527109337371195686940) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 5973286921) (lf 88519813021704) (lf 5973286921) (lf 5973286921)) (node (lf 128108608430249) (lf 7748272099076415275020) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 774704907479523460) (lf 3260783) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040452263) (lf 9371909846634584522782) (lf 16040452263) (lf 16040452263)) (node (lf 14027432081) (lf 1098956383061966862) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464106941382832) (lf 891790796242731022) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14295474329) (lf 1116979577059827742) (lf 14295474329) (lf 14295474329)) (node (lf 8120639543) (lf 8855337970971087274030) (lf 8120639543) (lf 8120639543)) (node (lf 14564384969) (lf 91270270042150) (lf 14564384969) (lf 14564384969)) (node (lf 140204713140467) (lf 1044925280483049494) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 10478164998020239958042) (lf 9371765723749927010320) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12819292319) (lf 8855419042361449857082) (lf 12819292319) (lf 12819292319)) (node (lf 14967070935) (lf 7305550239107557474312) (lf 14967070935) (lf 14967070935)) (node (lf 3293453) (lf 9224416956638909235226) (lf 3293453) (lf 3293453)))) (node (node (node (lf 891803995215036551) (lf 3260743) (lf 9224444009022999085138) (lf 891803995215036551)) (node (lf 89464347826477860678582280) (lf 9371927859933582409756) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1687756) (lf 1098966828892192776) (lf 1687756) (lf 1687756)) (node (lf 16980517069) (lf 6125012663782550487052) (lf 16980517069) (lf 16980517069))) (node (node (lf 9961593097067841052682) (lf 3211639) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 11879702701) (lf 7600878305864728363048) (lf 11879702701) (lf 11879702701)) (node (lf 133605092909203) (lf 141301337702422) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664576213) (lf 738668407570071566) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 47832447000599) (lf 1117002666804314147) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622809) (lf 8043618184630142189620) (lf 16711622809) (lf 16711622809)) (node (lf 12765570287955625000986) (lf 115459526115378) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 14020102025498824769596) (lf 137447141163030) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 52228882882575) (lf 6715326495137909162008) (lf 52228882882575) (lf 52228882882575)) (node (lf 1564833) (lf 9371909869724328706120) (lf 1564833) (lf 1564833)) (node (lf 1056849) (lf 6051225685288554807304) (lf 1056849) (lf 1056849)) (node (lf 3408153) (lf 1125990074983792676) (lf 3408153) (lf 3408153)))) (node (node (node (lf 92918464454789) (lf 3227987) (lf 92918464454789) (lf 92918464454789)) (node (lf 8560118005452542083208) (lf 6862972508620426952734) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 61028197523471) (lf 76974471397388) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826572574799) (lf 747674507313201164) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1187857) (lf 3277179) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 9150512894450206359592) (lf 31339638579237) (lf 31339638579237)) (node (lf 14832804051) (lf 141297579343898) (lf 14832804051) (lf 14832804051)) (node (lf 8523538487) (lf 1044913185855258638) (lf 8523538487) (lf 8523538487))) (node (node (lf 972878685320454280) (lf 5829855753602429288464) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8389107771) (lf 8855337975369133785142) (lf 8389107771) (lf 8389107771)) (node (lf 16846119067) (lf 1157562556476244038) (lf 16846119067) (lf 16846119067)) (node (lf 1056895) (lf 6125057707475405668378) (lf 1056895) (lf 1056895))) (node (node (lf 1319065) (lf 9372062965723380514840) (lf 1319065) (lf 1319065)) (node (lf 21743894600) (lf 9298276019115222040654) (lf 21743894600) (lf 21743894600)) (node (lf 9445732885817342951584) (lf 747672308289945608) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3178789) (lf 1044926379994791974) (lf 3178789) (lf 3178789)))) (node (node (node (lf 42332338626571) (lf 3514795) (lf 42332338626571) (lf 42332338626571)) (node (lf 11611185293) (lf 8043618172535514284062) (lf 11611185293) (lf 11611185293)) (node (lf 5436465229) (lf 1157509776159227918) (lf 5436465229) (lf 5436465229)) (node (lf 140203773452463) (lf 9002902897670079692812) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6493974569610265067656) (lf 783705503086960656) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4228309043) (lf 8043618180232095678508) (lf 4228309043) (lf 4228309043)) (node (lf 999917878962176198) (lf 1157516374705487908) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 9445854496202495295672) (lf 9003083042754686468110) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 102815008792731) (lf 8855148803294062952464) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091037) (lf 9372026953419035902006) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 630578716099051528) (lf 14832804045) (lf 14832804045)) (node (lf 3293443) (lf 945840589646479386) (lf 3293443) (lf 3293443))) (node (node (lf 1026919682362613892) (lf 6862945485923151052828) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 127008023109831) (lf 9372081016405773746266) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 9002902895471056437256) (lf 16040911047) (lf 16040911047)) (node (lf 3522861) (lf 9003083055948826001446) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 9463472261) (lf 3506497) (lf 9002956972751445442630) (lf 9463472261)) (node (lf 1384489) (lf 9150422815860589019164) (lf 1384489) (lf 1384489)) (node (lf 128107668906183) (lf 747686057956655112) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789159081) (lf 9224011624975863758860) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 918828892453707908) (lf 3375473) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 131403384938639) (lf 9371927861033094037534) (lf 131403384938639) (lf 131403384938639)) (node (lf 1728595) (lf 1125977980826238990) (lf 1728595) (lf 1728595)) (node (lf 137455330025682) (lf 1098956382188781582) (lf 137455330025682) (lf 137455330025682))) (node (node (lf 12147990661) (lf 963864884028997667) (lf 12147990661) (lf 12147990661)) (node (lf 3825541145) (lf 8855364992568851546158) (lf 3825541145) (lf 3825541145)) (node (lf 16711885013) (lf 945847192018108454) (lf 16711885013) (lf 16711885013)) (node (lf 140204578660539) (lf 91262820859926) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 14832345243) (lf 9150485859658302554128) (lf 14832345243) (lf 14832345243)) (node (lf 17114325151) (lf 9150666026733141884986) (lf 17114325151) (lf 17114325151)) (node (lf 14967038159) (lf 9002650693891923230728) (lf 14967038159) (lf 14967038159)) (node (lf 3293455) (lf 747687701452734500) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40134926016521) (lf 3457353) (lf 9224471046013926146158) (lf 40134926016521)) (node (lf 128104447402149) (lf 6420223629252828135454) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436448781) (lf 725157614727577612) (lf 5436448781) (lf 5436448781)) (node (lf 16980418733) (lf 8559982881516640485388) (lf 16980418733) (lf 16980418733))) (node (node (lf 96216999387271) (lf 3342711) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879686313) (lf 9150404808059149271080) (lf 11879686313) (lf 11879686313)) (node (lf 1089990970819895442) (lf 141303216979990) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 139104933028021) (lf 8781388847497343172622) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1252047979033067543) (lf 1080977167783411747) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 67624193450011) (lf 9150512901047276126260) (lf 67624193450011) (lf 67624193450011)) (node (lf 121510733439131) (lf 141303216980018) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513900345000124) (lf 1098987168514752534) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 122606218076303) (lf 6715371531134182948888) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548449) (lf 9372081006510169096264) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 7748326140072920563720) (lf 1827025) (lf 1827025)) (node (lf 3522841) (lf 9002902910864219226148) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110512261177481) (lf 3391829) (lf 110512261177481) (lf 110512261177481)) (node (lf 12483674284) (lf 8043564129339985739806) (lf 12483674284) (lf 12483674284)) (node (lf 12322920488879407095822) (lf 1157540562351046668) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 69826438324271) (lf 8781397853597086302220) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 26939175854089) (lf 3416479) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325524299813) (lf 9298113868637915480104) (lf 64325524299813) (lf 64325524299813)) (node (lf 1098999269854716114) (lf 1157540563290570778) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 205617130815542) (lf 7748524301755060109326) (lf 205617130815542) (lf 205617130815542))) (node (node (lf 50029859676187) (lf 6715317483540607893520) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094009373) (lf 8855364996966898057270) (lf 4094009373) (lf 4094009373)) (node (lf 8389369947) (lf 1098993766457311314) (lf 8389369947) (lf 8389369947)) (node (lf 2105599) (lf 8560027925209495666714) (lf 2105599) (lf 2105599))) (node (node (lf 417827) (lf 6420178592157042720796) (lf 417827) (lf 417827)) (node (lf 47834058006599) (lf 9372026969911710318676) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990885) (lf 8781397851398063046664) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 7748524314949199642662) (lf 3326245) (lf 3326245)))) (node (node (node (lf 42333143965709) (lf 3228003) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417357) (lf 9371783745845017919518) (lf 1417357) (lf 1417357)) (node (lf 5436448841) (lf 1157516373229092878) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262788341934) (lf 9002956940865608237068) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 7674638256168252833928) (lf 1116971880478433296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228309015) (lf 9298113870836938735660) (lf 4228309015) (lf 4228309015)) (node (lf 122060287959238) (lf 141298250432548) (lf 122060287959238) (lf 122060287959238)) (node (lf 69827377979451) (lf 747682203089190934) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 102815008776339) (lf 6420223621556246741008) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341791) (lf 8043681238323460374586) (lf 4228341791) (lf 4228341791)) (node (lf 14832738461) (lf 630578717978099720) (lf 14832738461) (lf 14832738461)) (node (lf 3416479) (lf 1125984577425653786) (lf 3416479) (lf 3416479))) (node (node (lf 10846928735012546469922) (lf 9297933718055750565916) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1035945575865450695) (lf 9372081032898448162936) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1908841) (lf 9002956938666584981512) (lf 1908841) (lf 1908841)) (node (lf 3195187) (lf 1044943972181000242) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 11074117765) (lf 3195205) (lf 9224416980828165046342) (lf 11074117765)) (node (lf 57727112241189) (lf 9371846795140289593372) (lf 57727112241189) (lf 57727112241189)) (node (lf 1044953874766045382) (lf 891801246032773128) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 8855486620552901755048) (lf 76969169567756) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 43431850270731) (lf 3482023) (lf 43431850270731) (lf 43431850270731)) (node (lf 3288719401) (lf 7379481348182792060968) (lf 3288719401) (lf 3288719401)) (node (lf 185823505580115) (lf 141298250317846) (lf 185823505580115) (lf 185823505580115)) (node (lf 66528305913909) (lf 693632411296284686) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 810733705035399300) (lf 900819985864507427) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12416639145) (lf 8855401021365870575662) (lf 12416639145) (lf 12416639145)) (node (lf 16711884953) (lf 1071947981584711718) (lf 16711884953) (lf 16711884953)) (node (lf 1144052860663316666) (lf 1071947978161569814) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 1302559) (lf 9372062961325334003728) (lf 1302559) (lf 1302559)) (node (lf 499769) (lf 8855365006862502707272) (lf 499769) (lf 499769)) (node (lf 14966972575) (lf 747672307484508168) (lf 14966972575) (lf 14966972575)) (node (lf 3490065) (lf 8781397866791225835556) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1188989886728896521) (lf 3457357) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 128105521160359) (lf 7527028273677414498334) (lf 128105521160359) (lf 128105521160359)) (node (lf 14027432077) (lf 725164211797442572) (lf 14027432077) (lf 14027432077)) (node (lf 138554573095084) (lf 6125057699778824273932) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 113810124955783) (lf 3449251) (lf 113810124955783) (lf 113810124955783)) (node (lf 16174686377) (lf 8855274917277769089064) (lf 16174686377) (lf 16174686377)) (node (lf 6241820755) (lf 141303619682326) (lf 6241820755) (lf 6241820755)) (node (lf 9298276040563618513076) (lf 7305658328797149446158) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10330573015638421454856) (lf 1080981565829988387) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 16845873339) (lf 9372026952319524274228) (lf 16845873339) (lf 16845873339)) (node (lf 138003676356819) (lf 141304022384690) (lf 138003676356819) (lf 138003676356819)) (node (lf 8523735135) (lf 1098993765584617494) (lf 8523735135) (lf 8523735135))) (node (node (lf 999903581619609742) (lf 7527091320773662916632) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 2105529) (lf 9150539936938691559502) (lf 2105529) (lf 2105529)) (node (lf 1810641) (lf 9224065665972369047560) (lf 1810641) (lf 1810641)) (node (lf 3391773) (lf 9002956954059747770404) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7379454317793297612932) (lf 3490139) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1417261) (lf 7896026205547059920926) (lf 1417261) (lf 1417261)) (node (lf 14027448463) (lf 1098955282677243916) (lf 14027448463) (lf 14027448463)) (node (lf 13503521126143666798638) (lf 945832893065084940) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 44533509398537) (lf 3539325) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702591025317) (lf 9298239969427482083368) (lf 134702591025317) (lf 134702591025317)) (node (lf 52232641470487) (lf 1157555956453589018) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121131065) (lf 9224263827654508593166) (lf 8121131065) (lf 8121131065))) (node (node (lf 32437673615371) (lf 6198817656675055681552) (lf 32437673615371) (lf 32437673615371)) (node (lf 12685107373) (lf 9371900852629469298742) (lf 12685107373) (lf 12685107373)) (node (lf 6241820701) (lf 1157555961688080488) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 747682203894595610) (lf 3162371) (lf 3162371))) (node (node (lf 1315075283132653602) (lf 7600770212876601507868) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 179226167279687) (lf 9371927891819419615318) (lf 179226167279687) (lf 179226167279687)) (node (lf 16443580645) (lf 945830694041829384) (lf 16443580645) (lf 16443580645)) (node (lf 3260711) (lf 9224263840848648126502) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9887797121271134789642) (lf 3178857) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 61026049777679) (lf 9371846796239801221150) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436416017) (lf 1157533965415399438) (lf 5436416017) (lf 5436416017)) (node (lf 1974385) (lf 9224416948942327840780) (lf 1974385) (lf 1974385))) (node (node (lf 10537345171) (lf 1143997876691820568) (lf 10537345171) (lf 10537345171)) (node (lf 104465954168998) (lf 7822230230848925761582) (lf 104465954168998) (lf 104465954168998)) (node (lf 8120901719) (lf 1157540563961659428) (lf 8120901719) (lf 8120901719)) (node (lf 69827243630683) (lf 1044919782924828694) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 981871590655615122) (lf 9371702673355143708688) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228243487) (lf 7896134307331279798330) (lf 4228243487) (lf 4228243487)) (node (lf 6376087631) (lf 8781280757807751200776) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 9002902905366661087258) (lf 3547567) (lf 3547567))) (node (node (lf 100617059377319) (lf 8043591149838238384156) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575865442438) (lf 141302814277665) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 66527500509225) (lf 9003083039456151584776) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375413) (lf 1044950569250865202) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 13355786375) (lf 3342661) (lf 8781695129655400267858) (lf 13355786375)) (node (lf 26940786647049) (lf 8043744272225569259548) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769480) (lf 1044923633363648520) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 8255299691) (lf 1071933684510277644) (lf 8255299691) (lf 8255299691))) (node (node (lf 25840603750411) (lf 3277173) (lf 25840603750411) (lf 25840603750411)) (node (lf 7583703085) (lf 9150368779262130241576) (lf 7583703085) (lf 7583703085)) (node (lf 133605361361107) (lf 17247387670) (lf 133605361361107) (lf 133605361361107)) (node (lf 1675405039931916340) (lf 8781343811501069385742) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 954862087519223940) (lf 1116992771199516707) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 12416622745) (lf 9372026949020989390894) (lf 12416622745) (lf 12416622745)) (node (lf 67626206978075) (lf 1125991177113255974) (lf 67626206978075) (lf 67626206978075)) (node (lf 14020102025499227619420) (lf 115454224252950) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 34636696870927) (lf 6862891440528599253016) (lf 34636696870927) (lf 34636696870927)) (node (lf 96718788214909369626001440) (lf 9371900862525073948744) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761945) (lf 1044909887320145928) (lf 761945) (lf 761945)) (node (lf 3277079) (lf 945846087204618276) (lf 3277079) (lf 3277079)))) (node (node (node (lf 110510650499207) (lf 3440975) (lf 110510650499207) (lf 110510650499207)) (node (lf 128105521160329) (lf 9297915704756752678942) (lf 128105521160329) (lf 128105521160329)) (node (lf 14027432077) (lf 747686058225090572) (lf 14027432077) (lf 14027432077)) (node (lf 1957999) (lf 8560027917512914272268) (lf 1957999) (lf 1957999))) (node (node (lf 927828394321764486) (lf 3187075) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1378131176279400482) (lf 7896107275837910876200) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 12544308438262711230546) (lf 1157515274522755098) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9298276040562678857908) (lf 9002758783581515202574) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12416393353) (lf 1144046255204073507) (lf 12416393353) (lf 12416393353)) (node (lf 1126004373065261210) (lf 8043618185729653817398) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003676356763) (lf 1157552660871446598) (lf 138003676356763) (lf 138003676356763)) (node (lf 1153061709118423230) (lf 1126027458379579414) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 270361) (lf 8043618169236979400728) (lf 270361) (lf 270361)) (node (lf 9445588753034933305504) (lf 9298122896727891165262) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105561) (lf 7748371176069194350600) (lf 2105561) (lf 2105561)) (node (lf 3522845) (lf 9224416962136467374116) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1812045835) (lf 3408225) (lf 1812045835) (lf 1812045835)) (node (lf 11879686309) (lf 7379535385880762466334) (lf 11879686309) (lf 11879686309)) (node (lf 16040845519) (lf 1157562552583929868) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735759) (lf 1125976880844259340) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 82209907429036952849072136) (lf 3506559) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16443154597) (lf 9372080988917983051816) (lf 16443154597) (lf 16443154597)) (node (lf 6376054855) (lf 1157559254988521498) (lf 6376054855) (lf 6376054855)) (node (lf 1153058410180968664) (lf 9224317870850037137422) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 10404224882845128286218) (lf 7379409277394614468624) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12685058205) (lf 9371909859828724056118) (lf 12685058205) (lf 12685058205)) (node (lf 14832853205) (lf 1157562559160598638) (lf 14832853205) (lf 14832853205)) (node (lf 3227907) (lf 8781397861293667696666) (lf 3227907) (lf 3227907))) (node (node (lf 95119098552453) (lf 8855148809891132719132) (lf 95119098552453) (lf 95119098552453)) (node (lf 113812943986823) (lf 9372062999808240975958) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443547813) (lf 1125974681821003784) (lf 16443547813) (lf 16443547813)) (node (lf 3457321) (lf 9224317884044176670758) (lf 3457321) (lf 3457321)))) (node (node (node (lf 95118293049477) (lf 3342697) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702671) (lf 8855364983772758523934) (lf 11879702671) (lf 11879702671)) (node (lf 16174948559) (lf 1157552657113350158) (lf 16174948559) (lf 16174948559)) (node (lf 13577380161131920359472) (lf 693632409685639182) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 14295474323) (lf 819741997224189982) (lf 14295474323) (lf 14295474323)) (node (lf 12752183462) (lf 9371765740242601426990) (lf 12752183462) (lf 12752183462)) (node (lf 8120901705) (lf 1098968479837356068) (lf 8120901705) (lf 8120901705)) (node (lf 13946306041455445884986) (lf 747687700647411734) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 1286173) (lf 7379517363785671557136) (lf 1286173) (lf 1286173)) (node (lf 12819325103) (lf 9298113878533520130106) (lf 12819325103) (lf 12819325103)) (node (lf 8523604055) (lf 5682236760618164142088) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 9002956948562189631514) (lf 3293449) (lf 3293449))) (node (node (lf 127004935774343) (lf 8043600157037493141532) (lf 127004935774343) (lf 127004935774343)) (node (lf 7047028807) (lf 725156514947497992) (lf 7047028807) (lf 7047028807)) (node (lf 1621361843598065704) (lf 6051171644292049518604) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3391803) (lf 1071984262045827122) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 1204357) (lf 3408193) (lf 1126034055449444402) (lf 1204357)) (node (lf 1035923583082487942) (lf 7600896313666168111132) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 7047028745) (lf 141296371154952) (lf 7047028745) (lf 7047028745)) (node (lf 128108474212521) (lf 8559928838321111941132) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 918820095555379332) (lf 3285391) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819226767) (lf 8855419026968287068190) (lf 12819226767) (lf 12819226767)) (node (lf 16174948553) (lf 1157559254183215118) (lf 16174948553) (lf 16174948553)) (node (lf 16846332147) (lf 945833992576483342) (lf 16846332147) (lf 16846332147))) (node (node (lf 12147957893) (lf 1134993975837745182) (lf 12147957893) (lf 12147957893)) (node (lf 3825639465) (lf 9150485876150976970798) (lf 3825639465) (lf 3825639465)) (node (lf 16711885015) (lf 141298384650278) (lf 16711885015) (lf 16711885015)) (node (lf 139105067229371) (lf 1071946878649925654) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 10478164998020239958028) (lf 7896044212248988041232) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 17114325175) (lf 9150566947541339553850) (lf 17114325175) (lf 17114325175)) (node (lf 14967070927) (lf 7748272096877392019464) (lf 14967070927) (lf 14967070927)) (node (lf 3162383) (lf 9003083049351756234778) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122313) (lf 3293511) (lf 9224471030620763357266) (lf 1122313)) (node (lf 89464347826477860678565896) (lf 9372026939125384740892) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1786060) (lf 1157559253780561928) (lf 1786060) (lf 1786060)) (node (lf 16980517037) (lf 693631311784656908) (lf 16980517037) (lf 16980517037))) (node (node (lf 9961593105863934074890) (lf 3252619) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 11879702697) (lf 7896026211044618059816) (lf 11879702697) (lf 11879702697)) (node (lf 1089990970954121427) (lf 127554154201110) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104664576181) (lf 7305649321597894688782) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 47832447049751) (lf 1144024264971190307) (lf 47832447049751) (lf 47832447049751)) (node (lf 1531963) (lf 9371846808334429126708) (lf 1531963) (lf 1531963)) (node (lf 12765696389844770185242) (lf 141301337702450) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 16980599029) (lf 945864778902454294) (lf 16980599029) (lf 16980599029))) (node (node (lf 86441664369572614550798350) (lf 6862900447727854010392) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 2105535) (lf 9298239987019668127816) (lf 2105535) (lf 2105535)) (node (lf 663585) (lf 6125012661583527231496) (lf 663585) (lf 663585)) (node (lf 3424537) (lf 7748524313849688014884) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110512261111941) (lf 3277139) (lf 110512261111941) (lf 110512261111941)) (node (lf 8560118009301034123400) (lf 7379481342685233922078) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 61029271330831) (lf 141296639819788) (lf 61029271330831) (lf 61029271330831)) (node (lf 69826572574767) (lf 7305658327697637818380) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9346855575561) (lf 3309947) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538661834789) (lf 9371873823335123632168) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443416787) (lf 891801247240732698) (lf 16443416787) (lf 16443416787)) (node (lf 205617131094102) (lf 1071934784022134798) (lf 205617131094102) (lf 205617131094102))) (node (node (lf 1269787) (lf 7895891089861657165840) (lf 1269787) (lf 1269787)) (node (lf 4094074925) (lf 9150485880549023481910) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956933029675162) (lf 1157552661676752978) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056893) (lf 738675004639838234) (lf 1056893) (lf 1056893))) (node (node (lf 1319057) (lf 9372080980121890029592) (lf 1319057) (lf 1319057)) (node (lf 21743960136) (lf 9372062995410194464846) (lf 21743960136) (lf 21743960136)) (node (lf 876579) (lf 7305658325498614562824) (lf 876579) (lf 876579)) (node (lf 3195173) (lf 1071947978161668134) (lf 3195173) (lf 3195173)))) (node (node (node (lf 42333143932939) (lf 3539297) (lf 42333143932939) (lf 42333143932939)) (node (lf 1417381) (lf 8855274911780210950174) (lf 1417381) (lf 1417381)) (node (lf 5436465225) (lf 738678859104550926) (lf 5436465225) (lf 5436465225)) (node (lf 131407143362735) (lf 9224263826554996965388) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 7674566190327676371080) (lf 819734300642795536) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 30239992635415) (lf 7896107278036934131756) (lf 30239992635415) (lf 30239992635415)) (node (lf 999917878962176198) (lf 90163309215777) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 2056315) (lf 9224443971639603740686) (lf 2056315) (lf 2056315))) (node (node (lf 120407194837147) (lf 9150296708473952649232) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564735) (lf 9298276005921082507318) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 5682227753418909384712) (lf 16980353237) (lf 16980353237)) (node (lf 3318163) (lf 1044919782925025306) (lf 3318163) (lf 3318163))) (node (node (lf 1026919682631049348) (lf 8043537106642709839900) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 118211393151111) (lf 9298276037806919712880) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911015) (lf 9224263824355973709832) (lf 16040911015) (lf 16040911015)) (node (lf 3440943) (lf 9224443984833743274022) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1122437) (lf 3522881) (lf 9224317901636362715206) (lf 1122437)) (node (lf 26940786663461) (lf 9297996768450533867548) (lf 26940786663461) (lf 26940786663461)) (node (lf 119310502125705) (lf 1157516372826439688) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835670185) (lf 693631310174011404) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1171471) (lf 3408241) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 9372026940224896368670) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 50033618231379) (lf 1157562552718147598) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 1125977980355657742) (lf 2007157) (lf 2007157))) (node (node (lf 14295474309) (lf 927837185984806947) (lf 14295474309) (lf 14295474309)) (node (lf 8120639529) (lf 9150512897748741242926) (lf 8120639529) (lf 8120639529)) (node (lf 14564368537) (lf 1157540564095877158) (lf 14564368537) (lf 14564368537)) (node (lf 138005018534075) (lf 891803990382395414) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 12684861581) (lf 9371846788543219826704) (lf 12684861581) (lf 12684861581)) (node (lf 516157) (lf 9372026955618059157562) (lf 516157) (lf 516157)) (node (lf 17114587351) (lf 9224011622776840503304) (lf 17114587351) (lf 17114587351)) (node (lf 3408145) (lf 7305658340891777351716) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40134926082057) (lf 3490121) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318121824393) (lf 6715371534432717832222) (lf 97318121824393) (lf 97318121824393)) (node (lf 6241755149) (lf 1157503178955145228) (lf 6241755149) (lf 6241755149)) (node (lf 15369609389) (lf 8781343810401557757964) (lf 15369609389) (lf 15369609389))) (node (node (lf 113809185431687) (lf 3375481) (lf 113809185431687) (lf 113809185431687)) (node (lf 11879686289) (lf 9371765736944066543656) (lf 11879686289) (lf 11879686289)) (node (lf 1089990970954113170) (lf 134148203487254) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 136905641074869) (lf 9002749776382260445198) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1252047979033116695) (lf 1117005965339246627) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 67623924949019) (lf 9298086853637220974644) (lf 67623924949019) (lf 67623924949019)) (node (lf 16846135515) (lf 134151224066098) (lf 16846135515) (lf 16846135515)) (node (lf 2089087) (lf 1126008766681628694) (lf 2089087) (lf 2089087))) (node (node (lf 999887088878043278) (lf 7379454317788934766616) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 2105533) (lf 9372026965513663807564) (lf 2105533) (lf 2105533)) (node (lf 2105567) (lf 8559982879317617229832) (lf 2105567) (lf 2105567)) (node (lf 3195163) (lf 9224263839749136498724) (lf 3195163) (lf 3195163)))) (node (node (node (lf 110512261243017) (lf 3359067) (lf 110512261243017) (lf 110512261243017)) (node (lf 1425580) (lf 8855220868584682405918) (lf 1425580) (lf 1425580)) (node (lf 100949364644900102929432590) (lf 1044923633632083980) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 61030076637231) (lf 9002758782482003574796) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 44531361898505) (lf 3441021) (lf 44531361898505) (lf 44531361898505)) (node (lf 11363716799950966136882) (lf 8855401018067335692328) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1761367) (lf 1044923634571608090) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 8560181040999756775438) (lf 2039929) (lf 2039929))) (node (node (lf 32437539397643) (lf 6862891436130552741904) (lf 32437539397643) (lf 32437539397643)) (node (lf 8389107757) (lf 9150512902146787754038) (lf 8389107757) (lf 8389107757)) (node (lf 6241869853) (lf 1157559258746617938) (lf 6241869853) (lf 6241869853)) (node (lf 2105597) (lf 8781388854094412939290) (lf 2105597) (lf 2105597))) (node (node (lf 1351717) (lf 6715326497336932417564) (lf 1351717) (lf 1351717)) (node (lf 1468220762757857351) (lf 9372062998708729348180) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1990887) (lf 9002758780282980319240) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 8560181054193896308774) (lf 3162407) (lf 3162407)))) (node (node (node (lf 42334217707533) (lf 3260771) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611185293) (lf 7600959365160463040542) (lf 11611185293) (lf 11611185293)) (node (lf 7583965261) (lf 88520215904270) (lf 7583965261) (lf 7583965261)) (node (lf 1080995317645164718) (lf 9224317869750525509644) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1269907) (lf 1143993478645309456) (lf 1269907) (lf 1269907)) (node (lf 3691307031) (lf 9372026947921477763116) (lf 3691307031) (lf 3691307031)) (node (lf 122060220809414) (lf 891802896977936420) (lf 122060220809414) (lf 122060220809414)) (node (lf 68727732002907) (lf 84665750994966) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 120407194820755) (lf 6715371526736136437776) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341883) (lf 8855337977568157040698) (lf 8523341883) (lf 8523341883)) (node (lf 16980353181) (lf 7305541231908302716936) (lf 16980353181) (lf 16980353181)) (node (lf 3449251) (lf 7748524308352129875994) (lf 3449251) (lf 3449251))) (node (node (lf 1324083581899038754) (lf 6862972507520915324956) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 963883583378350214) (lf 88520082333708) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 66528037642313) (lf 9224317867551502254088) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277107) (lf 1071965570347876402) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1351813) (lf 3227973) (lf 9003083073541012045894) (lf 1351813)) (node (lf 57727649128487) (lf 8043699236229295472668) (lf 57727649128487) (lf 57727649128487)) (node (lf 972891882211819656) (lf 1157533965012746248) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 9150634525732254580904) (lf 891789696731103244) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 25840603766799) (lf 3506545) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719377) (lf 7822203205952626606120) (lf 3288719377) (lf 3288719377)) (node (lf 185823505596499) (lf 91270269943830) (lf 185823505596499) (lf 185823505596499)) (node (lf 68727329169461) (lf 7305604285601620901902) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954848893111255172) (lf 927841584031383587) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 12416639129) (lf 9150548926545760272430) (lf 12416639129) (lf 12416639129)) (node (lf 9150562459341049888920) (lf 1157555957258895398) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1135045111048782010) (lf 1098969576328445974) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 17044242358287) (lf 9372080975723843518480) (lf 17044242358287) (lf 17044242358287)) (node (lf 499761) (lf 9150512912042392404040) (lf 499761) (lf 499761)) (node (lf 17114587295) (lf 74770146312200) (lf 17114587295) (lf 17114587295)) (node (lf 3522833) (lf 9002758795676143108132) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1188989886728962057) (lf 3490125) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 128104447402121) (lf 7600815249972386922526) (lf 128104447402121) (lf 128104447402121)) (node (lf 1810637) (lf 1157509776025010188) (lf 1810637) (lf 1810637)) (node (lf 131956697825452) (lf 738667308058443788) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 113811198697607) (lf 3473785) (lf 113811198697607) (lf 113811198697607)) (node (lf 16174686353) (lf 9150422822457658785832) (lf 16174686353) (lf 16174686353)) (node (lf 7852433491) (lf 137449758998550) (lf 7852433491) (lf 7852433491)) (node (lf 9298276040563618382004) (lf 7748380186566983991310) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10330573028833030774806) (lf 1117010363385823267) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12819325083) (lf 9372062981116543303732) (lf 12819325083) (lf 12819325083)) (node (lf 122610245066907) (lf 945864784204152902) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523735103) (lf 1126015363751493654) (lf 8523735103) (lf 8523735103))) (node (node (lf 1318945) (lf 7896026202248525037592) (lf 1318945) (lf 1318945)) (node (lf 1450145) (lf 9298113889528636407886) (lf 1450145) (lf 1450145)) (node (lf 2105565) (lf 6125057697579801018376) (lf 2105565) (lf 2105565)) (node (lf 3440925) (lf 9224317882944665042980) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7379454317793767399558) (lf 3539291) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11068316686594672459788) (lf 8043600158137004769310) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14966972615) (lf 1098966829160628236) (lf 14966972615) (lf 14966972615)) (node (lf 13503584176538449985582) (lf 1044912086343630860) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 82208726765350394861289480) (lf 3359103) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16443187381) (lf 9372026945722454507560) (lf 16443187381) (lf 16443187381)) (node (lf 5839151175) (lf 1098962979258638362) (lf 5839151175) (lf 5839151175)) (node (lf 8121032793) (lf 8560235084195285319694) (lf 8121032793) (lf 8121032793))) (node (node (lf 50029859659787) (lf 6641539514444890226704) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685107357) (lf 8855401025763917086774) (lf 12685107357) (lf 12685107357)) (node (lf 8389369933) (lf 1157559260223012968) (lf 8389369933) (lf 8389369933)) (node (lf 3187075) (lf 7305658335394219212826) (lf 3187075) (lf 3187075))) (node (node (lf 1315079681179164706) (lf 7822131141761518780444) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 179226167328839) (lf 9150666042126304673878) (lf 179226167328839) (lf 179226167328839)) (node (lf 15638241445) (lf 1044909887320375304) (lf 15638241445) (lf 15638241445)) (node (lf 3309863) (lf 8560235097389424853030) (lf 3309863) (lf 3309863)))) (node (node (node (lf 95118293082253) (lf 3211625) (lf 95118293082253) (lf 95118293082253)) (node (lf 11142328850567662002190) (lf 8043699237328807100446) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 7583965201) (lf 945844441963970574) (lf 7583965201) (lf 7583965201)) (node (lf 62129856913489) (lf 9003083041655174840332) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12147957907) (lf 1144000075715076124) (lf 12147957907) (lf 12147957907)) (node (lf 12752191671) (lf 7600878309163263246382) (lf 12752191671) (lf 12752191671)) (node (lf 5973401625) (lf 1044925284308811812) (lf 5973401625) (lf 5973401625)) (node (lf 69827243630651) (lf 1071941381091704854) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 981886983952629915) (lf 7895990169053459496976) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341871) (lf 8043708259921224646714) (lf 8523341871) (lf 8523341871)) (node (lf 8523604059) (lf 9002641686692668473352) (lf 8523604059) (lf 8523604059)) (node (lf 3383707) (lf 9224263834251578359834) (lf 3383707) (lf 3383707))) (node (node (lf 96218610196615) (lf 9150395794262824747036) (lf 96218610196615) (lf 96218610196615)) (node (lf 1646665) (lf 141303619682337) (lf 1646665) (lf 1646665)) (node (lf 1621361844068098120) (lf 9224443968341068857352) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3391797) (lf 1071972167417741362) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 11208351879) (lf 3162439) (lf 9003056058540317540434) (lf 11208351879)) (node (lf 57727649128485) (lf 8855419025868775440412) (lf 57727649128485) (lf 57727649128485)) (node (lf 1044953874766045320) (lf 1157552656710696968) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 199019792810091) (lf 1098955282677153804) (lf 199019792810091) (lf 199019792810091))) (node (node (lf 43432789794827) (lf 3309941) (lf 43432789794827) (lf 43432789794827)) (node (lf 3288670225) (lf 7822230227550390878248) (lf 3288670225) (lf 3288670225)) (node (lf 120410819158163) (lf 108862456250390) (lf 120410819158163) (lf 120410819158163)) (node (lf 1675407238955171892) (lf 9002704740385986658318) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 954862087519273092) (lf 1144014369366392867) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 16711622837) (lf 9372062977818008420398) (lf 16711622837) (lf 16711622837)) (node (lf 52232909905947) (lf 1157562554328760358) (lf 52232909905947) (lf 52232909905947)) (node (lf 14020102025499227619388) (lf 127550328553494) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 52228882915343) (lf 7895909108658213191704) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564861) (lf 8855401035659521736776) (lf 1564861) (lf 1564861)) (node (lf 761937) (lf 1071931485487022088) (lf 761937) (lf 761937)) (node (lf 3293463) (lf 1044925280483164196) (lf 3293463) (lf 3293463)))) (node (node (node (lf 92919001325703) (lf 3457359) (lf 92919001325703) (lf 92919001325703)) (node (lf 6789194545579406164104) (lf 9371702681051725103134) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 14832738445) (lf 1157516373094875148) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574827) (lf 8781388846397831544844) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 927837190414786694) (lf 3195259) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1378133375302656034) (lf 9371846801737359360040) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 134704738771155) (lf 747686059164614682) (lf 134704738771155) (lf 134704738771155)) (node (lf 8523817047) (lf 9224119712466432475150) (lf 8523817047) (lf 8523817047))) (node (node (lf 14563877001) (lf 1144050653250650147) (lf 14563877001) (lf 14563877001)) (node (lf 4094124085) (lf 9150422830154240180278) (lf 4094124085) (lf 4094124085)) (node (lf 16846119123) (lf 1157555959406379078) (lf 16846119123) (lf 16846119123)) (node (lf 9445881521099197104318) (lf 1099009158747635734) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 270353) (lf 9371846792941266337816) (lf 270353) (lf 270353)) (node (lf 5704884297) (lf 9371909873022863589454) (lf 5704884297) (lf 5704884297)) (node (lf 1777825) (lf 8560027915313891016712) (lf 1777825) (lf 1777825)) (node (lf 3359007) (lf 9224443983734231646244) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1812062219) (lf 3440993) (lf 1812062219) (lf 1812062219)) (node (lf 11879686285) (lf 7527109338470707314718) (lf 11879686285) (lf 11879686285)) (node (lf 14966972559) (lf 88520215674894) (lf 14966972559) (lf 14966972559)) (node (lf 140203907735727) (lf 7748524300655548481548) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 82209907429036952849055752) (lf 3539327) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1098981675520925860) (lf 7822230229749414133804) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5839052823) (lf 1125988427864424474) (lf 5839052823) (lf 5839052823)) (node (lf 1153058410180968632) (lf 8781695092272004923406) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10404368998033204142090) (lf 7526983229984559317008) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 16980091061) (lf 9298140897932261146678) (lf 16980091061) (lf 16980091061)) (node (lf 14832853197) (lf 1126034058066739316) (lf 14832853197) (lf 14832853197)) (node (lf 3252619) (lf 9002758790178584969242) (lf 3252619) (lf 3252619))) (node (node (lf 125906229502117) (lf 9150296715071022415900) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023060679) (lf 9372081014206750490710) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 7748524298456525225992) (lf 16040927463) (lf 16040927463)) (node (lf 3391789) (lf 8781695105466144456742) (lf 3391789) (lf 3391789)))) (node (node (node (lf 112710479093893) (lf 3359083) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040468655) (lf 9371873817837565493278) (lf 16040468655) (lf 16040468655)) (node (lf 14027448465) (lf 1157555955648282638) (lf 14027448465) (lf 14027448465)) (node (lf 16175194345) (lf 738668406630432782) (lf 16175194345) (lf 16175194345))) (node (node (lf 14295670931) (lf 900806791724818462) (lf 14295670931) (lf 14295670931)) (node (lf 1515577) (lf 8043618181331607306286) (lf 1515577) (lf 1515577)) (node (lf 5973286937) (lf 1157559255659610148) (lf 5973286937) (lf 5973286937)) (node (lf 13946306041455445753914) (lf 90163309215766) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 33537051025421) (lf 7527091316375616405520) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325087) (lf 8043744288718243676218) (lf 12819325087) (lf 12819325087)) (node (lf 6376054815) (lf 6051171642093026263048) (lf 6376054815) (lf 6376054815)) (node (lf 3326217) (lf 9224317877447106904090) (lf 3326217) (lf 3326217))) (node (node (lf 100617059360903) (lf 8855256896282189807644) (lf 100617059360903) (lf 100617059360903)) (node (lf 4899528713) (lf 1157502079175065608) (lf 4899528713) (lf 4899528713)) (node (lf 136905372803303) (lf 6124958620587021942796) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506491) (lf 1099005860212703282) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p44463 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc3c4c8c10f111d6e54f87530e9e1d343ad90a496a3072c835475b953e1d4c3a7874d0eb62d42839c1cb05d241ae8358b52988f072c3a987510c22184c1fb820d07a607bc41388590fad1d6e2208c4703d20e9c1da82f5153e146429f84590eb641ca85ac5df0c211d6e0e587530ea21d3c3a682e9216a1d6c3f682c1064e1c4c2e7866d04e207cc3eb8767104e0f5c1e984d707ee18441fe8d46a16b072c3a987510fa220840f883d707a6083426b83f72162186c6a350739a720ba485a81cb0e9e1d3419387130d0e094c6a1827120e607cc3b187d4a16b0ba40e5907f2167136c65050b18ea61d442f985f516c542be2f985f517ad311e3a7874d188e349c856c68b212b14fc3884c47953e42b46238519212942b63a9874f0e9a429633586710b9e4264389509588821164691908989ae421e1eb9085892e419e41088c11085311e54f87530e9e1d345a8c7150e22173c84c866c953f072c3a9874f0e9a2a7c38a87110b9a173c343868b16a234c46938cc5096e18cc31a842b04da311c02e904987922df640987570eab1d540014b51864e2df419381cb0ea61d443a786330c6a410c215825520ce2d4467f87eb0eae1f140ea820d0c264122833d08516a6204c45e87ea96fb072c3a9874f1a9e2d4c3f587570f8a18d4821825519ea0b240ec4b538396419a5a8c1cb20ce34c2566c4db19592b2e6a58d5b0ea21d342de85b7099a12dc2498b530d7e2d5254fc53f16a22a7c5be47cd8ed61f3254fc5d91a4e07a43a8874f0b7a16dc1dc83b5075e133469884b70bb6174c67682df1a56090410a8a9f159a1a4c5654b7d96fa2d4429f85190ea61d3c2e886871a4e34c425b849510821d5c4098633210710ac1e45079a08e21025becb510a7e14646938b7d1a6241e424b88410eae204c2e59086a0f3349c26d8c9ca0871d4c3a7908896fb14fc3a785cf074e2d4466285cb03d2072c3a883b90d661ad416182dd022603fc676800b16fa0a3c638824f00be0954609c003208607625becced1a4e07a42e085bd0b5e0ee41da8021003232742738d231826105c11f84d907fe084c55e4b518a7e14640e5874f0e9a41e42e585cf0e260c9c5be90a516a2353c84a85cb0b9e1d3c3a886b505861acc0f481cb0ea616f42d783b5074e0aec3f587ed0eae1d6c40987d11042229417a90ad2106133c2728d470d9a1b2c1f283df169a07b42f885f516892d363288647169942b683d8c79096207a41da83a705ea420c2f5802108b610941f7842b07ee0f025a8c5cf0b96072c3a8874f215a125c24a84b10d660ba416087ed0fde1d6c3b187d110de41ec64381e903961d4c3a683b5074e0bd426b8d4308b6423c35f8b6516a219042e4507b839641ea856c5cf0b96072c3a8874f10921d9c3f882c1057e0b9c16186b5196942963a8874f1a96356c35986b509620b0c8524b7d8a322df2855c2e92153135c83f4b7d864e2df425b85cb092a21043ab8813210d429e2f78d54a14b0afc851d07d0929428642c8848a13b42742e4509f8b92125484ec86f2137221c4235099849618d284bc01703cd2df65be8d4aa12b0b9c652508984ce18d25bec1e903961d4c3a883b5074e0bd417482c10fda1fbc3ad87630fa22084452886f2106351c36886c916fa2d8a841c5cb03961d4c3a8874d0bc234e40f881f3041a186c1fb83d30c9219445b250798a7e07a40e587530ea21d3c3a683b5074e41e42e686870e1e0bd48418d4b1a9e0ba48448d392126423c3688d470c22184c1fb820d03e21f443eb875b0ece1fb441382bd07aa1a4c35f8b6aa1271d4c3a79091884218ca844cd4b03d20e9c1dc908908b60a3c129508985d207a41d383b505ea072c3a9875121120fdc84786d11a8e184c10681f10f9e1f4445e875b10261fb41e386950579423e3a987510e9a2da45b18645169d42262de85af09d20fb2841c1e9074e0ed417a85cd0a321d4c3a782e92106356c319842b084242243a9874d0b7a16bc2728d4309ae2d5c5ae908d8c8a2d2a844c1e907720e9c844849710821d5c1298813051e0f14010908b87ee0fc2844c4db1969420e17481e9074e0ed417a9082a10f1d4c3a786330856421625b83c8a107072c28c90730ec61f54129827103e541ce3a8874f0fde211c15e9073092942062e487d1118221aa5bec63f0b912dee3a8874f16f61a4c5be50798a7e14643a7874d0e260c9c83c85d0a0ff125c160907d909221643f8507b84ea07ca83cc1e903960ed41d382f305d241e416087ed0fe21d6c3b387d1109241ec24a849709b6176425b8cb4a0f7072c3a9874d1a9607cc326864316c941e60e59056a0ef08540f8507583960ba482bc5c920ae0b02839c6950d2e2d9a838c5cb0ea61d442e085bd0bc2105c30d506f802e002a836c1cb057641ae0f99069a0761fb2833c2e90581419643785c8a0c71fac830c8bd0f89417e82e90570b91417616482be8f0322f43c0505b8ea61d3c31950598ea21d3c26386b2a0af21bc82ac8870fdd414e453875ca0a300f4075504f81c2006405f4b1f8d8a2c7a826c6c3178d412e010800aa09333fc10a8d56a08f22f440950458006410e3e288bd0ea9410600c800aa07f2304410475f8ebe40f643685c8a07723043e850398ea61d34142866ca06f072c0f95035899e1242819c1cd057540c60e682bca05f0ee41da81f50481) (q (ReplayFast.packedGroup 6 0xa408589ba8fbb17041dd83b922a5169e3a98751183e41c430942278e9a1d4c5b282a10ea22da4187832b0e86009c11387db0fba1dbc3b888910f5219f42d3847308ee04ec5a48985009626ea8aac7430e9e1d345b5875116d20cac2468273155e0c3c881914f16aa1d4c5b282a10b8216f42d084f509fa19f45ae8b491122126c3b785d10fb60f7c1138027082d22de3a6875316ca0a843a88b69061e1d3c319863506561d0c2e083bb077222cc45b876f0ee222443ee867d044e11dc013898522a701ec07651038d2213e42a986d9097a440c458514f84e61d4c3a78633085618d412a832b0e9a247c3a88b6916d62d548a784c71aae1a4c89cd1390791453e3a6875116d210ac48f874f16d61d4c30985e30bbe186c2e783f7229e0b0c34986b51a36356c8958d6122a318748a2514f8e9a247c1e09139903a1f340ec427384e644d63449058a1bb1f2c57ec859103509ce3a690dd0ea61d3c31a83b5229e1d343a88b69169213f43a98b6508e61d3c319863506562dac3a183b9074e1a4c1a5830b1aae1b6430885e30bbe22c44598d1b1ab61db43b788cb11221c9433e855b04e60a8c5008afd130a020c14780ad226943763a9874f0c6a1d343a88b6916d60ed486e90f516461a4c3a9874f0c6a0ee41da904304da44d462c80432272007c11f514fa1ea2c8a86ec5c10b7a1a242e886050d5210525a1d04304910cae195874d0ea62d943a88b690bde2d242f88aaf0bda17042de841f0086011c86e432b86561d343a98b650ea22da42f78b490be22abc2f6874f16d61d0c2e085bd0b6e0ed41d78b430bb6133420f82df16aa009c0278b230d2213e42a989bb06960c2c5fb872511aa04ec8a6c7750f592d0e195874d0ea62d943a88b690be22abc3a783b50c6a18cc87a874d0ea22da43a98b650bde2d242f88aaf0bda17042de85b7099a107c023804f023e046c041914086571d343a98b650ea22da42f78b490be22abc2f6874f0b8216f42ec86350c6610ac20a832b0d531d443a783b9076a174435a85e903b60902195c74d0ea22da43a98b650bde2d242f88aaf0b8217b42de841f009e26ec2808311009a261423b82a3037e009c347874f16d61d0c2db83bb075e45343548b23069604ec3d287a70eda1dbc3fb88cb0f22202416787250e3e037c1ce855b0a9a01841958a0116c22d0c0b58192a29b1d343a88b690a020c443a98b6508ee06fc34785ef0e9e2dac3a18b550aa604ec3d287a70eda1dbc426885f097a16a41e284d30d9a204c45e88a2a297011c005514985ba1ad28a3c41f04922d240178aaea28b0f148a1c5c9102644ee45e8868a26b44d489d8d430e9a17042de800b001e309c20b83ff169144ee078913aa28316dc1dd83af228544d63a685b707760ebc89a91411402450e0778192a2831d342d783bb074e45045a180ef19ba052c0d88a5aa2831d342d783bb074e03bc66e9137196a06c468d8a5b0bd2065c1058283190d44d60058c59077617041dc800f01da44e422d80bf050644d289fc185227b1eec3b988d30e4944ee65a8d4f0e9a16f42d78d4309ce13645ae5139990e1d342e083bb0772309c07580c7130944de1d783a70eb60cf289ac0171a361d341dc83b519fe003c613823f04262aba895c68b225544ce10a8ad6a263125c0018847110e1d82897c5e507e91de645e8778a25b043c0ba512b8e9e1d3438885430eb544a63ec8a9f953e0f52893c2e716a144963a685930b89448e30586e4a2430ab40ed823e93db44841a2834113d944864f4834f141d447e240841695d32ba40c3510b8b5e1d34885511d874e16bc0d9511b86ae0d84128511983ea0bea88bc24b010944560fb823ea227201c1ce4a6f81de05ca523ca6f013602645234a6f94de025c5805111847e09242f1820aa21f076c124510d87ba002a885c66d08c544263ba8866a20f1dbc4594ae98b521ed4466885c84af0e7412b880715cf23343ef44d195ce2ba43a484d0a20b070c2b680830325440e466884c90c71dcc43185a8a2031f8c41bc865106d235e46c88d68f3323043cc50ff848e008c20e50fd8a221b8a876c02321d91ec645387b09877183c3724c39987630e41de50fb86f6094a680cd011a060ef287cc1c521ce16f41de50f78d0e174287ac1db06b60b7a879c5d30ba143c62858481083d43be011800a85a70b4c11481e4a1db17a410550eb8bce1742874c1c50a260512873c1c502894396133824ea1c702a486f8822a1c317942e850db86a2436a3e9c0a90fa6437e453878a89ab110421444d189aa13442d450dd81e2002a3fdc8d90ff53ee62f285e11f71436e3a3855b073a061c40390d9919a1ed286bc39d1126225440550d5908a434e45388c2a1a3099404250cf84aa0212866c5dd0ba1432e46c883aa19342040f750c790d61722862c7d50f3b221c3ce50c38b820eec1dc807b01d12ad63a7874d21861bc437b86fb17c92ac63a98751156e2ac42f78ab4a1871d3c3a68b93a1862e2c377c6ef1725430e37a86e91711430642c88268ebb1d74001476b8fb2125c3b5884aa17f006405e50bda0c21f3a85dd0530f6142be3a98751215d42e600190b78ece1d92852c76b0fb141ae3ec83d7153f1dac414475b953e1d4c3a7874d0eb6172c2e6866b0cda1c44389844104e21464193828b20e63314638805f193a1ebe0cb81630152) (ReplayFast.packedGroup 6 0x41e8d083cf0aa6041c013800f0e9a1d444e284fb0ea62fa42d783bb074e002c07780f120b604d40d88bdd08d22a440918bc7194a10842478be2826b1d443a687430b5e0eec1d380ef20b606c45ee8a91024615fc09a86bd8b5214963d388b510bd041e3a68751138a1d4c258874f0b8216f41dd83b9082e45b45d5810701da265401586bd0ba6280431a9169184e2d248cf410788760f3a080d1a10ea21d341e78553020228a41a891a50d2e2cdc07b81070a4a002a3dec7710f2514961dc83b5075e0e9c87c874d0ea21dd45488a2923522f1c21081750a491dd62de85af07760ed41d390e7003206d2292c7510e9a469c54891ab178e10845f1814d0af2061425b87bd0a4a1dd442b51ab87720ed41d783a721f246a63a687510ea62fa401c8019008200fc4ca8bab15b6186404c85f318f9469e2d783bb074e06c28d2c7510e9a040451483512342154c258874f0e8616dc2d783af074e1c9446987730f7606140a391a701ee041c00591a50bb21acc3438689067a151c5c8815317c5469e3a8874f0e9a17042de86b71a86469c08e800f082e309c1ff8baaa34f350c3a8874d01e2416c6a78cb509b22f72080c7510e9a03d4080810502062cdc34b800b234b350c2e085bd234a010420b51a58ea61d443a68bab07fe0ff46138d57007e18628d0c7510e9a06ec0de8a29138a04140818bf7233f1a5c59b47bf91b21efa82dc5bd0b5e03c427343cfa3421d3c3a9863904aa440c0ef874d0b8216f41dc83b520b6176c2e98415233e1a446a18cff1aae0efc0e485f103aa2afc3e2824104921d5c00d800f103e0f3a8d1cd430e9a16f42d780f11a9e139c65a84d917490f3e212800b088203c41e78d4f09b232d28d0c1df0ea61d342e085bd077e2ea420a85d320b5467e3a8874d0b8216f41df84151755467609d8b69030d466e36691998fda229646088a4a32f07240e68ceca32b1d84001519385d6089a8c8c00f0015463e1da83a705e545be35e840722dd45262de85c1082e1d4c3a8874f0baa186430891690b9e45228c6c6b50d66462e0899158a313002c0778546a30f03b44c951858bea2b5a8c1d06f049146062f88abe820b1d443a7810502061ada4dfc5c10b7a107c3a987510e9a270c4e29171137d45fe0168c1ea2fb1d3c3a6875117da1d4c5f585c10b7a107c5d685ef0056307a8bdc6c317b145e63a8874f0e9a2fb43618bdea2ef16a436c910710bd45d6004800505ba177408a803f03c945ce1dc83b5075e0e9c00d90f8a2e317bc35e916f87fe34f28b6c7530ea216f42e084170c321d345d589c515b600bc35e516b8ea61d4430c874d17d2270c56b8ba90bea00bc60f40fd8ea21d3c07e80fb0d6d45562ea87530ea21d3c5008611022245528b4c7530ea217042de83b9076a08fc20b85e30c21459e1da83a705ed1fde19e8252859f1a4c1a582cf0db21fdc46688b0a2cb0f2486e81d6a2c71d4c3a885e322c308dc309515f85ce089a8aec283040d1e5e3ba8796915f1fec457515b8052307a8acc0ff001545562e786b4a1ff17042de83b9076a010c87f50978bba0b7484b51398b820eec1dc804d01d92ec6389833b0eb52ebe2eb87530ea2178c116861296530ba4113492990d217220efd10316520b0c3a787530c7209543a689290ea22ec45d981df0d222ebc82d85d30da244e467c4baf8e9e1d4c133863883bf2ca43a787530c721d34494875117622ebc8aa81df0c652ca63a787530c721d34494875117622ecc5d78b2922061a4c1339154a2af03bc00551558e9e1d4c31c825519fe416c2e98d570bde17c48a9c3c5228f43740ea51038ea61d3c2ec863296d31ed446687a496cb1dc4449461b8ea61d44309804f0c21186630d85cb0c312d863a9874f0c691af660b83fd183d1ade35e85cd0d6d2d561dc83b50482091c008904096931d4c3a881df03b6186a591c0f7001528063a987510e9e175435985cf0c2126ee07c800a930b037c45bc7910ede1e9c09d44dda08e207a195c4df16b9089e3a6875116d21d3c5b585c10b7a0cac11385d30bb2355c348869316aa2c8c07f8113116e307c26e8b49082a1b4e00e800a89bb1d3c3a68b6b044e16f42ec85b70ea22da42e9832b1aae1a445aa869316460444500855b06a21d0c36986d517ea042c4dd88b702761e943b688cb0e461ed40c287a90ee220b43d3876f10be13343a98b6508e610242d484dd0a422d7424c8b60916f1d343a78b6b0ea22da411385d3065617646ab869116aa1a4c59185bd021626ec2ed85c107720ed40139146844f1d343a88b690b7a16bc11388b709ea13a45ae48b7844e1d3c3a6875116d22dac2de85b7116e1a3c34884cd16a922de195874d0ea22da43a98b650e9e2dac3a185c107760ee445b8a010376156c1a885a70e4a0e6418783111196234c55789bb0eda1dcc44787bb0cfa061c239847700c22d244c2804f01d922de3a9874f0c6618d4195874d0ea22da45b28743116e1b6445888b311721db43b78773119622443d59103137606f409d80270fba26148a7c2a308ee19f2881c74f0e9a2dac3a1810502062d54591855320e30d2c39248b786220c2c4dd81031645169e1a8855b0db21c944588273919a232a113c74d0ea22da41398aaf061e12343a9874f0c6618d41958b6b0e86440c5aa914f116e455436c86931646089c2d387dd130a))) (q (ReplayFast.packedGroup 6 0x3d44e183110a0201843a78beb0e860eec2c0859f0ab6154c2ab8a27179a077c0c48111010601e459a8aef13261a4c14d8abf223a2a3c45986d90bda26140158029175243fc56b4985837a2612591c7a7116a1e42459c1bd116622e43b787730f2220243d580db073a068c09b4abf8e9e1d343a98beb0ea22fa40888b350d26270c2de80210032007c88f89bf175245540158c268b031d343a8875317d203d44e183110a021d0c2c080210032007c4df85ed157e1b643478995131d2afe3a687510ea62fa407a89c3062214040de80610e9e2fac2d783bb076a0e9c45888b90eda1dcc3da87ab079e04dc5138189152306c4547812114eb0bcc1134a15979a044459a49bf8b8216f41dc83b5048e10748b549958ea61d342de85af076a0e9c27682fb17b2049411345818e9a1d4c2d783a7077606d4547875117d203d44e183110a0206f43a78beb132a2f640918137131e1e94347876d0b0126563a687530b5e0e9c1dd81b5151e03d44e185bd09da0f863a9874d0b820eec1dc83e7003a0f845e180eb1752264c01580991805263e3a687510ea62fa407a89c3062214040de80610e9e2fac65a81370d221a4c3d28bcd166a1db408887b5079e289a3fcc74f0e9a1d4c5f5875117d21a443498bcd02162cd23eec8d90ff103d61dc83b5075e0e9c87c800d00c21d4c3a6874f17d61d445f480f5001600fc02087750072006456b86190f262a3c4c9830f17ea32a463e829f0346065c86d8cd10312289a07ac3bb0e9e1d343a98beb0ea22fa43a185b70b5e0e9c07780f101f203dc07a81b1179a2cd435b8a27151e154c348834b17ee0f3c66e87bb029a1dcc5f088d30a8e1b9c39045818e86232c392410789b22f62080c8650f5502ae3a987510b8216f420b80ab0ba61864268826722d102ae2de85c1082e041c08087530ea21d342db83bb077245bc5d48bab173a133407887dd17ea355c3498b270222042c0898a15137e0c442c08abf054215fc4c780ed01d6018486d800b015602b453a8375161116068b785bd0b82105c3a687511756041c3ee8d570d262c9c3a9874f07720ed412485810bb618d23eec5b7020e16f43a681010b82105c8b78b9d099a03c43a88bab0ea61d3c1dc83b50f26092412380170bb6265431986350fba1604137898f164e1a4c62c80c71452321a4cac5db0ea21d345d587930ea61d3c4ca8c26948f17cc8bf49958d2626545934a29803e002a1e7c351030d0f0e07884aa860b1a4c83841078ea21d342e085bd082e45248b78bab2292176408083b9076a2d0c3a685bd0b82105c5ce84c72292440c21587931a7a351c1e188130eae210426b849282031d443a7874d0b8216f42d784b102021a440838305082e0f3c2ec86b70d6645243df86890b0213943c98d3d183e351c1ff84d717490f3e2de85c1082e1d4c3a683b9076a309c6a183ff1752468c83783cf157e092430dc5d322d10f3e3a98751041a17c430c8d56860b041c08084f90d220f3c25885c10b7a003c18284150c36355c6a183fd2346002a4cac1db0c69186e00787510e9e0ee41da85d90d6e1acc16e87bf0b9e186c120899500a6430c1419167041526560078b228c37003c5918054860b009c3a8874f0e9a1d0c2de85af076a0e9c2f685d322c6265435985cf0d12186c17a84e5044e0c1436c86c3117227044e2c773037a1eac09d49958ba6458c500410782021a442588107003626542e989c51403346c65a83b5074e0bec1778226938b1d4c3a8874f0d6628042e780430c25265600d85c10b7a0ed41d38415132a1e4c3b8cca91a261dc469549958036002400283b9076a0e9c01f824102360b7465a8d1b1a621dc6179915e820f041c08086910ea61d342e085bd0b5e0eec1dc83b5074e105c075877109a21efc6138d57190e101c3c9898f048e07f40fb910b036a291a3dfc7530e9e176431a47718b820ee41dd810701d616f408083cf09620ed431790e70ee11e4e3a9874d0f2617bc8c247938ea61d348c08ba88ee316f42e08417001200143a9875102361dc430c8b4922d11dc62de85c1082e1d344df858122d645c44c7857f157d16061dc83b5221d15fe2f8915a820f002400281010d220f3c25887530ea21d342e085bd07760ee41da83af074e023c00c801f082e43e408b811b020e03b42bf912122d618648b8898f157e17c460f8029137d15fe2de85c1082e1d4c3a7874d07720ed42688635048e17642ed916b184e346c67f917104262afa083c3b9074e0ebc1da90f90b7a170420b874d00c2020c03c84d1137e091c8b59171131e11dc08344d18ea61d3c5144107837e13e434887530e9a0c4408380d901b600ac1518ba8820f06fc2a987510e8616f42d7878f0f221e4c3b6876f0ee2213446587a710c212f4392813b026e12341a7802b09ce1342080c3cf0aa612c43a8874d234204044e284fb020e00140048117023610ec2bf87510e9a1d0c2e085b707760ee41d78193028e416c8b680e908522f1c4ca816702d62a445c8858101320db42d481a70f7e216a8b6c74d0ea21d4c5f487430b8216bc1dd83a708422f8c09a89950546118c31e867911261dc443085a90af206d4548505b80121d4c3a783b50032007c8b68b55224228a62e98634826b17041dd83b9026915fe3a687510ea62fa42e083bb077211a423b8bc7132a10ec09ac0af01d1) (q (ReplayFast.packedGroup 6 0x1d443a98be909f21d3c5f583510ab606ec03b87430b820eec1dc83b5075e0e9c00780ed21f203d44c989c30eda0c443d2880710ba04ec1ce80d50b5104d63a68753074e16bc1dd81b1151e16f408489c302462f6424c84e881b31d343a983a70b5e01241dd81b1151e065c03b83b9076a0ebc15d80d903be109409a899300da30bc00c801f21f22ffc11f8293138503663a9874d084203645e142bb8092065c0be85bd076a12f415d90e70ff245d464342bb8ea61d3449e80490292065c00187610ec61fbc0048005029605f44e1811502420b0c15d8c70897b1d4c3a683b9076a0ebc1d380190042007c87c8225932a270a06cc74d0ea60e9c2d78049077606c454781490336065c03b85c107720ed41d780d91192232c46787770eda1dbc41d885d097a006400f80ed21f208fc4c989c315ae08948b544bd8e9e1d343a98beb0ab606ec03b893d0ea22fa43a185c107760ee4074899308d6000c2d484490ed213d427e8a9e81b31d3c3a6875317d60d442ad875117d21d0c06c40498e9e1d343a98beb06a201243b688cb0ab61d0c14c875117d203661828b350e4a1a3c06c42998bb6410a149c02915ad03d63a6875311961d3c5f583510ab61d445f487430d221c9206bc1bb030d01263a6875303761d445f487a50092270c2808311026d01263a6875301ae2cd4458875117d20ee41da83af074e43e407b800f02162f3427c8049061e2b5c01f800a80930ed43fc8cb5220601dc61983b9074e0ebc87c874d0ea21d4c5f487430db201244c982f700d6089c57782930d1218bc82c40498092012c3c940d78e9a1d443a98be90f4a035c07a89c284af2f6407ec6c3044d03d63a7874d0ea62fac3a88be90d260b0c1dc83b5075e0e9c87c8cb5001e1adc26380f90526002c113917305e5035e18581bb0a0204da03bc74f0e9a1d4c5f5875117d2018407a89c3037a140418882570532095c3a7874d0ea62fac3a88be901ae2cd4349801300ee002c07e8cb484af1d343a98767151e03d44e180fb876a0e9c25e40d781ae1d4c3a883b5075e03ec12b8baf0bc61f7c16f484d802609940f1425781f6095c06b80770b8216f420a85e922ce08221a7c1bd2339095e009807701ea01548b540fb8e9a1d4c1da834f21ea2bbc1d782df039e1d9c54780f513861d3c5f5884d179a154c4c7825701f52136009807722b10d3e10682c30e9a1d4c3b38a8f01ea270c1da83a70d1e0b74881842b069e12f609082f7044d0d3e3a687510ea62fa41888501037a24f43a78beb026e327464a87a522ca1db40eb8553109a1f1425e8757091a1fac15e82938e9a1d443a98be90b7a16bc274917a84af1d3c3a6875317d60d3c3b38a8f01ae1d445f480f513860c440de80610e8607d458e83750526095a53ac39d027220244dfc8b50f4d1f7e2ea86128f23004c8ab476780ee004c00580ef234d1346009800a8533289c2ad83cf16d204da12dc8090739035e00980770e9a1d4c07a89c301ae002c3a9874d0b5e0eec1da83a701de2a4207dc121044d03661da83af05bd035e3a6875301ea270c3a88be901ae2afc12d87df119a2d0a06bc3a701ae01dc3a9874d0b5e0eec0da8a8f0ea22fa407a89c3062214040de8743004e003409c800b0f4a1e9c3b6876f0fbe202412d829901f60e7413680d881f71d3c3a6875317d60d441a58a2701f62cd214cc3b5074e0dc453a40d98e9a1d4c57783b9076a0a6456b84d10481035e03b80d90e9a1d443a98be901ea270c1888501037a01841dc83b5011e1d9c013800d01c204e44c9805100a61e9c208876f04821e4413280d705362bba3b3cabf0ece26fa5a1c3110a0206f43d28136937f301c64c87530e9a0ee41da8ca9048e26fa593c7530e9a179433649bf84362b5a06cc0770e9a1d443a98be901ea270c1888501037a1d3c5f5874301b2009c006813900161eac3b988b9137e17b436c86910d262f3407f8b34937f1d343a8875317d203d44e183110a0206f406c802702721e943b687df19320ee41da8ca904b609048998c9484b71d343a980610e9e2fac0e7826515de0d3c12d40d98e9a1d4c2d783a7077603640da8a8f18c2328464c80f50b820ee407589bf157e2c9c4c985d704e20a3c04c85df188d036664c8ca101ea2d0c13880d9137e2afc3b3c5d72085036604780770e9a1d443a98be901ea270c1888501037a018449e8027001a038409c899300a2014c3d3820d07ee1dbc0f787910fae03643b3846b104e0f4a5a1c74d0ea62c74593808f0e9a1d443a98be901ea270c1888501037a018401380e10272264c3d382970ede1e4406b4b27957e09941274abf980e32643a9874d07720ed411f8c9504262b5a459c7530ea21d341dc83b50bbe18442eb91150cd916063a9874d07720e9c0fb866b051d0f8600480050ea61d343a885af07760ee41da83a70042008c0da8247047e2a3c2f085d707c218445ec910d02462f0c04c8c60844b0a7c014874d0ea21d4c5f483110a0206f42e085bd0f4e1f6c09c8111083a17b411281e91329044600480050ea61d342d783bb074e44340108bc3180606d404c8a8e80ef1d343a8875317d203d44e183110a0201843a78beb076a0ebc088839706a20d2c1a78a27166a2bbc0c4910500ee077c4c98471130a009c015802917522b5c87f912103b6181c011916882231d343a8875317d2) (ReplayFast.packedGroup 6 0x1d343a7803d22de2eb2021c7530ea222cc30c403d83fe0f742c081ff007a18f41ee80490e9a1d3c3b1899708ee0a8c0df875117da1d0c1dd85bd0b5e0e9c0138043008206d456e89c7152617c418785010cf6224c44a87a90eda04e22c0c5c10b7a105a234c74f0e9a2f243a98b210ce2026c63f41ff8e9e1d345e4846903fe1d8c4cb8753077616f42d783b5074e05140da89c7152602646018c7f005219c456e90ff0c0a1602234c1ff009211a43a6874f0ec6265c15181bf0ea22fb43a183bb0b5e0e9c0138043036a2b7454985f1013219ec06e88970eeb21943ca4763877617041dc905083ff1d3c3a680490b7a16bc1dc83a70c7a1924590828f03fe008c3b18b6a807b17042d783dd08c500ee3a98751077617041dc80eb007a00ec30c4773854611dc06d476f877617041dc80ed003203a23b6c1230ecf13b45ef47618e9e1d343b0476389da45e22bfc9970afe2b7227cc33d04a103f63a8874f0bb203f427c86b28ec3459c3abd17916d503f626380fc8da703bc19e44f98d1203f227ac00b01e203f225ec6050ba10f3e024874f0e9a17042de83b9076a092420e8add148e2eb207ec74f0e9a1d445f685bd0b5e0ed41d384e905ee03f45ef41df8ab644f41e740f581de41ba06cc0d9220603bc00580f5001e077a1f0c8650f75077e0ef84290a8204d415dc5c10b7a095e1fa83ef0bc2107a0efc5af07760e9c22d8421036a05d2089c7530ea2178430940d9875e0e9c06c8113067906163a9874f0b9618d2089c6870ea21d3c2ec918c822317642e840d98b6e0ebc1dd81930e9a044c08881850b9a173c1288255220610ac8d380d3198a073413380d881a7034c5128a1102b2278a06cc7530ea2338465e80d919a2184c308820d07ee454a06ccab500921d443a7874d0b9221a43ab87c503aa08342f880d917da1bcc5f140d381a629b40a68b8a830b044c08883b9074e094c2ec85d10bd21794083828e82271d3c3a686870e2504462ec85b70b5e44d42a3410d8bd20a3a083c45b085104163a7874d0e2903ee86b867c81b301243a8874d172217c455c40d382a6052c54640ab8bca19aa03bcd1305d234aa024c7530e9a01dc0248a27228202ac00786d300ee1d343a98049144e02ac007914100161d343a8875317d202ac2de85af076a0e9c00d82fb09da095a055c0d300ee02ac06c8c5881571d343a98049144e01dc07a8105228202ac005874d0ea6270c2e083b9077601dc076899307c22b5c8b58029022102ae3a9874d0e9e02ac5f540f58ea21d3c086810f0d6d03663a687530b820ee41dd807701da264c06985b7075e012451381930b7a309c0638c8701b2270c0158ba901ea001420b845b0852059c05e40f58e9a1d4c03b80d30092289c8a0800b003e280206cc5bd076a439a069c74d0ea60124513874f17d61d445f486910d262852024c0d301de1d343a8875317d203645e684f90e9e2fac348804901a6051c1a8855b037605f43a1800f030a002c08b87b5007e01043b68ad70f2622c418786d881b3034c3a9874d01b22f842a081470e9e2fac1a8855b03761d0c2de85b7099a1a3c89f404981a603bc3a9874d01a603d45e683b9074e0ebc1da804921f203645f085410ea203ec2e685cf022645ac08386112305044e3a9874d01a6051c07a8bcd01f61d445f483b9074e0ebc1da90f913860c4428080d917c215042a2874f17d60d442ad81bb0e8606143da876d1162044c2f686d90d1e1a32089c5c10b7a107a07ac74d0ea21d4c5f483b9074e0ebc1da90f913860c4428085c1077601dc07689930e9e2fac0dd87430b7a1a4407a876d0f4a22c409d86d9005617b420f8ba881f71d343a983b9074e0ebc1da804921f2270c2e083bb00ee03b44c980d301b22f842a085bd0b5e044c005810703be00a456b83e109ce03ec5ec8123151d077e3a687530b820ee41dd807701da264c2de8bff022201b488f81de820f1d343a983b9074e0ebc1da90f9138617041dd807701da264c2de85af175245ac01583e11836139c0838c16822712c43a6875307720e9c1d783b521f2270c2e083bb00ee03b44c980d301b22f842a08113175200ac5ff8c1b00da0a4e24a822590821d5c40983c8826b16f42d784e882271d443a785c10b7a16dc20f84cd0226175435a40d98a32036207dc5af074e0eec0da87530e9a1dd4010801f04490366069817d0ea61d343a78beb0b5e0eec1d3842901de05d40da80b508b6002c00780aa81a701dc3a9874d0b5e0eec1d381b1151e03645f0814d0af230dc07d89c30e9a1d443a98be9062214043a78beb06a2156c0dd80770e8617041dd83b9030a1ed43b687a510ba04ec2d4802701a6461a07dc74d0ea60e9c2d783bb03622a3c0a6874f17d60d442ad81bb0e8604d206cc74f0e9a1d4c5f583510ab606ec3a180d901f6270c09ac7f9227d03ee3a68753074e16bc02483bb036203ec54740d9852604d406c800a85271d343a983a70b5e01241dd81b1151e052c5c7819b0b7a0ebc19e86e70a7e0a4c5e680f91386048c2748bd885271d3c3a6875317d60d442ad81bb00ee1d445f487430b820eec1dc869109f21c8446588d30eda1dcc3d2885d0f7616a41e7842d03be10845e1846b08ce264c5d480ed2272012c0138ad713860c3c09d41358e9a1d4c1d385af00920eec0d88a8f0336066409a8bcd0e9a)))) (q (q (ReplayFast.packedGroup 6 0xf124e3cb17153217c458a49c387ae000c41088c10eb126ee37886f70075265e84e849692831d4c3a8894121622d142f88b46932b34d46a982e909ae1dac0f9499385d20bbc64e498fa0e634d24bccd1300ee2d4469549418ea61d445558aad0bde2a82465cc750ea61d442de85af18c213b417784df16b22d5c2f885ef01f922de84081f091672d5c55385f116b122465618ac50bde2aea440c7510e9a1e4c56d483b8e62195a403c7510e9a201a418c7530ea22c3c58685ef160120be6aa8ca91a561cc48c9482d977e191c5dc48078afe201c36086bf15f1201e3a687510afe089c3618b188ff323044404771876a0e9c3b847dfa0d607ca3ddc5ef15a11ed61748d268f5b2f4c3768bd48f5721cc2e447a78d8a1c0a3cac4cf07ad1dde5f38ad50bea2e9a3b6c5c10b7a10523b3c74f044e2cf43758b408ec71be4379803a8ec319144bc8099149d1d5e328864900911d0e0e590c88dab026404d8a4c8d631d4c3a68a7f14fa191c5244059832e02a400190530f15015e02c800500ad160609d84090b021eb2352c02b053601ac4c2467b8d4a1ac42e8461b855e03a22d0c5890e8115fe57d8b1f162d051601f81448837122c15b80ea883310642dd841a8a4b12042af85c489fb1d2c33d44f58e9e0c7c35686e0823f0d443914119823e001c08c44738a0a163423d85c488d317a42f2828e87bb13dc0918136830f06fc0368559030d07fe0dd834d00d6061a09ac00321760572085c68901e2042626384ac80870c4428085a90a4a04da01dc03b0212006402141098e9a1d3c2e083b9077604240768997037e1d445f685bd076a05144e383110a02042c45a87a7026a2eb4015813a826b1d343a783bb076a16f40a289c7021622d43d385c10772042407689970ea22fb42808311037e04d456e8029027504d63a6874f0b820ee41dd810901da265c1da85bd028a271c8be8417007600842d783a7026a2ebc00b82fb00162dac8bc80f109d104d601085c107720eec07683b5047e0a0c22d80be82171d343a785c107720eec08480ed132e45f42f680490e8622448a74109802613d401d85bd0b5e0084276876081fb44a40f84079837e0c4428088b701b900f61418252807700ec0ff80fd0e9e1d343a88bed077617041dc85a1007a265c0758027082204d201ec07901e2042c01e84b1053200ec634874f0e9a250400780130212043c6018c2f138e28ac015802900d6451c1e3410b81fa00ec64382990e9e1d343a88bed076a0ebc5e8869505be2ce203cc03b01fa321c3a7874d0b7a16dc1ee8c7880971334187403b83fe0eec2de83b50076012c208814500f1040e2e9811280f31d3c3a689c70e9a1d3c2e083b9077607fc01d804b082203ac4cb85af076a0e9c0da8a93012e02645908bc907b22f7c0919179180e2dac01482fb03ea2b72025c03b053207fc3a7874d0ea22fb402483bb0b5e0ee41da83a7009617c456e8249009a265c0da8a93012e02645908bc9205e0f643ab404b80761d3c3a683bb0b7a0ed403c89c70096051203cc74f0e9a1d445f6850100f1012e01d81ff0e9e1d341dd85af074e003c0258997036a32a45498197013233445e480ef221901e6085802700f2040a085c2990e9e1d343a88bed00920eec2e083b9076a03ac124857e82071d3c3a6875117da0c445fa80490e86307c09d84690f56219444b867c807707fc1e5874f0e9a1d445f68049175a11cc2f784fd0c36102441688950f5204d45fa803b138e0c4409d403b8e9a1d3c01d8b3900921d445f68bad0bde186c09a8bf508e613f40ff83cb081220ac45a885f0e860eec2d783a70216040c0da8ca917a228ac54981a50aaa16a201dc61b00921d3c3a6875117da2eb42f78135183e003c5fa80fd1aae11cc27e81ff0796102441688950f5200ec185869502762f444dd89c6826b1d440ff85e100761d3c3a683f300922eb42398bed09fa0f2c2f78409105a22543d480fd077616f42d783b5074e06d454981b9026a03c43b18c27028a271c36a813a8ec700ec8c8461b8e9e1d345d683bb0b8216f41dc83b5004e03ac4cb802b028a271a2d0cc870da231f21eec4cd096e2f421e7c5df0c2507fe3a6874f0b820ee41dd81ff01d6265c3a987510b7a105c1e78bad22de2ebc2eb90b507b90f3e2de85c1082e1d4c3a883cf0c3618622c0c81110610c3e08d9141023d01e6013874f0e9a1d445f68049077617041dc85a10b3e11dc2378997176603a4026804b00f601e40308add138e2bcc515830f069a0d3a234c0490e9e1d3415082a315ba01344cb43dd8b8216bc1dc83a707b907fe01d8043801e13d201ec00b00771d3c3a6875117da01242de85af007a2eb42f78043003a00ec69e81ff195100ee3a7874d0b5e0e9c1dd8043036a2a4c0dc801b003a009c024875117da00f45d685ef08e61d4c3a185c1077200ec30c8997007e0a8c4e384690cf618f41eec463051e0f72234c74f0e9a1d445f6831109fa01242f784730b7a16bc4498897112a21943d4882f027210240ffc4df0ecd010e024874f0e9a1d445f6803d175a17bc1dd85c10b7a16bc1dc83b5074e03ac4cb81ff004605140da89c7152600ac6018c1f012e010c1478b2083ff07fc3a6874f0b820ee41dd80eb132e00f43a987510b5e0e9c30c804308c60f740fb828e87bb1d3c3a68bc900922c84324846883ff) (q (ReplayFast.packedGroup 6 0xf6c1f286d31a2635544bbc27505ea201a0c2c5bd0b5e061427282bd011e173c3a7874d07762844389833b223a2a642d785c1057a023c2f38463084a178c2e587530e9e42644bb4a799a7a11146aa49919a5a0bac6564977857a023c1278977218629f453c80971321284654c8185153a094c0fc82010b7a16bc27285e70bc61db45084a9f953e2efa54eca990b961d4c3a790991539284650886d3105d2a761d783a7067a0c9c2de85af030a13942e082bd011e179c23185e3049e293c2128429218605c454ac97714fb026c0518960949f1d443a7874d177e24ac5dd8bbd105a34b46a58d5d0d822b42525c751149d22463a987511121061615e808f074e0ee40c2828f0b5e0ed417a85bd09ca29f45138a4b15b62af413a880694fb0af404783a7077206141478253067629f489b89c69497023c1d383b9051e16bc2e084630b7a13945138adb088a20b2459c7530ea222ca465c75111962ac23ddc7bb1a89061652583a7076a0bd42de85af09ca0af404783bb132606d454c82bd011e0eec2e083b915f229543338b4b013226040748185152309b41284185830a2be2525c5df149529f62e7874f0e9a1c4419d8519226e2e046854a4b95320af404785af07760e9c0da899304e2094c193824f076a0bd42de84e50ea61d442e083b916fe2d5c5ac8919218603a421382650a32090456c8a90938f342c2228d1692ef023c3a987510e9a0eec2e083b916162c5458c8b171496191404c8d5512ee271c2f780eb009a2c0a527ca4f14fa2a742f78a94957b342c26b8d0e8da71d443698abc970342246874b7f9302025c52a4ad98be22a9a440c6ed15b11eee26b8d528edf34fc26b8d4a8da71d4444090af0f750af62e7874f0e9a1b4c388853f0da61d342e7874f0e261dbc63882bd039a17a463a87110a320c9c63c84d720fe0bac6304b71839a0b023b7c74d0b9e1d3c3698713067616bc1dd83a703621d342e7874f0da61c443b787128da70e9c1da82f7057a2dc4141824f0da6007c00585e307720ed410181dd001e09225b8c2bd0bce173c2e587530ea21d3c6478c7118fe18740e68635053209546348b6b05860b2435a8c868da70af41d783a705061b4c1294abd91022e842f88abc96d707645a3c5c922761f1215ec5cf0e9e1d3415e87130e220cec3ad8b430a7e2d1628c8b451a1d2d0e68381cd064e2d0a15ec2bd0bca2d1c5b58a2a95e70e9c1da82f515e50aee1ed82ba96df0e9c1da82f50bc217941ef8af393262bcc4a0882e96d7008400585e116aa116c5b583a7076a0bd42f0875316de1cc468f8d591a6a0ba44a0908f07be1afc8468b5696df0e9c1da82f50bc2179468b8d2d1aaa0ba44a083df05752dae1d383b505ea264c1134b5f801e107a15dc00f05752d2639882270f2601da5a3c2bd0bca28ac08380f10012001c2db85af231128ae5158c8e8ecf1d9c3b1874f044e1d9c3768b5e96831cc406942bd96820af25a2c5cf0b961d443a787f110b2212424a84b10d6612dc68d4b4393260b025a0c74d0b9e1d3c389833b0eb6341c0e68d0b0e221464193853f1a1e135c4c9907e9673146424b4b3587ae195444188228edf172c3a9874f0c6618d413684210496030c3b780c096530a6467d4b219376172258fc6470c8a2c7683590368f5b1d3c3a687ad0ec62e0c3758b809107229c44141858496061258dc2270c8a2d5a587d03b10291eb63a7874d0f5a2dfa3afc7030ebe230a586c1cd20ad2c1630e85c896030a641204a4f8ea61d445274afb9a2e34b41738cac95e7347c6ac87df12812bbe1978cd095bb07cc549c003216e1f5a465c5f116e11f7e69a82e719710af63a985bd0b5e0ed41d382f51196289c15e84e515b6264c549822716ae246439886450c8e1f7c68f4adb874e0ed417a874f1aba345c6968d4b03960ba426b822716b61bb4568c6eb20fd0af62de85af158a2b4413883a7076a0bd456989930b9e172c3a8874f07720ed41d783a7044e1cc468f8d35039607cc3e888c10fda0af416186b51ac20b2414c8d00944f0e9c1da82f51a7e35146858a271a452b5641189ff8c3a1cc445388830cad1d9602e814f8b92000c85b887080fb0e9c1da82f50ea6089c3988d1f19c2072c0f9898f0fae2164413876507ae000c322805d029e317403e89fe95a7357468b8d2d19aa0ba41978b5095a30e9c2de85af075e2b3e129833d158b03cc2768a489587137c65648cb91961d4c3a6828b08c219c254cca9315312afe28c84289577191c5e0482d8ea61d344168b0a9197323c63683b5074e0bd451585df0396232c63e4ab984e22d42556c7510e9a01245ee85ef17492a7e5a586c117752a6e3a9875117ae1b045ab4a99a16634e2549c4d709be3292440c7531101264e4c98c9905d6341a548cd2b1a7a01dc8548d468ee31e4c3b847778f261d4c3a887770dda2ac45c685f516dd1dde3a987510e9e1dda508c5af0b7a13b43a98d5d1a8a356465c879309be2844440cacf215e2e7a3c9c7510e9a01243c988810be62eaa53fc70321aa125a4e3c7530ea2271a53ec5f10be62c1a527cb1b153617d45824a498b9e291e2a084ae94570e9c1da82f518fe31b46388a278e622ca2512c7510e9a01245ee85f115a528566a287530b7a16bc2768cb909be0bac5ab4a118b961d4c3a7864507ae207c3198a01917a10ac40989e387fa) (ReplayFast.packedGroup 6 0x92c10047d99a26173425684b107fa0f023bbc1cd1a161d3c3a685bd0b5e13946878abd07ae208446087ed1086125c24985190eee0afc19387630e2a347a3bbc4b10ea21d3c16186b71a361b4434b8bda80ef0f8c3a6804b0ea619ac33682710882072c3c680770eee012c2e98c4680ef1d3402587530cda0f8c3c681cb04e201dc3bbcd451a460ba40f987d90fa2200c46088730fda072c5908b5280ef0f8c3bb85cd00ee133c41780f3148d20be3a6804b0ea619ac3368271088240e43b8477796c21d3402587530b5e19b414583e30f1a1ddc2a080f304960eec1d381b502f51e363a7874d067622cc38a47778eee2d8403b87b50f191f4e1fe83d28f6b135c3da478d80961d343a9866d049640e41d383b505ea19ac84987668eef1eec03b477193262a6458e46d38532075467843e380961d343a9866d051619ac138844120720f8c6368d071982073402f805919310f8e02590390e9a1d4c33584410cda09c414583e287d335643b88d2a80ef072c025874d0ea619b4138866b088240e458e83d705d201dc41388590fae07bc10a829919d90f8e89b875b13260fa43588d451a46332419783e28d630e9c1da82f51326089c89b875b0ea21d3c1f186bf09be2d9c3768cb887d30fa46368d0b193233041eb805f032e438a1f4c1cb163a31d46648ca100be065c3e981f287bf21643c642bd89be0f5a100cab50b9107e629184968097012c1da85e904020ee42f08b00809716bc2e082bd011e0f7c2f38463040207e402582530ce20fa21f1c3a7076a0bd43a885bd0b5e264c276822716761afc59f43df857a023c1ef85af0b82118c0258671074e0af404783b907be0a3c1f4825287bf012c1ef867107c517ce52a809913010f8e2ef83df077208041da8241048e00441dd85bd0b5e0ebc454800b09da051421288c504a2076c882811487bf012c2de85af075e0e9c3338a7d159d0aee3a8874d0576413411342bb8d7e1b145a7410f821e002a100c04b057a023c2e085af0576178c2f385e908c6080453c8d2b07be09c433881cd057a334402f805919510f7e15d85e30bce080412983df067635648b3882e87bf178c2f485af0b820af404785e708c629e46aa83bb223a0f7a100c2bb07c617a42d785bd0f2617cc10089410d8a13b436945f387760af4047804b057617a42d785c10bce118c3548671223a10943a9824f1496430c04d80a312ca25742f9895487c717a42f1876c8577012c15e808f07720ebc1d382bb051e199c2ef86b11a26341c1f18a7d0ce2347c19e8cc10eee0cbc55885f311951ac6025912b057a023c1d383b905760a3c2ef866704e21ac46ac8d2b0ce21dc657789788d630af404783a707720aec14783b505ea012c89585df0cce1d443a783bb075e0f8c3b886a912821b041748d35084a19c419e911d04a21ddc86186b10be6220455b43e3857a023c1d383b905760f8c14748a981e2012a448c6d10d951ac6539809913191aa63a988910d5217d42f88b948d531d4c3a88bc10be62e5a1f1c5e50bbe1db21efccd10d62065c65442bb80960aec1f185e1231e201c35483df2256292c68946a98bc2179440383df149635545a48d588ce3150421443e385760ed41d382fb0b7a16bc27688068577094c15e87530ea20aec2ef85e10c320fdc1f18d0b1a2e271c68383d3039a2084460886b07d20cec5828d1e87d30ebc1d38a7d06790f8e3a887530c320fdc2f085df064e012c15e912b04ea44dc5138d2d07c6133c35483d487c7012c0798a488577094c15e808f077619c42f282bb1a2e1d5c1f183e90676447466086b1032e32621f1c3db152a284215dc3a7076a0bd42f2804b057a44ac13a913716de355469680f305d225041f182bb001519c6129804b0ea61d341d783a70bd619c422088a91a1629f419e8a9d01e61e545244a9d84a6208446087ed168529f602585cf12ef1d3c3a69094918b012c2e783af074e12bc524853f067922a602585bd0b5e2b1489b46a9904223043f68b5283bb0f5c0ecc6cb104a061644388a882db07240ec40f5910e2312025c16d099e0af404781850bd20e9c1dc85e5051e17842e785cb0b7a16dc1da824f01ea25dc12082470d5209940ed81dd003a0fbc027804a92ef0af404781850bd20e9c1dc85e5051e094c2e7874f0e9a25dc388833b226e2a724bbc185074e17a41da82f514fa03d415e808f07721794147816d099e178440383e98ea21d343ab82751a26347c3988049178e17c456340f5857a023c0c285e9074e0ee42f2828f04a617842e7874f0e9a0ed41d783db07d225dc12080f5067a44dc3888a9d968a2d0a4bbc2bd011e06142f483a707721794147816d099e17841da8a7d12ee2a561da83a71a261e4c36282f5128129f60c285e502da2b346a548b38a8a1d6a0b6c2bd011e06142f483a70772179414785e1077617042de85af076a093c1298a7d11660904123826503ba0074074800b02da13a42208a9482db0eec2d783a702da06ca459c5bd0b5e13a453e82bd011e06142f483a70772179414787530e9a22cc3ab8b150c8a2c62459c1850bd20e9c2f285e1076a345c6aa82f51a5a0ba44594a7d830a17a41dc85e1076a2c0415e808f030a17a41d383b90bca0a3c2f085bd0b5e284427487530ea22b045dc8bbb105a17c46aa4a11857a023c2f483a70772179414785e1076a))) (q (ReplayFast.packedGroup 6 0x1d6e3a7874d0e2a0c9c19d875b1a2e341c31f9056858307cc1dd80770582289a3e2c1cb01f91eee1dd81f2882f11dc2d48861112a224c8a742c183e60b041ddc04b0ea61d442e085bd0ba618448b18416858316f42d784e500ee1d4c1da83a715b60bd41608d1f1a6a1eec1748227163e2d5a160c0770b7a16bc2728adb074e0ed417a89930e62089a0f9c74f0e9a0b0485683bb03e616bc2e0807708c634fc6a2861d1a7a16f4398829919e207242148519082a1e4c2e4820d10da21a445388bd11861f1438181d50f5b0c9c369c25504a107ce0f983bb1a16012c00f8283040e0834127825500ee34fc6a2861d053233c40e48b4703a90b061dd82c10b5e170403b84631a72348c0e68d3f0b7a139421487ad0a321b4c2e4887110b2212454c84968da7192c3208048858307cc1dd8d0b00960a0c00f8207041a1e341708d23039a00f4127832704aa0b043f788870f921b4a3bbc283003e030a3b7c5c9104221aa3b6c1cd20fd1aa6214817101850eee3a7874d0eda42b43b683bb03e601dc2e085bd0b5e0ebc1d38d5d1ab2347c69a8873039a338419e82530506118c647844500be105435484cf13851db603b87fd085214643bb876f0eda351c63e8831888a42223b6c0770ffa10a428c87770ede16f42d784e5106211146388c79039a135c3b648318ffa16bc2de84e50f591dbe6aa8d4b0ede20b624b884310432304410881387fa0f523bbc8130ffa10a428c85bd0b5e13940f980771a2e344c6838abd1a1e1ddc0e6876d892e211c443886f0eda17243258aac8ffb16bc2e0807708c61104409877783e6344c3bb8d068d530aec3a987510d5223140fa882d10621afc55d47ad876a0e9c17b82bb85761d443a68a9e877701dc2e085af075e0e9c37387ad07761ff4439833d04a60a0c23185af0b7a13b43b6874d1102232c22288a90e620ff45d2488199521cc426f888091971cc4462c7510e9a01245e385ef17311ff60f985c10b7a0ee41da87fd1a2522a626f8c6087771eb437381f300ee012c2e085af075e0e9c68b8873067a094c128828308c610a421283bb094218bc2e843bb83e601dc68b87ad0dce0ebc1d38873067a094c14182510b5e1704231842521860eec0d98c7f1a5a33541978ac314c62dd404c898690e701dc2e085af0ce2204c23147b589ba0f52022c249008a02ea3d6ca990f5a1ed42de85af09ca01dc2e0887304a60a0c231873111031d342e085bd177e111463e8415155921ce2de85af09ca01dc2e083271026118c21485190e6218743a68bbf088a29fc63c481380960ed41d382f70f191ed62de85af09ca07cc1dc83b51a262af43988b0114491eb62de85af09ca07cc03b8d171a9634b43b781cd0f6a1eb412982510a320a0c24b8c7f04da211c629888700b646523dac3b5074e0bdc19380771a5a073402585c10b5e1e3423184290a32264483f40818102002a3c6c283003e082a1f1c5d9009617420f9c74f0e9a07cc2e687b507c62ec46a243e38f6a07a403b83b5074e0bd41f1912b1aba34d43ef878b844e32e450a84df163d1dc63c6875a87c701dc3c585bd0b5e13940f483a7076a0bd43a9899315320f8c3b847d18676094a3c5c7b503e6173403b874f0e9a35743c587128f6b1ed440947c1851e093a3dac1e900ee1f4412982710f6a1f04373861d156a150456947b580ee1ed23e8d1370fa21e2a3afc61d0e621d7a417c5c910e2206e42c881b104f0ff41e348139a7a01dc69f81e90b8216f41dc83b50ffb1cc414c8241082a1e4a3c5c0770f6a1e2a1f4c7530e9e424455a41f383e60fa43e8c0f303d201dc2e085af225619c42318b550eda2bca1f4d13703d201dc3ad83a7076a0bd40f9804b0ea61d442e8868904a609c41f48ad30f82187469a8d6105d21b44113863f16c51f060f481cb0b9221ac46087d1132640da3dac2710ee107ce2de85af09ca01dc0f481cb0e9e0ee41da83a710260bd43da814704a609c4147808f13262a6411381f316762d6c3eb836f0dda0d1442c83310f3e1ff446687c10ee234fc5f98ca10e6a069c0974771839607a44c981f30fae216441383a7076a0bd42de85af09ca1d4454c8b590ea62d5c113877107aa191485347b583d20e9c1da82f50b7a16bc2728077039616dc1d7875b0a8e289c129827104a21ed469a8ce1131e1eec4ca842705d2054c88289fa8f6b16bc2db875b0a8e07a41d383b505ea1eb43da8766902716f42d784e503d201dc3a983b5074e0bd489b833b144e2b6c3c5827113262a6458d87708f1707a403b9137067616f42d784e5144e2b6c1d383b505ea0c9c3c58757100d1e2e0f48a270b7a16bc2728adb0f162a64527478b83d20e9c1da82f50b7a16bc27287530882264c54c877107c7089c3238b56840340fc3f6407787c61d3402587530cd619b4145844120721d4403b8c6d1a16080440980f30a82109c2e9861107ee0f4c41188a70f162d84138824b02f605e40ca8083187e016c05448138402012c81c80771a161d343a983e30cd611043a78d0f157a0f5c41088c10fda210c24b84930a3212c4409833b0e29204e68381cd00961d443a78d1f0ec60afc16186b70fb31a34879420180961d343a9866d207201dc68583e30cd611043a78d131a0e07343bb80f30a82109c21587d30402347c34587108403207c41088bd1182204c43587d916c2) (q (ReplayFast.packedGroup 6 0x2bee3ed807700960b845d78afa97bf1f1c81d81f097bb2a4c0f84bdb8efe20a25ebcb6511b52f561158bc697a726fc09d49c5938a0e725e8c7530e9e075412a8634979b012c10a8221041a345c5e38c22979310ec2124bc78036081a5e1c3fd17830f145dfc4dd07a52ef65de8c1f042a303a5dec2130442344a5ddc42b08492ee6334874097670c643714bb183260d7408d4bad84a6109405c8bac975f008c1054bad871206ca5d5c50b0a060fb25d4c6d10bf12e9e1fb8614974b005c0f14ba1818602f45cfc2a901d92e7636786ca973316342774b9789ae0f5a5cac31305ed2e461168b0304120794189838305ed2e3e6548ca707792e36139911297170b841044b8385d207c25c0c2ef03e12dd62678b6f896212aa3ffc8030ffd2dae2ef85d096cf133c25884a696c70bac5b84b61864620825adc1b101852c5626f8b1496b30d6c15283bc96ab17941f84b4f989a312c1de4b49999a332c1de4b458da217f25a1c2e903d92cfe174903096771b4434d4b2785860792590c1850fa92c0e2f18b02963f0ffc6be4b1b87fe360a58cc3ff1b5d2c5e1fe8f1e94e7136c5394b1585de1b32585c4d707a92c1623e83f0960708b41034b0181de3d5a57cc51909292bbe0778f5c95d303bc7af4adb899e124a56cc49315a70fdc568c4cf07e52b3e01180211d452b3601180211d6d2b1e006800a958b41548ca4ac386321b82560c3c505fb43740ea42f985fa0e8417c4abd8d8617f255dc32716a52ade13890368a6b086c0f844c581e21314256452b8a5614d42e24ab5a0c2293a558c0f1095d2ab634584ae953f0b5c35c4a9d96fa0f1254dc72f0d992a663438a958baa174253ec50909d129e617589c694e70bbc0974a4f84260752524c2ef206d291e3cc812e944f426c24b4a258f860e7243ac875115528563e187fe9423003c02a49c7859240c24cac40107a926462038daa931f1b4434e498d90ea17224c3c3d512f3419c2494965825a1e748ca495da17223663f89030919b0c5417b48cb890a03aa462c51502350b6616c81e691871c142e848c185860afa45ec2c30d7122d61ff83d49167135c26d8f00915308340ea48a78442075244ec4cf08820fd2039c0c70eba1e0c039489b859222568188893a0c605b2443d0c7114a1b2a440c4b7092521fe175889090ef06240464875a142124a439d03f07a921c6112849290df1a1c86646b181de1ac2436c72f0d8d21ae33c8b6510b521a62af91888b0313fc2c0476183922daa0ddc1bb15d11a9623a86a48ca319443b04043837a010a0efc1bb03bd0b3e3a382ce8b4f1d1c2d34865839642aa42cc1bb21b50516190814487bb06f41ee411f8e8e047a182c749060921563a8912290231d4461d46d98e921b620c1c1bb03051ce63a287388e3f1d1c38f41d5839207520ebc1c903ad074e0e481d281bf06fc06f40db837e036a33ec74b0cf904ee0de813a826f06f409b4139837a04e2390c7470e411c963a387248e3b1d1c38e47238e8e1c8a33cc74b0cf1200640888008fcb20443f2480390ca21523e1c8650f85000e40180028fe7200c3f947a190061e823bfc8030efd1e7e42c879e8f0b21643c2477d90b21df241fc895107d20d644a88348fd322543f447e1912a1f82415c8b510552146466885090672334419461f91b2187a427c8d9109d219e443889c8f67221c3d94783914e1e0a430c8c110ed1dee460877a90bf22f444d485d917a21d230fc87f0c3d172643885c88b53219c2d4485b90c216a2424c85f0b51203642e85a89017216c2d4439d901a0e723b4c80b0739000e3b480028eb31d6400148478ea6012c3a6866a834f06e40d340dd837e037241dc1cd20b90afe0e682be83e3072c0f841ed839607b20f7c1cb03dd06a60dc81a88b431d342d048218ea243f230dc1c70c351dce0df8772901f1d2c8a748098a16447a402c31b22411fde00a90d08fdf0c6c87a42d3802e0b4a076c1c701d9039e0e380e681cb071c07240eb838e03aa074c1c701d1064e0e18192836b07040da41b1838206c2342c7530d091b963a886e48e831d343a046e38ea21b8a370c7510dc11b7e3a886de8dbb1d4436e41af838206ba0d9c1c103651cfe3a6873e8e7b1d3439e473b8e9a1cea396c74f0e59106e0e3841a8fb72c9c03b47a786c244123c5c39d101222d43ed4767873a16a4884880e8d6306240bc4645900a0e721ddc39d1022203a160c02107e90aee077817a83e7072c83b40b78b92415c438886d10b2229c42488c30f4e125a02cc05f00b101de16081f3009601dc34590f280ef07cc1dd807680fb187441d407780ee289c16080770b8216bc1dc83af074e01f4231828f0ce21fda03ec2c103e6012c03e84290d621fbc03e8993074e0ed417a8227211e1afc15d8645153501f63f783a705820ebc3b38541067a094c1288271016e03c403e800a8d631284879407d932601f426f86b119311d9e160842703e6012c3a987510b7a0ebc1d38767067a03cc2e986110c26447c00c914a8ecf1fbc1d383b505ea264c3b38d350f16347a3fec27104a51fbe03b8d1703962bec0f9804b0ea61d442e986110c260fdc1068ac301f91eee00c919085831eec160475ba07e1f1a160c2c10eb61dc4685475b85820e9c1da82f50b7a16bc27280770ea62a644c9822712322d5c3ad85191166345c68786452111) (ReplayFast.packedGroup 6 0x1cc14c8cfb049607242e8868b1aba34b4164816d0f96418457e8929078a0fa4845407382261d3c3a98633085603646a584b70792206484d81131a961d3c3a986330876314c31a82550856011c1138271009634b40e68493099e0fd4220845b00e50f8e22d8bc88227012c3a9874d08b219aa06cc11301b2011c1f1807708b20a6467f81c91ab6187422082710f7f27fc81e43e3808e211c1f1822700ed0f8e08980d9108e356c30e804b07c610923c9c20d093709540ea43e3885601dc1f883f7053233fc0e4914481b301dc06c884707c61a24023804b0b7a16bc11384e907e9089e1dc83a70042008c14740d98e9e1d4c2ec8633087610ac3df8255008e09c41dc83a7088201dc14c845908b6465c147802301b2089c398807398fe016c0398c23001e002c0778cd500b232b2113c73118a5044e08987bf0e9e1d4c2ec863308761e4c1f18d350d12073462e842b04aa011c2d783b9076a0e9c03b8299144e10a44238d5d14960a3c17a849b0042089c434800f1281292e03b842b0b5e0a0c0118c8f10d2016c039800f1855289e13883b9074e110422d8459051e323c011805b00e630ac007800b01de201e670805919711e4e34383e28227044c6b0477188560f12089c04b00ee1dc468d8023020a0c3c21083f107ee044a187c0470ea61d3c3a686390c66092c2e68712820b011c3a9874f0e9a1c4408285cd2131044e03b87711a36008c025842508520fd421585190a7e133c1e28d4f009f289c40c4047822601dc02582990ba2093c1f185d30c5e109c3c9804719fe33e428c8253064e1d443a686d1009e340c398893f0ebd013e28c8253064e012c3b8853f19da339467a8023175e2c4417080498fe22dc2023c79300ee044c02585d1049e18bc2138519084a116c12983270ba626e41f182990b7a16dc1dc83b5075e0e9c0e48049190e316402d8a4b100e1d7c6b0853f05be0bd42668023040e0fcc124804f008e0c3a403c04b175e201c13a8d1a9497355c22d8c8700960ee41da84cf07b22bdc57a82e1175e090468d827514952bde29f8d610c3a053a57ac51904a60c9c6a7876d1a612a5e13a81ee8093044c02585d1049e18bc2138253075e0e9c56480488207017c85c40498f2601dc089804b0ba2093c317842704aa174c1f185bd0b6e1334024801d00462ef40ea8103096e2bda081c3b905320ed411f879300ee044c02585d1049e18bc212845b02062a5a024c1c90a32093c12a804b162612dc58887cb02da0b0c57a85c90c9a190c0244af58ea21d3c57a4b139a8e093c12a804b15ee07541068215040e343a588d0a115fa12dc3ed8ad3078d2bde3e4905504a60c9c579c83b1a4d1f6e25b84908f2701dc089804b0ba2093c31784270a3209542e9825307c60a643ed8cfb1aaa356c3c981d50f962bf48508af31a9612dc1e3849107ee101c2678c23003a0fca579c3af074e2b2629f85410679296600e9190945703bc3dd49b984da093a4c9d143078d1f7e2ed85d08f2701dc3ed820d179a2f82167c30b059d1d8e139880c8eaf1dac81b4651830a419224dc7df1a3d044e3b187530e9e173431a863300ee1f6c2de85af076a0e9c3ab80090042007401190c3036a439c089868b05ee264c51582270ca2126c3c98af708420f9c2544793844e16f41da801d21ce00842d783a7036a008c3a98275169a191c64c83e70f262d5a24dc3a7076a0bdc4c982270ea6126c4038b7f04ea191c64c87939372048c52c41038b8216f41dc83b504ce08fc081841f0f26344c13a8c7c8f271d4c3a887930c8e2f2c56485f51735044e2db85bd0226133403b8757076a00748738009000a1d4c3a785cd0c6a0ebc08d826705bd1d5e14c87570b9a044c03b87db00960ebc1d3825322ce2ebc588810316260cf434680f300162bcc2e085bd16bd2c4e0258baf04a61dc43878d130852201c1ec8a4a8eaf17343a787530c6a01dc3ab826722ce2c423abc7630eae044c3a9874f0b9a18d403b804b0206081c589868b166e1dc42db85bd099a1d446898d1b1a1e31b436884b708b62ed259bc5b70b7a13343a883b5075e09d41338d0719ca344c68d8d0f05be2cc616486d1096e2cc2589c04b040e01dc081811316252ca602d807296271d8c03b87db0d1a0a643a8874d076a0ebc1d382df04a60cf4338845b145609d46838ce51a26347c68d82c90da21cc459b4b1180962ebc3a9875107720ed412091110822184257acb1116261a4c57a4afb8e62354a0d9c3a70b5e06cc3a68c8f16823192089c5cd0e9e1d4c319843b0d0e1d8c03b83b5074e0a64089801d00460bec4c98941044d044e03b80d90d0e0e9c1d787530e9e17341dc8253067a1d8c319842b00961d441da80ef0016003c5948941040e083412485ed0c220fdc1e2881d0f9a2f440898d02928317042de83b9076a463c11f8103083e250457d4b2980ee012c1708baf13252bee3988d58959718fc2e4411380961d4c3a883b9076a33e408986110e62104406c8023047d1d8e3ed80770b9a1d3c3a986330c6a2bec5f381e91a5a095421583b5074e0bd43b18d4b0d12356c3a9874f0b9a18d412a889b16511d8e3a8874f0ec612c425b8d5b0d6e0b741618be28ec712341e487631032357484d868715952f9e0258d1722ce2eba5f1c89519f51d8e1e4881d10321fcc84d8b710ec612525f0c1031aa9))))) (q (q (q (ReplayFast.packedGroup 6 0x842208c9b0fee3484621805d198605d428c8541188e3492273c1c70382070c12584e7017a1094004842b02e6268c66187f700ba310a273c24b038e07040e1844109ce268c3fb8c4300ba330c0bb854108b614646928d211936311e26c908689cf0a0c68282710b7e16c41d981c70382070c1d281c50856116c6908c471886017403380651986250c4a4874d1a4a326c17984e709b204844fd4c4784aa071c0e18265010e33a40068c46824b09540e381c10182110409249a384aa33a40e381c1134611043bb80c1017a34141388019188f304461fc21303de2ad655a87ce9347095467481c7038a049413882831a0a268c3e3903f207607bc1d3820d042634a4608805707ee10441e98d20934709540e381c11346348461dc02108b602f25e0c26d1885268e68281c7038a075410682131822015c1fb8bc0824b33a41d981c703820edc05d80210032007c64d8d21182208fc6828213024a1f1c52741258382071481f903b07ae07c40928127134530de0e681c919d130ce0e381c50036003c0284c2f8c6a18dc1af856b8ad61cb2615c47d0cc20aac3424c2787fa17ec1e98c23a18221ea60fc5e907e1306e2e5863b182f18d4607c4830d09301e14282528b2316440d74c03825e0f5c5ffc7a110512fde2818bf58b1a17125f9c37f0b1605c40d846c3a07640fc1ea86c303e12f760e582e717b92fb60768beb8552093a5f4c5070dc52f9e2ef8a9890230c8c408460795ce09620c1c06d03050e1e2c783870e7906ce10d85fd036607c225ec60709792f8e0c78be1802604525b4cb69026d2f463e188630196069a5e7c5d703c12f3629f842697970a144dc4bbd849e0df41284baf8bbe19fc3374b9b8abe15942564b7b811a021c15780ea96b319fc31b489d8f121e64054889d025d00ee01d8b588a5700ec295452580761492239c03b08e5171601d85c4877b00ec1de4b5f89ae0f425abc68505562d36130824e968f09c412586550cea18d25a0c03b049e081c1058261062a0ef259bc43b1c9d2cc628c84d4964f10ac589c44108492c46193825295f709d45a84a2394462a2a05bc1cd016d283e0a68a0e95ef016c85c4af5a1ba075a53fc58306f21d9a4ecca7f0791267e4ec8121133d290e4e781231335290650b8a7702962dca2a1c0f30a8605d24e5c9cb1486054c5204af38676094256dc20d0bf929fe0e49142916f072c45b4a6d843607ba07ec1cb09be0bbc07e4a6385ce40c2511cb890296288a525c0130111289e3c480a6937707244dd49ffa0c2075a4ddc693168e075a4cbc4b7078d264e01182088ca319441dc4977a0ca250682a903085fb0bf41e3493384e2093a443c013031203bc08e48178396201e840907a8f5f1cc453f475389b6265a3a8d06102d91d3e02f87ae8e9b150421345c194c6294c09289a68b7b1bac53645b7899e0f422d7c02307e5129634585d089470bac443430f80220c3a1f4c4cf092d0ee639886c6876b004c1d7c0f121dd0e9e10a81ee861f08ac0f14299a1460afa113d0bd03dd06ce852887c8227092c389410f80364642082c20d164d036600e8ac680ef07244c9403b807601da039c97907ad012e59c8428808f1b44363403b808e044c11380d9009601cc2ed810f00760fc41fa842508520fdc267842b0c5e14641e28251103a206419387f321361f6c5798cf4807716dc2de80d90d1e043c26680730bb6174c0238113044e09c4220810504aa18bc125830f084e146402587510e9a06cc14c8b111a9633d46a38afb0da21d8401d8697179d0a6644483ae8367012c0d984b716221f2c444829902da0b245bd89bb1a69041608980470b6e16f406c868f021e133403985db0ba61d4c3a786390856108408283a6875f17240e48298874f11041389197074e220c1da868f075e0b7c3a88299077201f46aa8d4b166234b21dcc7511aa635645988d34874f205c81e83c9096e06ce6a5861d1aa5043e03985db0b9a011c089822704e206cc22d844112ee044c2d783a70946222444187f907be0ee40da810e87730ee466a8cbd19c218740e490c687730ee400081c9192a31a40cb80a8877340f41dc861d07d232b2251c45b088225dc08985af074e0a640e481b5021e0ee403e8cad19aa0fa602c8c7e877332e46708059191d043e2a080f302ea043c256429999f601f468141b380e6174c0238113044e012c2e085bd07e20fd4214841f09464642039c2990b6e16f406c868f0366133403987530e9e18d412a86330856011c089822700960fa41dc83c507920fdc25b83f11aa6108408243b9877203643a787530c6610ac31a825500e606cc2db85bd0d1e13341f4881d10321f3484d816d059234d469384b715f204121dcc0d90e9e1d4c319842b0c6a095403981b30b6e16f434784cd00960ebc1dc83e9008e044c11383b5074e33d468084b7020a0f24210881907ea426c56d43e98e9a1b9c30e83e919ea12dc39883c91266450a1f4c7510e9e1d340e485c912522bf483083c902da12dc34a869715f62fb20d9c0730ea61d3c31a82550c6610ac06c80470226089c138804b0532092c2e8868b232e0fa4220845b084206cc1f983f722a2340c69a82c9078a43740b641b3a32e1a2c2d783a7094a06d40bd87a70366201c423c61d0f7d0fa61fa84a1085101ce3a9874f0c6a0954319842b01b2011c08982270096) (q (ReplayFast.packedGroup 6 0x7340e48f9f08020f1a488c8252136207c42e81c9039a072c7c681fb21da3e6c1058205000a002400d820d064208d418d8db91f3e10042fe86d11f46046c25884c709263e72486c1c9039a07ec0e58f8d096223a40028009121a0814190831b023524360e481cd03963e3425888e900460024002890d064a0c7c08d490d839207340e58f8d0bc63e7c2e785cb121a1b4454f8fa2921b24bc5cc893691d307ec0e681c903963e34101820b041a08d4191831b0466172c2e785e91f3e1ae46dc8f9b1f4610041eb86d1184617f2111c31518e107ee0e481cd03ee072c7c68223050631f40e481cd1f3607dc0e58f8d0446231c141801f178223a40fd820718e20dec01e490b8b0e163425741fb83f6093c1c38c5d055e0ef2474c8c7039a07240e58f8d04460a0c00f80c308820b8418a83130632081c77f85cb0b9e178c15e84df1f3e207c0ee86d1208e3e8c35c84b1104d2396141801f0bce321c01e4223839a07241118efe8cab178c54c4647839207347d08fa50e7631e2245c53f15590e1e1298355049d088e1c381c9039a19547cd88c70446137c48143618c46093a15bc285049d062e199818a844707240e686551f363a940cb8f4705420adc111418b831605ca15bc1cd03920ccc463825106c205dc28c8541188e3e72150c1cd03923a940e58f8d0882111404c80a31f420a142f3866f084a239424182b6844707340e486551f360b8411184df07ae2ffc0964223839a072475281a3070e19547cd82e1024624ac1eb8825030a088c138809711d611fc15b89350d9a1cbc13881cd0392072c7c686750c8e3e842f3866c844707240e686551f360f5c41190df070e3a946758ce703963e340fb80010b8e2444053827b05020a140fa83bd1f42242c1898b350542088c4898347067e24341258920870f07240e686551f36072c7c685c7099e0e1c1eb88231106122c13882851f42195c47481c9039a3d1c46387311f4a2b262a282ba8f170ea417b42238392072c014830d0f16088a474c001039a072475286551f36133c1c383d71046437c2458271191d122e0e481cd0caa3e6c267838707ae20940c288e905c2072c7c681f70916163456485e70cda094c127837b06aa0ac41de831506260c5c10384ed000a0024281811a95930b840e481cd0caa3e6c267838707ae20940c288e90916163484d846304a611e4127837b084e0d5428c849715923e72245c1cd0392072c7c6890f091524b611b8bc6921f179c33948e9899e0b8454d43878392073432a8f9b1d4a072c7c68441088a3e8414285e70852094c339870d070d122e0e681c91d4a231c7d0844507ae243c4808825012e061447486cd0c8e24b424582b7856e26e4074479b8b1a118c2dd8479179a139232ac1cd03923a9417081cb1f1a07dc32a84cf194232947a38c7d04e232d42208eff0002065c09780a921be1e6a65accb50851329626781cd0392329428c8cb9092e15047ce4cb990861fe40e681c9194a15147d28ca103963e340fb8c7d04e20a147d08cb5088201f265ac023084a307c656c5050a4932960e681c9118e329415d8fa499531a240884ca5899e0b840e681c903963e340fb842908b231f42208fa104e21cc403e86cd030a2212650c5850b1a10a264ec2850fa119560e681c90caa072c7c680230bd2115c1fa4c9984d63256395863485770cec15d490784d6238e19a82508cab325428c81cd0392072c7c680230bd20fd422083f308f63a9446381f70842116463e827104f60a040fa86550b8a14c429785611e8e3e9439f8eff032e1d3c48386ed121119560e481cd1f42072c7c680230bd20fd422083f308f63a940008511081a103c7cf8db901d6195444483df014e031c5258e368cab07340e485c70caa292c71b80c711c617c44764a4b84da292a64ac1cd0392072c7c680230bd20fd422083f308f60fdc75281f70002109c2158c7d04e20f1440a8789014e10dc2e2840f1b72031c21d8e36991f02a40cb8efe98fb17a40118c7c990f081c63fc24f06f60c546364c7d840e0c54129837b18e331c41294c758e623e92634c5950369231e63a8c69039a072446381cb1f1a094c14081b498f31cc44984c6998d231d62ca858b085131a61bf88c70369318614285e718c2301c632c37f036931862ca85970ce5231e0e681c903963e3401e81c9039a07dc0e58f8d18d231847d0820d0506007c2e3832718ea08d4119832306360c547cf8db90416172c2e785e91f36100463c887b118e319263cd0c10efa0f4c01a8441018a02fa63ac37f039207340fb81cb1f1a31a41418c71849e31b61568355077931a60e681c903963e34141801f040e080c2f482e1007a3e6c0ca81c9039a2fcc77f84df09aa300a632c5fd0da23e8c35a871b0e4e3e9439886fc98c30a0c2f3803d049e1e341aa837f055a0c541de4c5da1f6080a62cc25d049d313600f8bc09897324c6028c37838e071400d801118b107de61b81f7038e070c0e281cd0396005c62581171a0a00240778c9b1986314c6378c4d18223166115805098a7071c0e08bc0989b071c0e08197018e2382625c1c7038607343fb8c4283ef07dc1338c3697830a0c05d41f7986e07340e580170bb6079c68280170bb6462c12781f703c504960928c6f00b62f024d1d0790929139e1fb8056824b071c0e081c309ce02ec06081250012) (ReplayFast.packedGroup 6 0x35a638c1c7183f10ec5254ac5958a2dc25ffc3b3074a0bda519c4b1023126be0e081c5146604844d74bcf896226ce161811892fb071c0e28aa1136600a44be4bc7880e0ff460a4bc1887618e438484269773006c1198057062e0822478c47f11e1050e119814300ad2e6618d8313041124d620386d1078e24d42fe42d987fe03f2131c26305b12dae208801d07e12d8602880550912186a5a3c9610242251a59ac5d316d52c8e02a80510a0a12242e24ad5888a1f4a27ec2a308ee13f2277c3110a0204e459180dc89d713bc2d584ea953f0c5415381f5048d24fe2918494927b142c28183f29277109c228845716f6158c2a34939892624de83c83c6926b2bf443d493188b61092497c8c7160a1a12495c2ab1856231c47449278bc61852492c46108491b7628386dc92471de401a491f89b2124a48ec4b1022d246e0c48172923308241c183130075245e16983bc922b107c1f949138962046a47dc1930231106e13d824b08350976128825304c6097414083bc883708b42eb824f04a2106c5e78281062623ea0f3c26503cd244661590e4921b099c2ed863692131584319490584ce078a0f3c24f04a22ef40f348f1855202c407442a1896e0a4a072c0e504ce0a8407281f70bb623c447b8ba492070e2c1c0825292030e0c87d48ff871617ba47ec59307021cf2479c42508520fc41fa88eb8b0a32b2426c2670bb618ea0f3c01504ca213447588f303cd23ee1a983bc91eb0014128824f03c6079c477835311e923e631a8c2b049d23ce1a988f291ef094412788f586fa23ce15383bc91e3039400b88ef83ce0c6c0f148ed880e0f12475c265002a213418d81e68d7f002455684ad0a0613b2150c0e504c61afc15082d891d3008c60f48e7818e00d2463c4870d09171e008822b0b8d222600f85e7051a082a442cdd710470ffc7f646bf8bb60392307c18f0119171e0f1835b03c9106e11685e303c6001410443df80460fd2150c01701c907f62c9873e83f71de43c3412787fe0f12072c8c7039a07240e58f8d03fa09c414282831f423a94474841b01ca00240118eff1f360af40cb88231e8e220c03e8fa5067615140bd40e583fa07340e481cb1f1a0a0c75282851f420a0413d81fb03ee171c15085ef024e0f7c39885e31f4a082411b82351b720ef419a825104d238dc07280c711ce1b1447545ef8b262ee21efc2a103f6049c2f783df0d821afc48c45ef8392073415081fb03963e342f7891911f63e6c2f483f316c208222f7c1cd0392072c7c681fd050a3e843988fa511d2106c140827b03ee1b1448383bd064a23c40908efe824f0a840fe88e9083607240e681fb123e24e40938efe87bf247449b86c5127d0a862e381fd039207340e58f8d05060a0413d81fb03ee16345dc860f0bd20f6410483df1f4a0a844428f9f1856222448383bd064208cc6dc85ef124a23cc01588ed08fe03aa2f7c5ef124e1b0448a4889923624f4360893a910b08d4323c90707790f7e0e681c903963e340fd85c70c1e17a410483d903fa0a042c68bb9099e23a41418ea5050a3e8413880010e6201f44938889110a0f7c0c280a70772191c11b82351b7200ac47a879b8a12439a323c1c9039a3e7c61585ef1279183e26781fd11d207240e681cb1f1a0a147d0828304e23e6c3cd83d715aa3e922e3c1fd11d207240e681cb1f1a0a147d0828104e207ec2e389170c8e183c7cd88fb07ae24ac41188830cae1cbc360892f0a0e0a842e585cf0bc61b743938b470e250a8628382a08c1f07f447481fb122e07340e481cb1f1a0a1414085e9183e08241fa8ca10e8224c4360892f0c1e0c8c5f448e9839a07240e58f8d05063a941428fa103ee11042228f9b11c3008c2f483f5194232d220dc8c703f623f40e681c903963e340fe82831d4a0a147d082710002171c48080a907be222432b807d0d821b147d289051206141c3cd80230bd20a86104832317d22a6437041fd839207340e58f8d03f643b47cd88fb118e07dc47482a107ae20943ce88f7003e006c7528eff1b7207f42f38c07049e081463682ad07020cdc124866d1e8e106c306819711c223fc015812a83fb07ec0e681c903963e340fe82051f4223a446381f704a631c44778381067231d448441fd839207340e58f8d11d223dc00d8db91dfe007c75281fb21da3e6c47d82a107ae20943ce882321be231c00081fd11de0294095802911f123be0e681c9070e093c1298fa103963e3447488f71dfe007c75281fb21da3e6c47d82a107ae208c44181f7032e3d1c3e883371f4a1cec1de873100fa0abc04b88ee91ef07240e681cb1f1a07ec8768f9b11f60a841eb882321a6231c0fb85c70406082c2f38253049e31c47d08327066e0e0419c8f471f4a1cc448487030a32053421387a711ed0a860e481cd03963e340fd90ed1f36231c22082a10eee006c752820b088a179c7d048e9839207340e58f8d03f643b47cd88fb12420a8447448fb839a072426f8efe854307240e681cb1f1a07ec8768f9b118e11043bb8ea50542111447d8fa10136179c337841b11c123a60e481cd03963e340fd90ed1f360f5c412909b11d23e74486849291d307240e681cb1f1a07ec8768f9b07ae24442f18f9f124236e420085e70b9e207c823891311d2002400f84ab095a161427685bb0a0a118c4914921803608cc10149138962))) (q (ReplayFast.packedGroup 6 0x1ff460381c1038605dc66984d50382070c0bb8cdf0c3a07dc3df46ef8382070c0bb86ef18c634041298271205d1bbe04781c1038605dc0f48cdf0b620e9439e83b70852094c1288427088209c414782670c62116465d8cc71ac21bbc5c986f10dee2f92377c6fb0dea1bba817c1c1038605dc12882671976334c01e8cbf19be1874214845b0882331c6b0c1f7038e07148638743207e083410983d309ce30226aec67f0bbe19b26adc46108513566151867890d70a8c23b886a9aaf1cc43664a8d8876109a379c23b03c516f62de86f30dda2a322dec5bd14c935563fd833097a72f4c4244773a29a04ea0d0c1a108ee0a8c3b3839d03021dd40808773032e04da0d0c2a3034131e6151850106220d446aa81a18342066c63c4d5586a2156c23b82a30a020c443b381990085354e0e08a6503860de41b880d31a8a2cf26a7c10109fe34f26a5c5bf03820c341848a3914a21abc4084d3f8b7e0ecc0e088d50dc21a3c3558d3e9a1716fc2d883b3074a1b8c68586e09a8f07040e1836906de295c4e2cd4501a51c8618689c489fb07040e1814b1a8a034c0e3896308ee0d0c2df83b3036e13d43718ac31a562a2c2f6868f0e4223444698b6510c61cd427e4d458b7e16c41d983a50dc6342c5614d438b620e943a04d3f8e422a2a69ec02b027528ce0e181c5146534e635686ab02312716014829f138934d6013841c9a631abc50d4d2d838e07044ad82a314cd28360e081c314d205345064a0f8382070c5074a89838e07044ad847708d6299c32e8a60933b07040e181c5133a05344d34a219442052c5444d2b8296156c54549ab8382070c0e289ab02962682512c121060628940d44d278382070c37c86ed144529ae0e081c30dd6283e5078a6a9a4733ec41483d29a3f24f42e24d1b871619943a0448780120fc41fa83f7099e24e2240c41f090e120431c491599f2245268bc1bd037213640954d138f62057a0b3c1671a1f158c0c94d0b8e7a2f9c3a04d07863e1abc37242af855e03b2681c05f00053406145825299ff212c24b4b55a25e23ac5aa4cfb8396000a67cc3f308f60fd2670c459084a33843374cf5884e11e42144cf188661d32676c6870e4e1c5a675c4070442229c2fd8ce790c21f1a665c659194311f43424bf7850e09f41de4169800e05a404642578b5616b412b4a4382da1eb415f48f58bb623d250ac4790d162e6c3458aad17ee12b24dac00d208125fe09e80508b431a1c39385d90e2e1c4c2e8838b0cca16820d3c36d066228540d3476b9086212c81d84e58fe63322195c3d720ce1242000c00109ca110419585192111019e138807c80030cac000806712be339466581c10386071428c80ef02e60c9c4bf81190962125442587f30ed62d8c618497f99ca070c0e08173064e332c16182bf0fe2428424b876b09b630c24afc1c703823132033c4e50842323a000c4e50842071c0e1897f12623284272842112620edc1d28459051e0cac1d981c70382070c0e280010a32323c1298ccb064e0bcc6738c2d18be0b9c83f89b51486048c033806312bd26d60e181c5136a019c4cd4ce780b6339c628497f89ca10846478d0909ca108419583b3038e07040e183a5038a000428c8c4900ba331c6908ceb02e60c9c179897f193d33ae624805d01de331a4bfc2e720fe290c033806312fd339e02d827516a20b9c6184ce599ca016c02f8c3499cb30b402e8c62994331ac02d8ca118793386314824e999340dc660cb71162309c45884bd9801e014a542c5e7050a19ba3b5c05b0ed513965e484e4938307040e28b5d150a04844e049478c9619045ec45f389b61db2272c32b038e070428c84e5065612342df85b10766071c0e083a5128e016c62184e905ee30c426d82eb0be51ebe30e87ae928f0cac616876b98de12342df85b10766071c0e183a509d2317c17b84db05d63302272cc4d199a3314060827119c2135c1d283b305f612342df85b109ca1dac24b8843207e40ec0e381c507aa3324602802d005e251a664c1c7149230f46068cc9005a2602670c3a507660bec24685bf0b6213940e381c31892327c68484db05de33023b5c48d0b7e16c42728ce1193e342426d876b03dd33861d283b305f6071c26b8497108640fc3cc903b03de30f464b8c0d19920f544c0802b0259337616f811899ab0fdc1e24cc9838e07040e181c5199129be1938a6e99a31364173876c9997310c02d8c6e9993267c0318b46998b071c0e090be995b32b41208011082a014a65ec0ef199532b62df81c70b86071420a8056969f071c0e08cbc865731c42d883b3038e07041d683b7074a32b402f805d185a2d3c6668c4d0a7e316c39e832b18a232f6145846101810cae61e8c490b7e16c41d983a50e6230c417d84ed05de0caa656cc71038e0704656805b197a33346268cc90a8232fc66385bf0b620ecc0e381c3074a0bec2768c9105de3312664cd371a4a0ecc1d28d0d05ea0ba46644ccd838e070461d4cc98b7e16c40e381c3079613946518cc589be33064c0806313f532f663b854118c517ce2f98b4a990f00742df81c70b86071420a8c8700ad32e685e81d4996b34dc1ff8213158132b61d983ad076e0e945a785411869329666383ff1811224e44982be9943004c0434c8f838e292a643c3b3076e092400d824098f304dc63ac9bf04b52da61c7839116d2) (q (ReplayFast.packedGroup 6 0x52c4b18343135616fc0db81c30b861da41dd9113073a2d9446a90d90202353c53881a10e42036c0c087671a561564520813b0c4a009c50f841f0bda03ea0c0c17701ae052c0e08a3914e2071c4b183430b860edc2cc81810cf2287c306868503a6288c39185bd0cba197c36a8a7a83a7071c0e0817701ae052c4b181c30c4e07fc4e54181811e07040bb80d7029616c40e185c3074a18f42238a7b08c60f64541857d0e82034a06dc1b701ae0d0c88981a1077623543b48b650f7a071c0e081770296258c2d881c3074a060406d859900d601b44e58a410c6218a45118a1f0e46356437385bd0c7a1cfa0d0c1c7038205dc06b814b12c60d0c0e1847108ee290450f8629139601ac30340d782ee0ecc0e381c1036e070c2e183b7074a071453289bd1312074c06b81df073627e43a485010b4e33b452980d306f2160c0d08b850b4617b4342863d0ab62ddc6158aff052e025c3b48a250fd2230c13c81e905e9156e0db8177038229940e38989038a26f41cd89f90e9214040ef81d30386169c6768a5301a60de40d08b850b06035c235809903020a6c57286271446156c43188d30e4906063b487670f7a060406d45a7838a26f41cd89f90a021d240ef81d3038e26240e08a6502ee06dc0e183ad0b72169c5c28c79054611dc0d08b8906f206740cc837506e21cb406984ef15fe230c3828027005200ac5598b6d097a2a7a2d3c1c114ca05dc2d881c3074a169c1bc837501a62bfc352c65f0e81169e0e289bd073627e4280874903be035c0e981c7131206dc0e185c3076e168c2f686850b4e0eec3dc88d515ca01ac62b808b0c4a288c2ad87248b4f07144de839b13f214043a480d703a6071c4c481c114ca05dc0db81c305360a5c5728aff0d4e18a432f8a2316e6034c2ad872508e2160c3b145a38e92169c36c8b891176189c1dd829b15c90e6e0ef80d703a6071c4c481c5137a05dc2df83b3036e354c1cd8bf90dca17b407d8b8510aa18245598057005230921cdc1771aa6077c06b81d3038e26240e289bd038229940db81c319da294c069874507362e1415181a10776167427d88d516f21c943558b88873707040e1817719da294c5c980d283bf035c0e981c7131207144de81c114ca05dc0db81c307360c0c1888309118627e45928d4501a6160c2d186ad0d5e288c5bc855b09f61c940ef88d300d601b44318ae5148211dc3148b848b4707144de831113f20c0c46185bf1585035e0e289bd0b7e1a3c06b83030622230c56189f881af071c4c480d715ca0a6c0e981c5137a05dc0db86a50b46167428081ff13f20f846a9839c8d4b0eb42dc868f10b22e2439681c71312035c572806b053607144de85bf0b861a945b687b70b3e15544c28b79004e00a4559841f099a1a2c25e47b7838e26240e289bd01ae2b943528b6d00d60a6c34781d3038229940bb85bf036e07fc1a787b707c200a44df8ab3026e20440cc89f90e920e7242cc1c71312035c572806b053607144de81c114ca05dc2ad8be513f21404188885903322da25f2c68f038e262406b8ae505362f945c2874703a607144de81770b7e0ecc0db86e51aa621543048ab316da0c346a7839c81af1a3c0e981c7131207144de81c114ca05dc2df83b30d4e288c3a3855b0f720e6414f82a315662e1442a862913f22dcc280847100da035c0dd87b7033626fc09b47b98d4e288c2ad81c713122f945c2862916e611c40368349038e26243538a2317ca2e143148b7303a61ee40c34be58ab61d1c0e981c7131207144de81c114ca05dc2df83b3036e070c63c847713f21b946a985ed101e225c44c8b650eea0eec5f283031566230c4088d4516da034c27f858310b51a9e0e981c71312189c3188b8516e601b42ac86a70f72035a353c1c7131211dc1a4c8350861074e0bb81c114ca05240e38989038a26f41ca8397069a05fc1a4835115ca2c945c48627170a1a9c01481d315661a3c3f746a7838e262423b81c5137a16fc06f89850eea13ec280889716f227e433e85ed1a0d074e5728b25038e26240e289bd03ee0ecc1db8027005200ac5598b6d2172076c3e5824903a612f43538cfca05f1c94238876281f70a8c23b80fa9ac3070c0e38953141205dc14d82a313d6189c50f4b878c4a29aa419c47100da20344198430967b05dc59e8ced0d1e07040e181c514a6034c69c81c1038627441bc8579038e253c4ce85bf076607145078a6b0a9a1c7446488d111ae2d9439c863d0dc617b44078a0b0c1618245c389e4967b33b434781770b7e0ecc0e381c1038607140a981591292266452980d30df215dc1b78a8713c20d1438f88c911a2235c5b287390c7a1b8c2f6880f13ba182c3048b8713912a1e0e281c31a71287e0e081c3143e052c543498b8382070c0bb85b1074a1cf406985bf07661b8c4d581c7038a19fc305860900ae308459e8029005e262a610c1c10386279c0a58a3897cb00a418680df02fe0eea5c9c5bf07661b8c0e38989038a26f433f860b0c122acc5c3c05700522cf661487311841294e2d883a50e7927e60bb89f9170d288e0bb81c10386288a510d06903e127e60e081c31441230e0bb81c103862cf4529814d13f11ff631588c28f7f17bc38a417782ee10a41298251084e18c438a86ef8cd2350a26ac5d30cfe2cd46ae87050c6505de0e081c302ee13543778cbe89ab) (ReplayFast.packedGroup 6 0x299a0c3c06d02ee03440a681c102a629a40e289a7038e256c2a783b3036e070c1d28a31061a0a7c01481870d1e33b45298a8701a6283c3a28a6b06a21c9461488d507760dcc4618c3305e5061e0bb806d01a2054c0e0814d14d216fc1d986e081b711dc23a8a670c122972068c06d02ee03440e081c3141a05644ef40d180da16fc1d98b3d0dc101b60bb85bf0766071c0e1806d1412254c06d829f0546279c50f80d113f2182c37140d180da036c0bb81c31412071c4a982a3143e034414f89e7052e27c41cc81c113b607144d083b3074a14040c38139024244644fe418780da036c6b08a230386071c4a9829b13d605dc50482a3143e18a450b8557072e1e9413981a10e4506060cb819f0d7a04e2068c1c3038e254c14f89e7052e27c414d89eb038a26841d985c3076e009c01580d1019a284c3068249048e1a14137828d1859036e0e081c300da276c0e289a1141205dc0c381d3032e06a41ca833f13ea06044fc8501026e070c036818703a6023c0e089db038e254c04b89f1013228641a18a0903520cfc4fa818113f205dc1a089eb0c4e287c0698279033e036c1b687a30f52235c5b281f50cfa17c461041a98382070c0bb806d030e074c4ed81c712a6025c4f8809914320d0c0698745032e28241b681c5134216fc1d981b7065a0da44fc81a904b626fc09c84fb0dc21aac50d43698a020c4453a43438b620e943348d1b0e7e1ff4213432d84f2070c03681c113b6071c4a981d3012e27c40bb819f011e061c504815506da07144d081f70b620ecc0db83b7004e00a401589e7142642e419689f90e920c44322825b11ae441c1a181f501a61c1468d84bd0fbe09220fac1c3076e0e9439c86c10c7a27f40fa828e84f3070c03681c113b605dc504815503ee09e20e9c1c300da28240bb81c113b605540fb81d304f31b9c52980d30dee053a0e9c1c300da28240bb81c113b605540e289a1038e254c0fb8279004e00a44f390b90f96074c1a0833f13d607544fa880503b600f463341d3838a070c03689a1030e071c4a982790052279c0158a13065a27e41888749141205dc0e089db03ee055485c802706da16fc1d981b70b860edc322825b11ae441c1a181d30e0a12f420e8247049217a43ef41d3838601b450481c113b60db40e289a102ee0ecc0db83a501a6160c51281d2868707140e1806d1342279c509832d13f20c44280887b141207044ed836d02ee07dc1d685b90e5a1a3c52986d901a6160c39c8acb0bf50cb60e281c30b7e34e44084279830e036c0e1806d141207044ed836d038e254c2df83b3036e03743ba827913f21b840d484f519da27d45fd833f073909e60e181c700da254c06d81c113b607144d083b3074a13bc09081d385ee27f20d4c1c5038601b44d08309030227d20c3c0db038601b450481770382276c0aa81c712a6288c0c38557035209e40e980dc84f307140e189a1038e254c0efc1f700562a720e9c1a1038601b45048a23068a1d1c0e089db06da07144d085bf076606dc3c7877504e60e7438f83110d1e1b844fc41a983521c540e081c302ee068403689db032e32da0d4c1c3038201b44ed81c712a6074c50c81a9012e1bbc4f841a980da070c0e98a191446061c2a98a1b038205dc2ab8a410b3228241a2874701b6276c1b681c51342071c4a981b7144a27f46a289f906221da41ce87bd0f8603740d480270056048c5098a1d07b220220e9c1c300da288c0c38553143607040bb85571482166450483450e8e036c4ed836d038a26840e38953036e026451289fd1a8a27e418887690f7a20fc06e80270056284c40483cb0891061e511818703431b9c2d883a50382070c0bb8a2300da2824376873d01a5061e0e1806d14120d143a380db0382276c1b681c5134205dc2df83b3036e1c8c46988d507760c0c188830913fa27e44fa8d4501a6160c43184fb1a621b8206dc1c300da28240e089db06da07144d081c712a605dc2df81b70b4a167c238847708d6290450f8a190c52189451189ed01b61c8c46a83bb061a0c0c18889e713fa27e43058bb281b705dc2d881c103860e9437386ed01af034c32e873e80db05dc0e080d71356052c0c381a101b60e441968d4713f214040368a231a56047c46789bf027605dc06b814b0382071c4b189ab030e068406d8391065a01b46958a23023e234c6a78a7111a22d941b58a4d06d2295c013802914722a7c2f6860d101e287a036c17701ae26ac0a581870342036c0e081c306de034c1b58a4d06d2295c0e389630686074c50f847703be272c3188a7700da156413c82f5912e20dc2184279838e07044b184770b620e946ac81ff8c7a1d020efc47700d609643f18ae70eea223c06f867d004e00a42f68a9f1471074e2d883a50d4906860e381c102ee035c0a5896303861d2c3a38a1f151618943138a77011601b45f74187838e07040bb80d70296258c2d883a5052e0a8c5268a1f0d4a071c0e0817701ae052c4b182a3143e070c14d89cb0c5229dc3138d2b14460d0c2de811f11a60f840c340db838205dc06b814b068626ac0db81c3075a16e406d859d09f6140427f8a8113f229c46858d4b01a60eec69f86e71a4e1aac39640db838205dc06b814b1356070c06d830306220c2452b89f914a2351406981810e2a349c4c584fd143d06062df84f481b7071c0e0817701ae)))) (q (q (ReplayFast.packedGroup 6 0x1b44ce81f7038e07040e1894f13a2055c04b802b0136152c54e409b80da05dc0e081c313a207dc0e3894f133a025c0ab90b9005600a403c8ced14a6034c1bc85790d1e034418885010e9206dc04d80d5117222ec43183bb08e211dc5028a0b0c5218944f640d590f60c44280874903ee06dc36c85fb159621aa04dc1c3038e253c0bb806d133a025c0158a03005227940e089d100f233b452980d306f215e406885010e9206dc151829b052e035450589e913de202c431860d0c4e1f744698a0f060a048204bc1c1038605dc03c8ced14a6034c03689d10af2071c4a7868f01a2267418885010e9206dc04b809b1416035c1cb829b13d218a43138a05205e283a06bc1c3036e26740e3894f038227442bc809b14160de40c38471023e2e1c502409b854611dc0c3409782ee01e4676806d0a3a146c0858d5080f303440bb806d133a0c442808749038e06dc0e1809b0af205344a780d714160a8c23b807913d2025c0c3854d0a96283c3188a04812f070c03681770136053403c89e9038e253c06b8a0b0af203444ce85010e9216fc0db85c3004e00ac5018097141e18c4502854b082e17b420f409780da05dc04d814d038626740e3894f00522794013807913d2035c5058477054615e406883110a021d241d981b7076e153420b85a901be17b41dd82490696076c4f9407980da05dc04d814d02ae267406e854b030205dc03680dd0a9a283c04d814d0386071c4a780d7141611dc151815701a22674188850103ee070403c8197012e026409c89ef140e1ea41a18b6501a619e431f814e8303070c0e381df129d01e60e381c3129e11dc151807881bb071c0e1806d02ee026c0a6894f01ae282c23b82a30af2055c068899d062214043a481f7036e074c4358417101616a443189e50bda1f743cb80df073a0d1c06e812113de190c0a740dd83020372090c06d02ee055c068899d062207dc1d983b7004e091c54f90b903d2230c3f88121057e0bc206fc0d102ee01b44ce8501038e070c04d814d129e035c50584770e9215e40db85a90f2e105c2f6831103a62794151819d06ea0dc406e89ef1186009c54f40d7838e070c0368177013605344a7857901a2267418885010e9216c40e081b7074a096c06b89e5034216a44318797229a234c13789e90536037c502862503ea283c4f686e70dd61d9c06983750e7e197c4f7426f84b6071c0e1894f133a0c4428083b3076e189c507830513e6076c09d8027005609243068a0281bf071c0e1894f0b7e170c14d806f01be009c0158a030c1a107a0fac25b038618a431289ed0e46283a0d0c06d02ee026c0a681c301ae27940e3894f01a226741888749038211c42358475140a281c50186290c1a27a40d0829b01a60de40fa811e81af05dc036814d04b6071c0e1894f0af203444ce83110a021d242d881c1036e0e940e9847108d628145038625141e09bc37386eb01ad09be0a681c3038e253c0db899d0af2096c0e98471140a1894507862913da00a414f811f0e46066446789bf0271096e0e1854d0a96283c3128a0483a700a414f8187830216a43cb80dc823f071c0e1894f036e167c2388a050c5218944f68a0f07762354391409b81a205dc036899d062214040e381c10386256c4e8854f013628c40148187023e11c423b8a5f14ce18a44e5834d00d60d3a0c3c1c1013628c4068806d02ee16c41d2818715121d020c3c99d0382071c4ad8029038627442a783110a021d242d881b7074a1dcc44c85a90aea29840c38a670cba1d020c3c5f1101d026e0e081c712b605dc0e185c3076e026c696829b052e272c522862914be11c408f81870cbe1a1204dc06d0382070c4e8854f038e256c0688177133a0c442808749036e026c069857701b629740e981f5023e11c423b846b14be299c53086290c4a30ac4e58a0f148a0d3439183771719047e0bb806d0382070c06981f50aee27442a780d1133a14043a485bf0b620ecc0db83ad0b720e940e2886311a6047c507872d0e321a2c02182f709d217020fac3ad0b721b9c3968a6a83a707040e3895b036e17b430681d281b700ac23a8bd2813701b40e081c313a2153c0e3895b01a205dc4ce83110a021d240db80db013617b40c381d3882e299a0c3c5b1074a061a04dc1c1038e256c2df81b70b860edc0e98a670d0a068431e8a890cbe298440585a9148a432c8a687730136113c69e80270796107452e41d38b6206dc1d281a983fe21aa06dc1c102ee01b44ce80d10b620e942cd857514c2036c0d08a670e8207040e3895b062214042df85c30c7a11646ac88971132353c3b98d3514b906862e183b70cba1a1206dc1c10b3616c41d285ed01b619f453381878cfe1d0206dc1c10aea298429081c313a2153c0e3895b133a0c442d883ad0b720e9444b888f1a9e09cc52e811f0c0a283c39687fd0bde13543a040d180da05dc2df83b3038e07040db81c3038a03440a6854f02a6256c4d38a69030e068440886e510aa29742f680db14ce13fc3a5880f112e353c43183030aee271446141a1830e01b40bb80d1029a07040a98a690a9e070c2e183b70d1e33b45298a8701a6283c2bb8a6b06a21c9446488d703420e4c69687390c1618f434241a18d1e03440bb806d02a605340e08a69150e283c1a8854f0e4a23445b28187038e256c2df83b30dc617b430580db0cfa) (q (ReplayFast.packedGroup 6 0x167e231847f149511d623a909e8657136421d832a89eb15742b28426881308541bac2ef03e20d3e5908890842f13d410b839b0962173476984b70b3e3b3210bc4f5042e0d3c1cd85a5099e17341ba84091561169676684db1d0913f62c4866a869f13f41a7839b06ea2a34204cc730c1614a429985a486eb17342cf434f869e0e6c766434f869e1704769434f8c7a0dd41a78e8486eb0bbc249884310821e6481d88a5208e29cc0968a4903e222441e483c706ea13fc109820f08da09dc204882b0fcd170622c8429084a14642158491844a124227ec39b1d6913d610b84f509fa17ba2d3c013023513f627e85d31dc208541fe80fd1d1913f630586090b9a13f426784df17922a3422e85a689fb12c427e860b0c1217342e98bc9151a110422e83d7103e21742e08ed70a52004c07883c30b8a142408d460b88a610d4212460989ae2f2454684410a32421a303d0c1214218161eb85f18882012a2f7c4b10796173475e84b71d6e167e00980f10b3e0f0a27ac4f50ba62f2422085af07fa3a2417784df0a9e2c722e0c21507fa2d122dec3fd0b5f2efc1e345a98f6a0f1a2d3ce8718be0f0c29485a589821712195c427084a1464220832a8b47084c52781ef0a3b095449944f59d7a174c75c83fd078e2064433898f05923aca10bceaf042e0e6c75342178b9a0f2c10b84b1096e3aa427a80f10783004c2cf42178ba63aac3688ea30c7a085a17ac3fd02a5085e2e98eab07fa147440f904710ba217c1e085fd0bee1a6410b846f0cf2155c17a459f823612b4284859d8b0a13b22cdc53f179a285421445998aba17122c0d0610fd620ea2bec01d08220fca2adc2c914c5156607884d08aa70cec38c454f84e226e22a6c1d70d2a17f2045c2c90115152619382e12065148667d87aa8a3b174c5e48eab08821f4a28dc7ab05ce14068528b0d162240da27ec1c503860462045c16d04aa094419382a2801b022c00644f589620f0a277c7a709ab0944251cbbd067900361b5800c81172a445e489b904da19845e0400d88762a444dc8a8d04da022c006837d02d60cf223ac5191519113e13488e2889309c43394447865e148c3b644398872171220ec54700d9105e0778e9086ab23ac214408b87560d541ab800d884e1094006808a87bf439c87483bb8a120fb21cdc45917910e66425893e872f427c4ec83938a320e3e215842686ef10ac1b9c3f715390d4625b835086d7097c13f824e86d313641a8c4931086210481f904707922c9c1eb434f88b210a4212851908560a821a5c1bf17a10d0e0df883286831d1453f432d839a25da186c1cd09450c1630e865081f706fc07d42f1839a44c2151c1c920bd0a7e01086be852f06f42c0411f8536047a146c1cd1a0509e60e490b880871d2402140df8bbe037a139c5e519c1060e2ac818284df0a0462e425b855e2fb2122cc7d21d9090e13d8c5883ff11dc6ac41f7803e45720fac2450762090a0efc26711e9076e009887683a7239444441a9850a243a0a2c1c5028901e61c08078834317a41ef41878bc22daa0c0c5e90b5d05de2838ac282a712dc0a8cb0b09ae25e20a6c407078d04e623f80e8824317a42e840df8cfe184a06ec2851dc9036e2228275163903562a8843081a7137c1ea40d18ac21cb204bc3590e0e1cb2006c47f01d603a40068421011901e638685890e7d01b62d881c103860e940bb806d00f2054c0ac80d501a6034404b85990b3615d44ea80db13c20d1439188d116ca1d040e181c70382252431e865d1ab2277206dc1c1038605dc06a80d300da01e40ac815301a2025c2ba89d501b6294c38285d10c5a094206dc5b1074a035e331874081a31b9c52940978382070c0bb80d501a60344036807902a607140ac89990a02071c4a487490b6206dc1d280d7071e0dac4e680db012e278439188d310c611dc23589dd13aa197c3df873e812f03443a4817700da01e40a98159038207140e189990a02035c1c780d501a60dac4e680db012e1f941c981c7129216c40db83a501be274c08f80dd1395047e037825881bf18c412840db8382070c1d685b90a9a152c2a489e113a6275c6a186650ffa19ec39640d78382070c0bb80d501a60344036807902a607140ac89990a02071c4a487490b620e9406b889901b6272c1a0829b012e167c2a6854b13c2274c31289dd03fe19e204bc8d5038206dc0e185a90e46025c4f040db8386071c0e08949036e036c2d4847108ee274c31489dc81b707040e180de81af03440bb806d00f2054c0e081c5038605644cc8311038e25243a481b701b6272c06b80df8a9a152c4f0863113a5035e0bb81c3038201b403c8159036e03443a48153038e25240e289990622036c4e580d501a614042d883a501ae278406ec6270352277206dc34105360eea06bc0d102ee01b403c8153038207140e1815913320c4428081c712921d240db83450e460eec46982a30536218c4ee89cb08e218a44e940d582ee01b403c815302b203440e081c307660e9436082f7139d026e2df85b109d1025e0e181c703822524238847713a618944ee407981a21d240368177038e07040db81c3133a1404188807919da025c0a6854f12b6294c069857701b601b40e081c302ee01e46768097029a294c0698577038e256c2a780d1133a14043a481b7106601b40bb809702a207dc54e409782ee) (ReplayFast.packedGroup 6 0xe4c1784a1f839a287682480030856286e4258af9084d28662ee85d51c79285e2ec8f3a942b38944ce85d9059238c24a7c5d31c95206e40d81cd13f2253c4c590b900ba28142e98e1a929f1f5c3f889e9142a268c2ec8cc905ce253a50ac1cd0bb2285402e89411e2e1c3474689cf129d28564fc8a131c3e136449f4941839a13644a04a139c9e1c347054827896e209a507c05d2171206e07785d90ba6283c77a881b1df1283e4c589e912c63e0a3e1c7c3166205ba506c84f0a4d206e25b881b13d1282e2ad9069129128260778f4a940f03bc7b2480f901e10a2502c3fd137b430457e89bc9407137c1758c02940310a44fec271088201624fcc0f102d127564ea805f032e11043ae8c1308521ec412a851904a227d6193816293e711144f8c27500b127be26f812e93db04c4094443f8fae40da0b4c5d308762f24546826d152226e40b48587185610fc5e085468a0314043d549eb864e2c324f4c2c91395279e7b28ef31eb21c96164872493cb126c12749e18a8a10a24efd14313c5275602f89d493bb0b9c4edc21313af2f7c0eb49d59826147402c49d387fe049a4e8c05f029d273e1fe805f1a062a7441489cd88562c4c1e949cb8f961fc452149c587fa20a440e89bd87a62c9c4f149ab897e129a2b1c6cf0bf910fe003843e811b158c046470d8012235a339c4611a020a2c214870d0ce5269e85c89a3842a1f2c3eb89a183aa14741d3499d8b960024331499992060cf24a4c21512910c561058315040d262e26c8989a18242842f8c5f1106d261652387ec92f343145394977906e04bc05190368f4b21443d2496387fa256e3ee88252136207c82384d912a70f142158b39084d253e2e98f3a92930b9c0f844dd89ba0f124a0c9c316620bc2181c12b025e0c0c09d493f851a23d249bc0ef1ecd243e00188f59052212c30248e59266029a471c2e90f8905be26c90850fb9038600480e1209e02f40b783890b1606c246bcc530b960a0c3c681f718fe00f246ac7cd0fe6290a093cbbf024d234e23084290012340414588cf97e6030a465cf9f04363e322a6c2210a99230e2038221158122ee029805107ee0834560488f90861db4444c79902aa04ba43bc2eb233521ae17085a48a9309442a4820890bf311c741416f801210840b780bc90b3018410b47e387fe12dc3f1485587fe0f4a407c009101d20fe1ff85ae901f0384407858b0179203e004880e906f13641eb48338516093a415c4b706d120465be814c8ca3172484f8afd0ca1203e070904f017a1ff61c481b0852710a4212851908560a4a3f3c44117762a723f1c3c709bb13743eec4d907a91f0e84383d70a32207c50084268b4b0a14105439b89ea1ada10bc2170b4a0e6c01187c28fa7133c0d047c38b962e64548835305bd0e6e1cd85a48b833b5c25b8ee087370e6c2e047bd8782171422884248f7310a421285850abe151a3dbc45707811ed604288cb01191ea60048007082201521aec2df06ba045a3cdc31d0f351e5e0e181c701091e3e3be87ca8eeb10942c385468ee70d6c1a982508ec7247c1ff8936868306e41a0472585ce18322d2c00d0b491a9e3ad83d28c1b40c444a87ed04aa40ec55b824e865741f42494217842e0cac2cf80230ab228cc2cf860d0c591a96009843f887e19e60c8808c8c1b072401185d30cba2f24546860d08a2146438386791db63a3435284db092d1a962e9909b20ca18743528ee88cf312dc35386790545167e21d8bc90b3e2a32390c82907a91c7e009818f04d2021238cced3096e3b32383cec3096e3b2221cc37b07790f0621a8438876b082c46682068657085c19583b507811c162e685cb0e091bbe38486ee8e0b138449e84aa8ddf0d6439643c186560f0410b46ed844224d21e0c5cd078203c4257843b0b3e2f221e0c3c109322a321e0c0f10b9a0f02375c42919ea2fd2372c01b04111b562c581ae8d830e240da46bf838a070c08a46af855203aa356c4e1081a060234cc20d05c2081233dc1d712821f222dec285070d167e2c38bcb0b3d0cae10b832b0b7a1a6476d85d30046072421d8bc90d4e24a433d82c91d851a9e63b865d17923b64228861d0d4a3b7234cc32b0d4e174c64181c907362a341cb8ee50c3a3ba4122826d15221c2434c46a78656174c35346ab8f9a1fcc23a46a7804607241cd843b17922a342288519213e1254420867b05923b1c30e8ecb0d4b09b45488b5717811a661cd843b125618e233ec285048919ee2e5906110be075c0b6869f041a095438d8207185618e22fac2c908e916f62fa8ecd0ba62f2476b84410b7917d610b832b0bea3b4c1b48e8c8beb19ec2e98a8d1d9e146424a884120c2411c42f83c71d820b242fa81d68cf70da42e98a8d1d1214641fe89a3078d19e61938a908cd34184823885f03ae0f1c2fac5f50d3919961c984948cc71f2c3f8847588ea075a32fc16d0f5a20ea23ac20d171640c2195cea90656197c07284748cbf319c0f48acf0cba3ab42e5861d1d62174c1368a91137209ec4978bc08cbb11642148b5508490cae7548ea7065639fa328c393079118b675784b71d5118260e487ab0f9a1822306cee5096e3b62304c213149e14743a1451b8396146a2f7c4d71319085e10b85c18b4a174c5e48451151a10ec548826d13722d5c5de828f0c722f041d580d08b4b10ec5e48a8d0b0e))) (q (q (ReplayFast.packedGroup 6 0xe5e24681690ba61764149845917ca072468389e91dc2320c7728e0b16f2017475e83971022091430e8d8d050209ec4788ee912fe191a2a9c5c117ca341c2a989cb81de3a522a9c9e90aa51706683848d0bb21704383497f8012001c119897e8b83123468385d90ba6170425b855302d2382c02e8c81190a12d425981c9000642e426d89cb058e0b143f887cb1096207424b85190a3e109c21583c508062d8c193832904a21d9c12a821f03a926760be81188aa7341c2ec8bfa834b07141d681c3076633720d1cd2b034612340b481a501ca342c614848f8006016c0778e22869723fc1a541a58b96002425b85d919fa03bc47980e51f463d442208b8d00b234c47cb41a39a5607240d18d0b091a05a42e981a503922f9461489a30006016c24780ef1c4d123e0778a14834b07245f28c29034a000c02d8e56869715142a941a593d22a220d1cd2b091a17640b484b5096612dc69681a30392172c0048d2f1cb603bc479805b1ed6110485c8059134609c41228fc8834707242e5800916f203bc2478e3115d2336466b8cdb048a23cc02d827108821d7485c90df133a02a405382c5058e06940d180c906960e72698c271048934b625b8d2d151134ae6958d3102be34e47608f9b0ba61c347f68fc117ca268a69cc48d02be17642e981691a7231645128e389a73057c5f289e91a723b4a698c15f096e34c425b848d02be17642e987191f5a34e6809870d16f23f4a695c0e502be03bc69c80e502be34ac2ec8ff1091e3eb269cc4b71a1631646608d3597ca27a2698c5d91fe134b60728acf091e29ea695c5d91ee9349e425881d20920f1c21583f7084e0fcc28c90349a371f5c0f84125800e310c09287969a17017c0cb919520921ecc2158427084a1464220816316220162683c5cb19c300245fc4cc181de3d8a65cc7b70a7214bc3de49a780be269a10bc2171c0131fe02f8a9c98fb1ecc0b14c7984e2227262ecafd13d131660778f4898af093c619c327157121d626d82eb10ea2242614c5cb00122fd23dbc4290f6e109a612c2e717ca206a610cccd06a92fee0778e9e97f3116c66688f293fb23cc4fe824497eb212c40e8ad995b20f1a5f7c05f143d2fb626d898c97cb2bf485086658cca0f225e9c2e720f52f4638d86b69783055c24b4b93846601525c6c2e70b962e26004805f032e2e1e85c87590fe2330444e4b859f5217547d6448f80be04d40cb89d5143e1d643ae817d058612c43cc87b1023204c40958129091e0ae40b14b7d9fa617547e74ad38b9600245694b79842a0b9c4a487cf0faa418482a81d516ef1eb45b848eb884223a447581a096e70bac6ab4ad3953a2b4c17843559262116c474835503412db60778f4696d703bc7774b699e3a03cc7774b6581e23c72503c0f1140d2d5619c825290b703bc7754835906a216a532c1cd14c92cf60788f1096731c6c34f4b2581de3bb258bc0ef1d392bfe8348b7095f303c40778f5895cb176c2ec8f08959f176c2ec85d31f752b2e0788f34956f03c479847e781de1f9a559c4b713192ac62ec85d31fc129d60788a74953f03bc77a4a8b81e23c0a544c0ef139d2a0e0a380f314e929de2ec85d3203d285e2e98a1694a71364500c1cd13f30b9c272881b10961e7c85c849702ae04ba3f3c0f11ef11c9617384e482bf03c40af44e5a14a13920afca770fce1c9452989f8826b065c8ca81350f660c9c0af82530a32280253bc0e514ed27be0cb89ee8e4b27e4541805d0bb61c943f38a089507073453bca7715052a1e7c8870d1d512a0e2ed87250fce174c7d849f98e4a1f9c4fc85db1c752a0602f8e2a94ff1b4426f81d983b2034a53dc5d90ba63ffa538c5d90ba639ca4f3c0ef1c551c9607887e70e4a3c744f38a710e4a07243f38a7500ba29de00189c494eb03bc77949e794ea279c5384a758fce1c9479a85d51e6129c639287e713f229ae0788e1894d303c472a41b18b2a06c2532d0b913d1273e2e985d91f051c9639289cf01e207243f38a45138a000c529c05d140d29162e98ff4939f03c439289cf13cf1f9c4f481c92172017402d80ef1d321c344f347258e4a03c44fc87e71ca91c9607789cf03921f9c4fc89e9148a040c07887e713f2381438687251c9129160788e2a939f07243f389cf148a28144e2800300ba016c5328a5301e6299e2ec8ff894a7268c5294a658fae1f9c4a48a6381e203bc74c870d1eb129860788ff4948b1f9c2ec85d301e2407a509d0b91395273e3f389f9139e29842ea80f11cd9273e3f389f9140a273c72a8a4501e6389a4e7c1c9140a1f5c3f389f9129217647368a1301e6273c7184a618fce27e40788e6894bf016c7484a5780ba243a528c21519720e9a3f3c5d30fce27e452b8e1501de3bbc02e80e51e3e2c5c4e785d914ba0f1c40e8cfb14a1295e3f38a5694bb12dc7914a578ba617644b1882b1ffd29164fc80e51346273c5224a539eaa1c3474a4a519e1a1c347414a4d83923bfa523c05d00052916722870d1c011f9e2e987e69487014c02a82b302711aa6680828b08c21aa2520c98b14330b9c40dc7d70fe233223f3c81b039a28640778a4107fa256c2ed83fd1dd601744e78e7f0e1a3bf43f38d229483176c7828f4d00ba2502512c05d143d286640d8a1907fa256c1fe89f91c2217740a98e1e943327e450c8e73096e288e1b48e1a8727) (ReplayFast.packedGroup 6 0x3c46854acb9e6e1a1c5654bc1978229ca829c05f032e35648ca505180122fe43f48e8c99670024659504fa09e2fb237cc4db05d2072483a87ab0b924194196814f0f4242948508185058e29cc52484970d9a15e404e86f9034d413e196830d096222f23ffc5270ffe0cc21c9c393153919f6004867d17fe16925c3c8e1048a019e22080669663017c5c3416380b22cc40b1504d881a1b6c3084b87832e2e1a63ec05f032e31f48ca504381de3e2a81cc7f30f9a002423a4f8581de3e1281ac0ef1f11013e00483f107ea0fdc267804f078940ce0778f60a05f03bc7ad4c33896e2fea59fc0ef1cf9236e0778f808fd3073402f8c32852b136c17581cd20ca2c343ce909b14e6056424b427789b629cc52482ef03f21b340cc8197033607c439c829511b61fa413b48df8276453446f41059086212c81d87f303e2041459f476b8ed6124a7a8ca73149202740014d6181de3da245ec6cf117935663ce812e948b148c5224d53865e1d3a6a8d0651a9f06146ab4b8d896e2e321cec0ef0739353663581e71bfd352e25b88749a8f1c3c21348c191821aea6a2c0ef1ea9350e26d832b16c534fe1d283ad1a730cf4036422b986e08aa693c05d00be382204dc4590cba026c1fa4b8783960b9c0048b8695bb2b7474a4d0781de3bea67ec0ef1ded0996132909699bb03bc7b64cb38f720fd2657c0ef1ea52f560778f4e8a03072c2804a67851a2fd21bbc00908b2299c1f8837708492c0e86f80a68b8f017c5fc8ea8861f072c220845b13e23aa2115c5c717aa08ac187820903ca0a941c18b9907792466581822d03ca24640f14c2981de36b24f5c0090b4a0a1417089eb04a52e2e388838187021d025c2c1e704ca1e5a1aac00918a60d52572c5ad0b7613a41f749d18396274256ec27514912b4e16186ba948b0cbc3af4a1f885624c250ac0ef1efd05a61738adc8257057c0958169134e3c6c2e685cb0fbe17647808f2d13ff12dc69a49a781e23c9a2a9cb850bba175c8094169825605a45b5816902562d942ec8a5d1a0e3a0c02f855292ff095457945538aa607242e580090006349a1a1c1c9042a0d0a2a9c12b02d2176c77f4169825605a453a85530ba6176454f8863096e0b2461487cd142a075c10a8b2490c703bc77c455382d204ac2ed885a873b002465d865d1e9d0ca612a889a82d329140b48553148a17342e587df02d212dc683812b17de39fa10fc1c50b720eb40e183b30b7e133466e4169948a123409585d902d2341c5728a17039a172c0048e8d1962017c4d388f30cba3c5c220824504e20a0413d88f106520ef44bf8da104421d5410f89fe86533cfc0e68907108e3d0a10fc12b0bb232c40e68ae5142e341c74689a71e2e091413885cb001223cc220805f196632bc522875d143e0e7486f84b3065202a40ac821e873b017c0e685cb0012465467e9055041a2e2c5b8421f82562b9416282c700be285c52281cd0eba287c67e8ad321be12d410f80a9014e0e740cf847110c533f616282c700be07343aa875d143e418486f84b50966075405480a7033a067c14d87690ece1f840658258948b04ac6838a451a7217342e587df19fa2a2a69ec8f112fd34e62ec8aca842f0914140827b0012001c10b4d2d81e23cca522c0f11d0d152610682550a91068e0e590488257176c522812b0346057c6964d31a1722862522c0f1148930ce85c881a92bb0b9c4ae4a63937230cc5484a458256176c0d180ef1e96291467981cb0b96002453188f30cba11044f88fb29a5b03c47d34cdb85ce2b12642c40715392a1e0778e9894c7341c7544a458256068c52285db1f212916522812b0346298c2ed8a8694c7176c072812b0346172c0048cf311e60914220827100b22822522c1a302be04ac2ed8fa68e1b17647ed412b81e2298c09581a302be3fac386805f1a0e3b0a386c70d034604ac0e490b913462912386c12b03463f0c53181a3025634940af8feb0392172c004870d048a3b0c1388059088223ca531c12b0346281a50ac7cd0fe6285242cc5d31cc104ae078812b14c633f4642868f039e068c42c8a650255298e09582c919b604ac0d18a6301e2299402d81a302d2279a642c12b190a33f407881a302be3b342e9870d20122de47e64d0b81de3dea42cc05d1a0e21647024cfd80be2992642c1a31909336e173889b04aa0944127832704e241b2642c15f01de3212095c0f10255335e2ec8ec8990312c41e44c798bb2174c7704273850a09ca261c5c50a56130c2534a678012197422c8001085127560048209040e0b8463c45738bb2174c809412b834604ac533434395262a5a09acd3100b104ae66b8cdb034633f464081c900be1d7486f91950f661e740cb85cb001227546858135058612c40be8555023204c40e2812b025223cc26784f3057211041f98163014a0fdc2b9834318fd34ae0e489d099b7057c0d18cda99fb17646a64cdb8bb2403266bc1a301de17640788f7c990b03c47b74c818bb2341c76d4b9381de3d125c6c0ef1ea12a260778f6a944b0c9c6034a158b9600242fa49e98392053a0d1c5db0345113e2a28426842f32e4227840f027e2e4c1de41a39a56068c10b45c18a3a07522a9c4b718520e5e16488d4842f085c6838ea5091a176431681691bfa03bc5128e90842f17040e48d07185217642a98397148e085a323c97f0779)) (q (ReplayFast.packedGroup 6 0x40cc2d08ae88cef002422d8931085210cc5f98b572132030a316cb931f260bac26d8d4b088e3e5c7cc85a189a60c9c3b6851919da10a2269c5a104a50e4e021808d122a0734095800907260bac26d906719c2121c87b84d3088e414c75f44d3825607340468043122a0e4c17584db0012419c670848721ee40cc6a8837715dd121e57490531d790e4e0e6812b17260bac26d84470ba23e643438f97096e414c243845b1d45010e0468915039a04ac77e8b250c5a173c2f285e11e2a3c4c5228abd1e2e3c6449d8e810086325c07c8d948087017c0e6828d0442101c3ac8393103a21f41e385fb0bfa1dec26984b50cee010c01b40f98e4e17842e78009000e03e407b80ff05ae1acc410805500a60acc12040f98e4e17842f285cf0012001c35d86b501f213243718cb907620c8c5b08c1a8c8f073409587ab0c8e194255ec4b70592263c46a88a0927704ac004872708b624c42148433086e14e464b85c509921acc288850707dd191e46a84b115a518b677e8b25039a04ac1cd8f1721ee013c78a8a451e310e6e00484b7059223545fa408d8bd20e6c0e6862d214e02340a3835505d6136c2239053157a322c12288e108a2115c323893b17f738345ccc05d0d49191e140827b0c8e0c9c64c4abd839a0bac26d905306aa04ac2f485d1122a001c343821f048a241c13d8281077a238410b845101d61a9402e8d331c151a9626d82eb039a4654178879d20aa04bc0ac8b62811b17a433e81cd0d4a1b9c17584db06aa35440778cd311c2115c0468abd029d2b16136843b0c6d2af60e6800305e222b4381c6f50d991a962f48abd06aa42a40778cdf048a09c413d82811966110422884570e06016c719826d0d4a151c546470381de337c0e691950e0641546da8b63064e191a55ec5e90c5a429c48a812b000e17443438355120e2fec077821f048a09c413d8281077a238410b844108a236cc075870300b634cc718470389b60bac0e6875912ca0e4c3c4802b014d18b648a87030c5a299e17584db088d18b648a8703039a18b417584db06aa414c758462d922a1c0c0e682eb09b6414c48a812b0bd21744343835509b60734316849310961fcc5b18327152241da381c5e90cfa04ac5ea82eb09b60d5420b848f109622b42498d57171a43dc657448f839a1fcc5b183271522123a309c92b0c690e6e69e8915215a051c2f487032156073409580090ba20d543468abd148a32dc74782451966017c140845108ae2b14533820905ee0c641d48b990c26185c19e840d04a21714313839a958b17a46598451048a0a0413d812b0ba21a341aa81cd1e7a24ac5628da30c8e0cf41258c948c8f0944548826b0c36191a64cc009000e2dc43b687f10a322bf42138a8d085610dc47883c50b8a0fdc09f8052958b3a3c0138221080e24ec3ac8e210ef6239a55ec915215a34f409585e9001217443468355028e42ac6558e8b1e820914291827b050232cc2288457158a0b84104820d14ce3ce44958abd1b3e08cc64c83bc957b017c146840705e221f455e4ac5865e017c0e68ac49a7b245485685e90e06429c1aa812b0bd2174434381cd000e32c4746824511c2017c483827104f60a042208451077a085c6d080eb0eb21e2405380c71c3e34ce136843b0111085e4708245042e34f2533c245050209ec2f48009046a34cc1de86db127a1dcc45fc72b0d6d1c0e48a90ad21563c1c5338f0b065e148c30e87310e0622fc3fc8c93170d299e48a90ad0bd204ac87b8f09096e0d542f489150012299c73f50ad8bd20734095885b214e218c87b8d07215633f430e903d0f56172444188d505862f945198b86a15717a433e5067896e419c53c4d518c3a3542827c4db05d6073482750a981de3a82027c5e508b210a421285190856013a853c009096e40e45fa4915922a428e2f285e9213f04ac3e0c8ef199a1f02676c45717152a4e549907a97171c9c5c58ceca13b103c1f750958e4e1aea48ac00917f24244115c12b0012001c47787c10b6216fc1158b9112291f064778267074a0edc3e0491782560024003822b04862e4484982450502098e1318916a12716c42df891589d22452848c0090135237e174907a86230c4446f508f832e2272082c4db09260b9c082508d9e2e422e1339096972300240038b9089f30e941d684f8a10f370c30e8dc0a10b099c15b5027a04e187481150818012285465e861d0cba342a83fca651fb541f66de81631b0d41e602e805f1c0934e64778d390b72151a509c1cd142541de0a3812b0006017467288ef1bf934e647783a5000e23bc1318d38a0e3109c03684370b89419e3f98bf499b7073466d4b179c5e1874719408d800e2c5c546843b04da02342a350639d42187474e505f9b6a18746d84b17962e417602d8e2e9277001c21d893aa0730b2481c505b88a2115c5ef85c48ac70b0c2b186b895b312dc56c42a38c3a0a8a332c84b103a199247bcca311df001c131826703c623bc47b441d874a16e41d6833d083934ce2e28245086e09ec1408427077a1584135863a97bf10dc298842693ab2f7c0ea49a195a6075a3d8c2151341058e2f481c900be065c3ae87590eaa27543d89061041a075412a824f04a209c41938162826b3b2c6998134a0b33f645bc901ca0af2de43f34b3180123f645fc8b311db135266a489fd1db128560788a149a17) (ReplayFast.packedGroup 6 0x354430e903d05de053c4418d4500b604945c3462d81ca04ac87b8487151212dc2498871109610ac001842700b61514713461581ca12dc3838fc913e2400a2e3c0e51f9640144f88eca8b4323bc2d88d3889f709ac1998250856317842f2863b0c660ac44638ccb15ca1a1224dc2b301d51246127827d18350d5612a830f98ae0942115c67f0c29085e1ac8634842308345d3408d887618ea021c043011a08442f482eb0bc2073410b822b061e206c5bc87e9141e3b5c1f18e68861f08442f08043011a17942f4822b20b2085c17581cd02560d5430e8fdd090e392450787f116c629e4193830e890f09b45488a8d08761c2431d4355961a0cb4193832f05923f74187c4d31fb508ae021808d042217a42f0821705d604ac243881b0256010c10881cd011a17a42438a0f0bca1f047d98e3b061e2f2210bc12b15f2415c10b4211811a010c0e6812b001208440f482e7045617441aa8a190fd242e402e9091166218745fc8e051dba2a443878a8c845708ac1088043011a2de424787e7041a084c61481870afa1ea42c68a7c8457002404d822a86ab023428d8210845704ac0218217042202340f481cd0012286485c87c10b8d085e65e88ef14110846021808d039a0024108821705d62fe45c48eb6842f13ec11581cf011a08440958043039a19f41aa82eb093618740b18c771dba091487b890704f60a0476d83bd14f20b2481c8491042e1fac43e88a11dae41f483084070a9a263a27dc22b042204ac021808d09f60bac1968b0d05920cbc7ed90f71fb913ee11582110256010c04681cd06aa0bac19687ab161a0b24146832f1db643dc76e449b86aa00246a4422b8256010c11584879a1a23bc7c8422b811a010c108909105d60734004835504563aa4679805f032e0914138889d0eb108460958043011a002457c8cbd05d623bc1aa824514122a1c13d82810422420487b8907077a23cc22b81b515923df410b8a792072124461487eb103a21f43f3814d20c2101c2a64211839a2c340a7832700b62a444f3408d8086023454582110bd2178459e8ab7046308542474211808629d40048211167a0ba43f48bf91d0d084609580430ba2023454580090cfa34b4108861d15961a3c3468907090e12441708209041608d41188281043e0ef2248d039103a0b24347812b0ba2002444d903104aa1fac12890610e1e075c213820d085608241e283f707e605dc30b4487a07222b4450887d059234b40048ab70da21a6c38d84870f92415481882e1041208345d485fd0c7e0fdc5688046890f075c0b6820d04aa184c103421194ea2a0c0e690c70f561fe481c8acb0dce0cbc3af8b870a3234fa046c043025623da027ceb121ee3aba021c043039a023402785cf0bca1784174848f0426084410a848709b6286428d879f214242e4539812d092e124c14a857909f604ec25a88db0f4618745064487891e085410982e9039a04ac00484870fd2126c5228d9d1d12116c4988ccd085210ac21984370a323cf429c85a10b8a3cec20784b707de133c24845a189a61c9c33b448f891e2d4c193825104a6095413881d5217a2d0a24dcf39157a085479f848f16a60c9c19784d31e81123e3f687eb207641842e08b42890f33f454f8abd042a218c243861d1a0e134c3938327069e2d4c5a187eb04e241844f24487839a41d420bc7ab064e0e6e3e6849b04a10e4e20b8a48852b136c14a434f82561f5c3e78be520c212c44d04139871a1d02027c08d0086013c26d8a0102710a563cf90a1178104e6021808d009e136c17486f91432428424b81390dea1bec366919916a504e6021808d009e136c50c90a1092612d40e690b9092e14643cf8a730af22bf45bc81e905f20cac174812b0012149c42788c90e3a2fe421384290856115c1e283f707e613a42838295208642a47c2904d151a024430b82b50c4a04e44c14295801204ac0468043009e0cac0e68a192172136c850849717f2124c28c90f71866016c54680ef1c61013e17481cd00120a541cd87e9069e29140278bf91d150d3e3f4812b00122fe482890f71d1d0a5617481cd025600241cd886321ee341c0278bf919fa2cfc30e880682b3017c1978cda811b010c48a83930b9e17942f0808d05ce28643cf90a109b629cc24b8493069e05645a98b510fda0a5481d88a504ee105e32686cc869f136c0e68bd5171a24ec6a88cae811b073442d8f071e0a051c1748a451e160d3c267808d0012116c4988ccd08522f241f784330a721494207825b18760e763fe80be869f0ba4783839d0a3210a422b845b171639fc784834f20f50e7624b876d10860c9c45284d311223c221c9c043122a0e4c17384db073a206c3cf90a114e6125c0ab86a4873b136c173812b103642842498b8d21ee32bc1ce8ce11aae105c24788ac8727216c1748ce1011b1fa473f4043811a24540e6812b0012001c02182f90726173c2f285e10c5a0bac26d85a1028e111c829832b090e3fa475f8fe7209e116c49884290f7210cc4348b4b16ae16244a344878656168449d84868657136c25b832b14f1121e0a384db05d6073468c84871fc2241c22d893108522f242158433166e10dc28c85391a1e12442e2805d092e12c4642884b1b9e235409f89b29277136c175872709a60c9c5b1876d0fda14644528a9b0e21168626d82eb039a2bbc8178d511a96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bfe0778ef08db727fc43145f1813602dc2f88b010dfe187436d867781de19da37fc0b701ca026c17584db1aa21b6c2f389ea8db703bc7b945f185ce146c50c90a10ae3136c24b86fb0dea466c5b8434f896e156c5f287f0856303bc7ba41f989ae0ba43b540b7869e0ac40fc8147016e04ac2f88147016e15c402e81470cee02dc0728f410db63a3c22284d713851b6e05b814705061a6c01e86db070e178c19e837f0f8e3cf43bb903f07fa11045af46db80121e8a1a7c1f905620d3c4a084d9016e026c0a3848d09d61d4c02e805f028e3834141803d05d60e1c193833d06f60dfc3b6815714a902360468a8c8be313e478542b183f202dc1588f25056202dc78c82b1016e051c22685718ea63882226c0e5141e10f6174881a85630ac41a7c4d9016e0fec0a380e5148e1d4c72e42b181ca0ac426c80b7069e0fee414884b0be10d3e0a380e5148e1d4c72842b189b227e20fcc0b701363fcc0a38f2f0ea62e6473340b783f20d3c30e83fb016e051c33b8f2083f302dc0a3812b0562201c15880b7087a051c072812b09b207e44258a4709f21fa2158c34f07f61132046c58705620232226c61d016e10f4291814701ca3c3479084d7211207e4220884b21422f246818a471346395c36d8e0087f710f426c81f910861e6468b80e51096000c6818841208e2114869848d0a4605bc1ff83fb188e119c220861d0012001c2128429085621a41e48571096a113441e90cb137e202c18187450e8e055437f434f869e10f2403c4f91dfd1fa63a98e368f83396c7d18d2f03cd0d3e072906521360d3a05bc0b70c3a299c40387e9028e04ac33b87c08f5f135c3d748078fd202dc0a3861d14ce10f429180e5001219dc26b8497088e210442582e120c2340c745828304061e4c12740b78a460cbc05b47fda11a3bf23f4c7e9087a299c197852301ca02dc30e8f1509ae125c4258d0311a63a023f4c43d0a460cbc43247e7811a2a445468561012d1f0627c8f06811b09b404647a98bc6246233bc0090b7a0a142f382530cee082a3b2c5e3172113f61068202887b051c04d812b09f210f47cd867d1e0110f621e809b09fa3c6c07284db03f2212c68188d31d8113f621e84fd0a46051c19787a90bce1d923d4c0090eca16942de82850cee094a3b2c09b0be61a861188f0e8c1f1a342e8443d89fa17b40a380e5013604ac3508fef087a18743b28e52887b2a444dc826d0c1e0df421e833d16ae085a34dc283070e1a6a3d1c03d05060e1c127833d04aa22a413747538876183a350c0e501361a82387c78d03ee2404466470796ae18ca36dc28b1a020e1c4cc8d5c8c1f001c54889b904da0df4307833c8cfb22cc175844689fb13f404d852301ca19f4350c523065e17cc5228f2a8be70bac2f9467d9fde19f478d469b807a1e3433bc37b0679185614a8a1889fb051c04d848d0c2a10ac21b84330cee177c33f84fd0852118422e867f166a177c095814709f20394346869b0d42184475383f718fd1a86214845d0cfe2cd42ef812b0d36037c308820d07ee2b0412a8251049e18d41be872b06791a6e35086db0c6a1714838826b074a0cf227ec42109fa151a33bc0e501363fb479488d31d9e0bac26d90528c2b051c04d812b091a109c21286150b0e212c2a381f90ac218cc33f84db1e5118560a3812b084e10942c384610a8e1584319867f1fda0a3476744f991de099c27c45c7998e23bc7a445a1996223bc78444179a1223bc7c74409a14a1ec21bbc5e710d50d3e26b81f886973f4430e8fd48137123404d42b18ac2151a0b1cfa10c3a3e9209acfcb0c3a3f1a092c34b0fa103e639386328137010c04d85e9214604942e785e50bc20ddc07c8125026a058c2048fa11f4a0bbc26d8d5082c7049409a8eff1e4a3c8478f85230c3a085420b875e826b3c347e381631f9503e6021809b2146173c2f285e90bc20ddc0958487069e03e415884b70c5a38dc09a8e5686eb136c1ba42b18562102617784db052a1f2c3eb88ab0b9229243d886cd0c9a3ff2158c12b1f460bbc26d84d30e4e414c33b8ea481f3010c04d85cf0bca17a42f08377214604ac2438e4500ba03e47e484b7143903e6021809b0bd217847e28d050bca04ac00484d30e4e19dc15880f9085632146e2434fa14617842f485e50b9e3bfc7908f0d1e3e08541a78be50f961f5c0ea8a9704aa3a0c128845b09221c24214434f9e3e085409580090962297439386bb0d660d3c18f8a9710422fa4741845b07dd0a5614a90b886ef35145b58d6101ca0bbc26d909f16da354466e8b6b09b60bbc49b821503e20dd45448727069d058e291867c826b136c2044125839607247c6409b81ca010c0958009024a051c1bb86150b422fe4659809b088204d42e385230d36065c02f8059232a09c43d989f504a504d607281350a461a6c6818163111633a45c38fa08d370394763867d8c3a1d4a30ac12506ee0394021812b001243dc5fc809b090e19f43e0821f11e6110430a8a1d00ba017c700467d825643dc243800917f204941bb80e50086245c10f88f3048a110413880590e0e3804316c05d14390dde09280e50086002464d88f30cba110479083771e4a148c4238b110ebd0dde092804300122fe4741805f0256039487b8a5d14390496021800916d6136c5fc89cb0c5a33745b5800917f2272c07283771ac2) (q (ReplayFast.packedGroup 6 0x1ad2111c0f709ae27fc05b812b090e03dc070822284c71e9c2134223839a295c70f41a381ee066e26b82e909ca23d2080c0b70d0e07340958a0f0c5a1fc425888c081ef03dc070809b02561b6a07bc0b701c2026c09589ff1e5a43dc07b8f2b17ce179c3508f2881ef026c07089ff1e5a18f407b8f0f016e038404d812b0e4e134c87b85e30d0e002464f874701fe132435a8bb30dc60ec41918c1b0496080a07bc63d025602dc04d80e113fe3cb487b81e90bd6026c07089ff1e5a02dc26983270e4e04ac87b868701c2026c0048007091e2d4c10682130fe236645f284b10d761acc07b860100a903860d1819b0202136407080b713160da44b187d7115612dc49b82231a8a178c54c8a8884470bbc52486cd04e219346b087d117ce3daa0d1c7e90201066e08084d901c202dc373836912c6262c25b84b30fe222ac1758b630d9a1b2c818836f06161b6419f876a82af3f4c26d82eb1a861a1c3938493064e210c38988a515350406070809b1982040407080b7013604ac62c85c704ce2bca080c101016e055c2e7893a82af02dc09590f70203038404d832b0561038620b80e1044612dc0d184d9025604044b1815703330394487415780ba066a080c0e5082e038411184b10346136405b812b121e01740ab8a990d0e001c08084871c6d055e25b812b0f81040616e81e50c061ae2070c223082e066405b81a3096e13640e482e304c6068c26c81c9121e017402f84b3096a12dc07085190a3e055c21384290856110426e883717860402171c5e31532243c02f870f1d91066620b81990346072426c890f00be0174171816f07fe0382171c1a309b20724487851902ae109c214842b08822f0c60182ef1f8903860b783fd01c106660d18263034613640e48223121e17b425984b5096e066428c851f02ae109c214842b0882137441b810198060fe441282e30f3a061468b8303020226fc45c88490db21d1436341998446105c0d185ed039212cc25a84b709b202dc3739089092e05bc421909b07f21e6481d88a520ca345c0cc857f0bbe3f1c221864b0d9a1b1c171874922ed15fe54c8fc881c3311c22084250852375c76280e11cad105e0d1839389b20bac352839302b6055c4c28b6287271364188c88f092d0996444884284c70ffc4ad419b8f82395c1328f9e833313641778a7314921b34365812d0336066432783110e71088e1b481a384c6068c04d812b1a4223bc7cd41a384c6068c05b809b0012105c1c985e7050a34842d28253040e0ce411144178136098c05b84170afe12dc7f884b1025634843a3457f89b6105c0e4848d013613ac13180b7025621c4249842b1086210442588a5208e340c38c85e3131a15fc38c85e31d821094393870788aa1c1a2bfcff11fde3b047f682831122053402386d105c2374c397864d0afe248436f47198ba23b046a3803c882f098c0d1839381363f02182c6bb0d660b0c367903123321b2a131c1a3039a123418280b7013604ac0038263096e105c26d82eb20a60e4c7d68d410e32090c3a9803c84c70734003841709b60bac6a19053064e094c01e827b050231cc1318ea68ea70ce413147478d0e134c483872706721aec16b83bd0e6f09ec5a64305816e026c0958737060a12dc352805d090e3992182c1a3013634d41824737816e0e4e343893a860b07347e984db05d6350c8298327007a3b4a0d1c1a3096e02dc04d83050726017439b812b090e394a39bc12b0136068c25b8305072601741738b7914c631244778e388e073eb46a081e71cc90e4e0e590b90ca2268c7f8908b1f350c16095809b016e068c25b830500be072c14a83930b9119de0e58614860b072c00190b9115a1f5c3288ff121ee053c7f685df060919460e58d308347068c02f81cb0ca2026c5f28393943222ac3eb8ec111a60c167f784db05de0e4a0d1c1a30856072c0018a1a816f02dc1828d07016e0c1466e8305016e19dc65787030e6e40cc4b18305016e04ac3b28f848e6f29043814677860a02dc3a990330e061d1c25b84b312c6136433b903513120bac3f888ab16c640c436686cb067e0b1439b86d90ed722bc19847538e06136418280b705ce1dac7c287530bbe40d437c881b09ca430445688370c961b323b5c3fd042a1f123a9c70305ce1364095881b09ca123c86088ad041a1f7436583f70d9e185a3a3c3690e07026c18280b701de3dda37ec05b1c211b6e7808c9f11dd17c60dc81bd025113e63a287470df90c1605b812b060a17c427c8b6c8be317c409580b7060a1dac3818a410cee1b6a381c76b01ca1d4c30e87028ed713e442d470389f22f5236dc4f917250c162f880b701ca0c145b586db1ac21c0c33b8d448e0702dc07285f116d61b6c6b084d905de1dac46989cb0f46212c4568703092d1e8e3d090a51ea11dae5b582ef01ca04ac2e490c70ede430481d893707aa07c42ef867f04211b6e26c876a860b17c405b80e50f461b6c1828cfd09ae202c33b8b24901704ac1748231091e139454f820d115a2e7406f43058c3a40f43d590d311aa0b0c26b8d510e620c144c682b90dfa1b3c2588bd08f4717c426c80e50ea60bac3d148078d9a1bdc5b1475389b21d4a3f4c4d901ca1d4a3d1c5711086212c45287f30d9a1bdc5b843fb89b213941fd476b8c3a1d4e4c485c88be3026c05b86ff0be2330227cc0ef09f1) (ReplayFast.packedGroup 6 0x2343d287a90baa174401fc5d50312221c08b86a3007e010430b47a98312221c08b8773063a0b7a3d2c2e71cca171c5f3884b0df2399a046c48d1eea38a42ea8be701191d4e1738ed30b8e2f9c4258ed50df315c437c460d86120b9c3b5875300b604ec7318f73110e0b0c306413b85ce2f4c280830f0fae187412a879f21422254097812d092e0b1409d475385ce3a5c76985c71096140424b85710a323b543a984288ed7073400c8dab1bca136c3858de31aa2379c3b2c9e10ea71a1c09247518136002a09dc5790a4e1e9409d471d8a320c9c383c19502f51a9628c817a8a631edc29887bc8d33125c42585c785ce1e843f9846d825a0dbe2e3903086130b9c0e6836f0b8e259214bc665127221c43d087f308da04b48188309052d0e4e0988912820b0e4c082457f850a179c103451d88ba10a2223c27f07790cae34385d902410c461388168860b1c9c3884169839a05a2082c311060a0cac08281cd004617a404d848d0e3a002c0079092865717a4185802301360cac3a382eb09b6111c2688bfa865717a4185857e860b0c1402f86a4860b0c4418286990d490c16188832b0a3a173c2e58283007a093c19384db05d6350c2f984b10a320c1431884268a3b0c4408287510a3a026c514801f020a00f419387071a96005c7d647078e0e350a28ec31113fe2e6428e432b86220cac3a9870f14ce3a9c4378ed48ea70c44082870f0ea33b3c6a58ed286570c440a389ff0e1e299c769832b0e8f176487b471d804627f2383c4b7013641bc7dd42b985860ae43834719880e088447346a194b2363234cc05d0b3e380a33bc32704aa191e5b8869903a90c4633b8647020a1a8418886a500be017475c8ea31a9a352c2ee8ebc8d430be4082809b039e0c44352805f00ba31ac75c8dff09b60bac2238ebf197203646c081f5080e08845508505154d0c4622d84290a321a9426d82eb0621191e33b8105039a3f3c6a584db05d63f4c22390531faa3ad4343870b0bd6174443786a10c8d1c2e6808461064e10a428c85f28e0f27b408d470380ba194237fc21513a91b962ec8f968db73ac430e8eac8da7298c71c46ab864e1b4c45346a193fe17647e9469b88b244ba046c08d1791005600a8b848cfb104430b46478cee3e3a082c393020918b60e281c3022d185600f88d68c07026c087460187fe37e2126c255064e09322e3c2c30262046a2d0cb27078909962eb87a8820b136c1758447039a414c08282650046178c0a3848d184216842ea90f719161a9402e8e0d011a23ca2d0c10504ca30842f1857f839a136c17590530046026c00586a500ba15fc25b8d4317ea05543d0812e8aff004c70545538ba6178c0c3857d082208dc2c686170a0e13a228fc5e3046e1b92132c105028e073426d82eb20a6111c28f826483ef007c2f181f68a3f178c54c832a84cb073426d82eb20a61a9402e851d096e350c13284928a3b026c7698e65003e1342195c69b1da90416082832b0bc217540e690f709b60bac22390530cee0c2c75f44e5a08a293a20bc2130fda1fac81d906103da1474527432b820a136c17584470cee055e17584db0baa1a3c7ea868702ae1c9c2588304820b041420b84b7039a136c175832b1a86124c829832710861e6427285e1061609441338ea289cb13945394105820a105c24684eb096e0be40a384db05d6350c43883270856109c29c8bad14aa13960aa86a4882f105c2f081cd0616136c17590530c2a3af226eca4916222d8a20bc5ed1fa6105c2a986a500ba1c0a20bc2eb09b6073404d86a5052a414c02e87d71da639940f889b504263792082c1050bc212343ec4105882e12dc4ff84dd0bae04147ea832f1a85041600b810489bb19f47d744438f7636ea20bca6720350fe61368e3886df07344ae41e5847600440f24369804612dc16486ab17e90b0622d82c0861700845fc4303804641ba070c7270c75026e04d80e106062daa0fcc67f0c2102de86089cc81370c0c07080b70256026c13388ef15e6324204dc0b701360c0c07086ff0256216c4ff88630d0e43dc39381f9164a178c54f830b042107e605b80e1060627fc431868701361bfc09581f909620ba426b830483f30384181809b03f21bfa181c12b0606038407b8c9b11dd0c0e18180b701ee03840958a4d090e385402e84d7121d0c0e04d80e101ee3c6a171c727183508461fe8150834740fc81d83d3042207ba080c4290e1619aa07bc12b016e121c07b819b03460384171868f21ee1c9c26987fd0bce178c193810104ce090c60d4101816e1c9c07081011c210b8e09580b7090e068c17141e79c36329c0f342e3825603842d084b7039a18b41718c3111dd0b8e0708e1082b7056c24b42b189ae24fa0fbcc53050600f40fb824f067208d4636422387fa26f44d141a381ee02dc09589ff0346135c111868721ee1c9c2698647064e0ac41718303061712c435d86b3063e1b8c2df8746860704ac05b822321ee03dc4ff81a309ae1c9c343864709a60c9c15882e30bce0734070866510e224e4681842b07fa3a24383842485c702dc34380e10dce026c0958f130bd60ff431e861f119224e425884b50d761acc38e831f10422fa45d142b1816e1c9c09590f70d0e0ac425886bb0d660b0c2ff82bf0c6a1fac12a8750856302dc393812b21ee1a1c332887111aa10ac16186330bfe))) (q (ReplayFast.packedGroup 6 0x71416e91750d7e0794029809b01e210540218d248d53039482446a3978e30741ff8d3a8d431464193806c8d33071c0e288ba8cf316342744657880217f461183d48c8b1434370460d888a195a2e3c2050416006c12445a58a12143c2554577856603b22b3c5d70de5152e28185670b890d7e1af872c8a4f152c40688510a4d11be5eb873883c7176c0f14069842a0ff45e18c2707a616bc40f855120c2075c1a38d2300d211bc14e8431886220e43f2825888731e5c2e283c10cf10c4e189843887071df457e803707260f1a14bc5d5098e0e0c34484ab0b0a0a5c2764571822a046c2b481928adf135c47145358bc21742113c213044e075a223c289088d102e68f8462861313d418443fb8a8e157c21241b1817606c405f4307867e0c1a1fcc01f04050eee2b78192872b15bc4dc819283fb240c0fe4307860e19121c1c689095902be1c182ab0779021e043847f015e2dea0fcc5d303f107260e4882e86c7174c33f86370c660d8c2b3872c8723173c21384ad095e1594184c5030dd50ae62ae85030b0a171214bc8c50d71073618983190d69072e57a83c482af102c5828610809f072c02d8a92807f00fc4b1804e826712dc3324125824a2782027c309009719440278133007e0b9c18782550dfe1c2c0258ea682670b9c2f284590852109428c842b10362bf485081570789013e02784b71849013e01f82e7020a013c187850104aa1bfc7d68f491f5618743b28fae809f00fc1738105013607a4187881b0a0209543be879f17ca12c437f804f2096002c00e8297064e094c13890370faa415481881331b823ab410d84070572024401a404f800a003c027413382661a641dd404f85ce00fc40d90a10f3e140408281cd0c3a0a5c193825304e240dc3ea905520620cfc26d804e852f0b9c8938b7104e21fb481d8535129236943e89086839b0b9c01f881b15fa0c3c12a82970faa41545b8832704a609c45288dc1080e073450f83c4852f0b9c29a89491b8100fe1738297007d0db60c487b486130b9c14bc267061d04ee731805b1da1013e1b684b5092500fe17383fb052e00fc00282e7020a013c09d8f49061e19443548ea700b60fe209dc65d08b210a40008650809f0a5c082809b009e3d2409d83091d4e27842a2833b0fa202e40bd404f807e001417381050396013c25b83910bc23ee47a685a5039a136c6a8845b13c23ef21c8c72517e9013e01f8005020a013c1c881cd839a026c0f486510266016c2688e3e87230c2c22d85cb0b9e17847dc84291e9a3eec827861d0a8a3ef20e6c1e91d5a04cc328404f807e001417381050136072c2d285e106161c94027884b115a1eac5fa84b50966136c0e685710d9a1b2c2bb852710ae214c4018801220e237436c8391072a1ce41988afa8b4b003c6df404f9d561a841a785d5009d0d3e0078d8a852f0b9c1878255112a0b140208501069e041426d82970e4a12d4259884b115a125c2b886cd0d9615dc36c852710a222c22bcc11f220210c21b6c12f092e0db42bc87fe807f07a4520803e89871a2c261457d839627ca07dc74b01f50a7e345829e8a6317343f345138bb623ba168c5e70b49037e2e980de83db17842be41d392be074a046c271014d00fe046803f004e07b41688459084a10ac21485190a2507360e684db0f4633fa289c4db0b8d013e1738e911d56178402784db1aae22ac456879f21421fcc53984970e3a2dc220bc32702f50b4604d800b00420b9c32881331d5a016c10cca631c7d04ce1738027020a026c1878501077609d45e98b510fae0c9c3be8253054a0a3c1d0890107122f9411f84b705a208640998a2f012200c21ddce910db609842a287d1067605ec1c4828e85a30b9c280861d061e041413a8bd316a21f54193905504a640c4152828f067e0b441b38d550fe90dbe298853b0f6d07b6082809b1e923ea4005802503da0c24230828b175d0c267d782e70c1a3eaa0f6c54513c20cec05a817a82af055c24b41b58a260eea0abc4cf07ee0fb2046c03f05ce0106109841716e20c9c129825104e2095455a81ec807f1d44020803f1f1e00746db403f807e00740108dcb0bc236040828da7039a026c4ff8dcf1532374426d82eb1aa2373422c84290a320bc42f9805b064e02346b5403f9b8e006475a81051eae3f3c0e6809b13fe3f4c5be84db05d6055c14b8d5109623f442ef85d1007e391c02d919512ca41541b7404185ce1d44082809b008206d400e80211b4a36fc6058d7f0bc21a646e084590852109428c853b0d460fb4267849705e21db4421805b064e1e646b48251025e020c18446a3881a14922e3c09b092e21c442584b10b8d1a6617382750ca22d4402d8327152235a20dac041013636ec8208ea702770b9c328804b80b61b4a020c7510082007401081b51b12136c173810501360a5c25884b5096604ec2e38df11096116402541b589b606d2306c61d0a0106d61a782e7020a026c14b84b1096a12cc0da84590852146434c4309832a05ca0dac5e105ce07340da813b1bea171c54c884b0df237da0dac5e10d42362c54c8d511b1d01061a782e70ea204143b5802509b60102046c18904a61ac40b982890a7606d2020c10505ce0d3c3b5809b052e12c425a84b3061201047b88ecf00b639840c48887022e0b0c01c90cf1129010618482e70ed618342ef875300b6) (q (ReplayFast.packedGroup 6 0xecc0e383b7038a08240168bd9049100b62f48023186e00b204cc5bf0b62048a016c3b3076e09242ed84a5212500ae01483b3038e07041d281c500a2015c0f182f3005630446028c0d1802307460582e7042a28bc4b7809117b900ae1d983a503c601441d683b7048200ac64b8b8f1926268c392800100be01b419d8c908057014436c83b3074a0bcc01589af005a101c694402d87660e9417986d9005a101c688402b838e0714015402d838e0704173802d145e25bc04c8aa484831b6401483b3038e0e940e28c6b18be0bcc63782e7005725f44b7802b1359078e0288241000a099c0f14241802e002c028812b1209069e0e381c500ae0ecc1d683b7074a301464b8b8f1862317c0d2821b018e25c20d2c3b3075a0edc1d28c05080e2e3a028c3b3038e0edc0e28247048200740088052805333340e381c1005200642e183b700a231342df83b3038a32b20a4c725134501460d28029003205242df85b10d16014400384ed091506960148019034a173c0078051838e071402984bd00a1069654c8029003216fc0e385b9038a133400781a5047601420a4c1c7005200640e2841117b100a66668028824712942744063a0761ce2016c3b3038e07041d281c505ce0bcc4d68a2f12de048c0158aa707b225f2014c757052a071c0e08c4d0b7e16c4276802d0fae1fc4455806300520bbc1758d048053018c37381c7038231341d983a505f6023c0e18029064e094c6808271206e341468a84df0d9a40c452a89fb0e6a0cfc0a581a680530ecc1d282fb038e071426f8b63130226dc682802903e1018e0e381c1189a325c031903704e2094c55d8c9a80c7071c0e08c4d09b900b60e381c1189a1d5c860829f0a860f5c1ea8441017a002426e83b3038e07040e183b7038a2d1c4cf802b005a26a44d8823f0e4a1fdc0008063029220f461a454389be137664b82e919350a7e86081c7038231341d983a505f60a7c0e381c5130226dc01583d4853f43040e381c1189a0ecc1d282fb0b62070c40685430f2a13741e98441017a0a7c0008724901b135c26f8ca28f2b137c64844dd8382070c0e284dd133626940a4872489bb071c0e081c300561c944a6814912b10a560e381c1189a16c46848c9f1a420b9c26e806d064e0cec6638b6316a21fc413880bb053e0a5469b44dd8002214c0008c9f038e07046268d091a42203426e443f8e4a10fa3abc7570a7e30140e381c1189a303460882e70eae01b41938b710fda40fc81d8795182a008455c80ba8f2b071c0e0903704e202ec060800908821e545564757980a071c0e08c4d181a30643ab806d064e30441738b710fe6333460a886989b223d23abc5191832071c0e08c4d181a30146668c150eae0c9c6688c108eaf30146668c1509b2071c0e08c4d181a146412982710eae0bbc60248658ef21d522dbc4410b6d218e42981ee90b7026c6924853a0761d6236cc8530db2344242bc825030a2242429c213043633da428d03f0e71213e4088496909310ac16e4847844225c2422c72511b11bce1d983ad0ba22a642eb86f2908321cc3f6483d8382070c0ba4839842620be1b981d69043203441d429983860714161891d05312046001884a843f16fc2dc84cd0386071408b8017043d203639287f0883b16c420e472180061c82405cbfd07fe31220d9c6d103651f060c2876a8db70f4c00188288d330fdc69143738e4a1f2a06bc42b04ce035c12a86990db60dcc078809b1832026c6868d25008632d236dc1c70382313404d86db01e2349236dc09b0db603c463b46db813603c465e8043183234dc1ff87c086e7026c1b9469981360024003869906e703c467940d784ce07040e180d706e601b42148175001e16c41d983ad0b86002c8208c87003a118c36d86f286e7035c12a842b00020dcc401c1c7038a0b743aa83f720c222a402b48018c3a053a072c0e515ed17be07285ee8fff039455947a381ca1e8a3fec0e5148d1fd60728d50852b039414a47e781ca283a290c0e50a411f760728c848fb303945f647c581ca414a3e0c0e518fd1ef607289de8f6f0394609410381ca040a3d5c0e51a051ea607288108edf03943b7414f81ca053a3d2c0e5108d1d7e072875e8eb303943ac475581ca1d523aec0e50eb91e5e07291948edb03943d5476b81ca41923a9c0e512511d46072903c8b9303942e4473981ca431a001c0e50005016607280588c5b03944e144e5888a0f5a1b9c26706e6338c0008c930ca233a21b9c10f01af039413382550856071c0e080d700021084136862f0c520dcc31684e5189a310c5948c6e89cb33a412a80e500021394682462d84aa099c06b8001084209b4317862918220dce215837301ca302c0e181c518262f3c824437381ca10ac39c862d0e4a1f2c4538a4f03aa08343a8875306e6249a3a9c0e5189e2ca463d475181ca31ac5948c3c8c5b03940e381c1017a001482484b10c591ce607283b3038e07041d683b7074a30e45948c67189a0304671831119251c9607290b88e3b31cc64f870b81ca31f237cc3ff05b91bce16f86be8db70eb41d28be70679035e133862f0c62035a36cc2210436338a369c0e51651035e0e081c302ea01b41d683a501ae0cf2365c5b10b8617842ef846281af035c343868b043d035e21485b1074a174406b871085bb039454e41e5802216fc0e381c30b86) (ReplayFast.packedGroup 6 0xedc1d281a71692078c0cf8cc683c70e941d683b3076e2d2404d802d0b7e170c0158cc3007e32fc52c821f0caa107a0dbc4d90c59069e3858b1100b105760cb815d0d420262070c5d901c1069625886a8833f1364427417f801e045a091c441021b137c3164099832e344c3ae40518382070c0288a6f00a2090421380010a32026401680ff89b6213a07bc1c3038a000c392884b0fe212545e782be8133109c046c02d1a4a000403ec7250fe22d8a036c73116b901461d283ad067a01b41298271084a1104000802d038e07040e28051198601646378c4d199a34146908d2310c60fdc1ff820d00ae3042028c3a5075a0cf4036825304e21094000841d00fa1a2404682710b62170c1db83a500a217642e88667021a118a046c02d084a11040e381c119be0164046407d874a0eb419e842500fa02646478c5a8133094c1388425088201b400085190132323c0168c351aa630b204cc27100a101f601683a5075a0cf4036825304e2110400081c7038201f466c8d5f00b20cbc6418cdb189a346203ec3a5075a0cf42d8806d04a609c42208001083a170c03e8cdf00a2318c392875d0f961fc486f80a7018e302404c8cbf050a006c61b8463197617a42fa4099862200b2028c02d02d2014203ec02d04e211040e381c100b203c403e832f011b322c62681691a3901f601681c70382336c03e8c4d00a2347203ec5b10b8631ac1428463004620848378c6680a3071c0e08c4d169e200468a402d81ee00b4658807d0bb210ac21284270a32014462f8461013217446668c9f00fa10ac2128441011a071c0e081c5000620a41e983f707fa0ffc6538c050bc6006402b8c9701760834138886280a301f42158425088202340168cb10b62170c0478051193e118c07f8689101a18b207fcc9f005a32c42ec808d07660eb41db83a50ba22cd42f38b8f192e0ff46914051811e01f42158c71084e1464212845900a20266655802d196207040e186890d0e107465b8173064e1d7a028c02d1962176409085d10d960f6c028408d80020e3c03ec1c1038631c4618807d00020174648824102ea026c651407d98e230c40468c5f00fa1b4c602880318e230c40468c5f00fa1b4c602802d1962324c2ee81e480fb095403e8cab049e03fc1388c970e4a1f5c04c40ff84aa0ada03ec08d18be01f41388275192e093c12a8c7118621b4c6028803189501f66388c31011a317c07f8c9f0eba437c3aa904700fa301406380a7088233546388c3111d2325c26e804e80a301440d3407d838e071400e807d005e014a07fc3b3038e0eb41db83a5038a111439280030eba1f5c41490df07a6029c1fb80c7180a015c10681ef192e08dc56a8b8e811b071c0e08c4d199a327c03e8c97038e07140468019198a048c029408d8e4a1f5c64b81c7038230140468441018209c404c408d87fe348a03ec1c7038200140468c5f0052313405d80bd169e32dc64b8271088232ac67d888b00f90236046800f180902366388c31018e009c04783b3038e0eb41db83a5011a03fc64f85e90bc2179464b8b8f048e32ac1478275043625b207fcc711862031c1d983ad076e0e94369875904aa1e241278271014e111465585e70bbe325c5c7821b10c502366388c31018e023464f86d30e4a1d6412a87d70f12093c13880a7088a32ac1428c970133137481b408d98e230c4063800505ba1b4c3ac83f704aa1e241f8824f08820232017c3f705b900b60168c71186100b604c8c91005e317c01682c3193603fc15f87e70fe103fe1978029196d0266016868f07660eb4077883d052a090428c83271946326c16f8017053100be04c802f0882016c5dd86a88133026425b8ca2813312c4016868f0766070c1d681c501e2045c00b82de805f03fc6488099005e12c402d802d05861f9c354889f08562ce442640ff8132326c017802d01fe005c0e081c3107a14640b983270532078c651402f805e016c01682c302fe067c3ae90df11c9067e649805b04aa1eda0bfc17f0386071400b8c9b022e0676078804282ff327c0e181c5002e326c08b80ef01e232441588ca281ef03bc0788c9b192203dc6514099805a1a3c1d983ad05bd00be01680c700b61a3c1d983ad05be301401682c3186e326c26e8844805b1a3c01780170b7e070c2dc81c5005a0462017c33f013230c4215829f18be1a3c2df83b3038e070c1d685b9076e0e940e28c930232133401780f10d7e003c5e68c050e5a031c31d85d3171e092424081a5108d00be19f842b013230c42df85b90d1e07140e18c93023213343a68c91085a10bc14f8c5f14662fc40e381b704aa109c21284410932127c35f800f180a031c017819f02fe252c4a18951059613dc35e83dc82ff016c0db87b7059605fa017c0c700b6071c0e081c5014a25143c39061208e075401783c682ff05fc02d819d033e1ff43aa881d20c20f1c0ea8405043a1d9a04cc68f01310cfe14f8c5f14661a3c04c8c3100b61aa2179c4410ce10a7e519868f0b7e071c0e081c30b72071408c84cd01e21afc002800f017a30142208ccd107e327a14ac1c1038605ca120c0f303c7150441e412388821a6204cc5bf038616e40e28119002600b626680f10d7d00ae01585e1005a0fcc004800501321a2c37940998056178454c802d07e6002410f402d805617842e9809880572ffc01585e90046)))) (q (q (ReplayFast.packedGroup 6 0x373c1108fe0890320842408dcc9043084c10a8df0902f141428381f890231a1c2ec9094901b08544eb480b80b618b2182c6870609144e2ef851290070ff4390417f8b9a05fa3fbc18917c119e62e585cf0d71186e09585cd07fa186c40943f187e619e41f840b98b2a02e436047bf8a8212a23cdc087084906f60de81bf132a2f6c018415f82be002a2b2c56503811abe23f86ae8f2b12ac299865c87b3361c6bd8d83020a35f20efc1df07b1076636884df05d607622aac3fd16150d4e25784ab07ea33e42c3855d127a07021a6c61d0b9106ee1ab816b077501ae2aa806b069a06ea189c35306251e1e2c38479038111b63ce905508d9124e40884928ee326e45628c2b1791080615e820116c51d5e2ca86708d5f02c4357473f8bd2264a353c4010d4e229a39ac78f00691cb634381208e3b1c741fe8b188e3b26447b8435d86ba046a1dbc5cd098a0eda379c17518ca05e2375c01303121ac48258c6502e91b66203822103ae339c2fe41b385d206ca30dc4cf16de0f1a199c251049e0cdc199861a8397101c11081ca8d9708540eb46bf8856113a35ed0c115fa16862d083d28d47408c1648fb28d433e9c164900c810f001404343098b9a150418484ae8d332dd4448465d8982070230dc27b035905fe0bf84ae8beb2ec408b45c58f36045a184c5cd0a820c24256406f80de229a2e1c509022d021e0c480868b7f169c47d45b98a7e12b22d8c2bd09be20940c28b728b370c8411f45998b76141c0c084628aef0e2c39e424786f6091a2bac3590359159e19181ac8a970ce40d645438d12131c1e14485864a145487340f7890a03da295c515064a1b82293c35306fa06b2292c28504a6179c168837b0459144e33f866a89ef002400281d7078e0b0c48944e793c21f442a2833b0f7d137617784df0259130e23f8576897b017452f449f90ee2d8a115c5df0ba608aa24cc51108f60702240cfdf04423e52239c8cb042608847e2446987fa374a223c407104510e679484071b3110be78784d71e2110b625b8ffa883b12dc715441b8aea119429344158b0e095a205c5e9034233e42c381c0880b057c2e843dda06e4314097438d8b2e0e340e9874087b7187440b43d9874a002a119c2e920d908be117823303590f461d4831b0ae10f0683581ee8437086c49a40018002111a1dec0010a9502be00080ae8613000418443b780021baa1c8c00107210c4e000831287670004205436f80020dba132c00104c90eb6000905a874b0004289438f800223aa19fc00111c10c4600084c285bf000465c42dd8002166a15cc00107810ac6000865c84bb000412e41df8002077a14fc00116450a660008bf6852b000420d4247800231b2122c00111e509060008244845b00045a0403b800200ea0f1c0010a55071e0008524838b000423941c3800244920e0c0010b8906b600083bc82ff00042e583f50b0e33e425587050b3105762f488ab10f61b440ae863f175217dc10683f7132606041708173899e22420aec6d1004617a4455887b008e1b2426782e107e6264c1fb8ada8297000401083ef057210a207bc07b055d035e0d68ba0811b0f24028d0470ea500be074861b17d500b6001882907a100ae34584a68053214441b40018052014406b824f000200ac1db83a5199a11a2015c02b005303bc014402b8056000601482410382070c0ba8173064e00b404681c1038600a40b9832702ea000428c80f6805b000428c8029048200b4690819f1a4900ae01480510382070c0178175084200ac1fb80510382070c014817500022122017c0290482010c42d402b805209040e081c307e20fb42148009099e14640008173064e213c04640298052000c40e8051005e035c21583ad074a0f141fb825100560cf2017c05101ae05fc2ed8ba502fe014421d814b189200bc014842b041a071460a87dd1a7608b40ae41c5805a30dc6848bdd1a4105fe0a5802f005233bc028843b0856071c0e281e3041a05fc68482dd0426139c60a41e3989205740bfc05101ae16c40e381c10b8609441278c4d050a0c9c38e8463157d05760168d090fce0bbc68d414b80a200b4017802901ae10ac2df85b1038e07040e2817f00061d6440e903b048e052c27681e3052a0fdc02b820d046e003c029801909be2e046718c6b1006065c0ae806b12c10a563b8805083c700442b3414b805200bc2df802d0e4a1fc42d883b30382070c1d284ed03c60ffc26f82f718220bac5b18a55029627ea123c051087610ac123880b05b9091e001881d001e014421581c3038a0f141e483f70962091c08b417f80a210ac16e85c30b7e1054028842b0386071435186a9096205fc123c1c7038a001c0048052805f00a4028842b198e00bc667821f87fa0b72017c051198e00a421581c7038a091c3ca821f046e00bc02b421f805200b40e381c5197e087c1fb8057041a2f746614247805232940f1421f80521c820f2c0970c6900a601685bf0b620ecc0e381c1074a00040f28c7119ca33342148cc708c200a46268cd319be1cfc27682fb0f2a1cc44e041e580ba000402880d70b7e16c42e181e519ca00a45a78429049e316c628821d888209c43d241e5802610e20f1c84900a1069e0778a5882bb00b43cb87b302b90146028844f005a109c21280290a32000429f8441034e31dc631810518dd069e01683b3075a) (q (ReplayFast.packedGroup 6 0x7c6b28d710b8a358c256817d0a3202641848d6682a331740a6c5d3033e172c2e687df0bb204ac720814d1ad205441fe88dd1c6a05fc40a903f10260f4c2678441084a10a42158433086e146415087951c7505fe1fe812b0b9a265c1e38e3b0962186c255800f104a133c70882e708d905462e585cd0fbe174c0cf814d1ad2188c71c414d8bb2172c2e687df1c8204ac20387891c6a05448608afd029a265c2588e3b0956133c4ca88ef1c7105462e585cd0fbe176472087891c6a101c09588ab02a205fc71c82c1099e12ac25784b10aba16bc22084250a6610cc32e42c1880e1c841848e2300be18546fe417f8256008c0bf8e11099e21fa0a8c4070bb2172c2e687df1c8238ec4cb84b71032411c84d8881092a133c0a88e390eaa008c3a985190b9617343ef842705821a6c3178dfd1c7e017c30e8e2315e6390a0a8c40702a11e2620381b28c4704ac52c45c1899e150a2dbc5d91aed168607982dc879b135c47a419f879a067c04382c90fd641840b682550fe61fc409589ff049e39a416e83091cea38b40818e07051639c430e876c879b067c04382c9057e067c043812b13fe0f322b9ca71033e15cc7168309025227fc72b45738b960c2c703805f0f561c943eb87cb010e067c09981290ae600740118d730b46392a2b9c12b05ba39d4158834d1ce10f36734830905ba38b41978e7483d7172c145824f0c4619ba0cfc5cd0b96174c3ef8e3c8253174c73440c58ba6395a052c3ff0db5021e04380a5018a236c3ac8789061229dc094819f156104a647580c5814a29ec1848a7702562382052c12b0b6e029452c8572814b16dc09588d7139e16dc04388cd103a20a456788f30b420fdc50b80a5079a1f141738a7a814b1d5483080a50b820162052c7590f121e5c3ce820d032e016405281eb018a04a4098805691e716dc095810f156116de04388db11d62ac43ac87890b6e29dc0cfc8f30ae61be421584270a32067c50b48f38c2a31e4043812b00460cfc120844104e2134405380c714e116de04388cd103a20a409585b70ae623be0118705076d16de09585cd07fe1be41e3842b096210942db84aa91d7236c567808711cf1d543ac90612076168a472c7cb0fae168a043c8cd103a20a409585cb010e273c02f805d18f229c418589b50ae6239446d408782560c2453b8a7b010e238608788e0810f233440e88290b96236c0438a7100b631e4185857311cb0ffc471c3c5164e2152043c8db14f60c2453b88cd103a04ac268808708560f141ff857300462386558803f142d021e043842491af1eec63c48cd959e1f3485288cd1562235c2d188da91af235c63c812b0f75233646b8c79025628a446e88db119a004c53848dd8256043a46bc8d714f5236e2ec85d31be5235e46b828d0006273c02d8a7111b310ec0ed48d78006016c1368a7086db004c1b648cd800642943e68acf00b631e430a85a3156117fe28485fe8aeb0df42ba443f8bb21aec31d83dd8962420a07bc5d316b103066ad892508c234041458bf30147093c07b80c0810f021c3c840a181460f740978c030f3a02843cb40a3919a20a41eb80a3013e10fa466d0a519f6027481b48cb888a0af2464c3fd0db5231e67a8427086e0702462c45f038102c61748cc8811302c404448c1911200f422088bb864e08023ecc61d0fb122e622e81c08b23164445c8aeb0d2e2bc245cc6950d262bb22c8cae315c21a4456f41af8b2206bc2ca83f4916340ec49983a6913f0ba444f48af89b60bac09748a984e20902450c7f704f21f2a204c7cd0811227e51089c6913b0ba44ed488f84f61ed2445c00905612226214877717e600f22e2c5c502390ede078817f09c6172c12283b708a2221e29481c0902f0b243fb48118bca1d1a237c46f03fd102e2ae893d08151fde11081d68dd703bc375409980be026214bc0f1052d16b617588108903073c24045998a221662234c40708d1052e22d814a81af16b406b41018b9e0402292c5bd0a49102e011840a8ddf03bc3fb45b98bbe205a042c0130109165e34585b886f70dec5ca41f98bbe07e2123c5e7048d0c2607983088ac31584377449b8bc624b209cc597027112260e98c60862b1a1c5c5404d8912013424d42a98a0e0702123c00905a20a1415b8207062a091c129429f85522ef41474053853e014a2c7c58d0b1e19aa441cf3f1f0e041481147a785d20bac78a45c38a06170a1e0cfad07823e5a159c7a71b150a7e0e0850901d2039c159829e90ef132407048738e4e1ad2217c42f09b6137c7e6481185d23bb23d3c2131d751e1e1c5837d0e250e062c7838086b71c5c2c48712838711e43c381c306090c7e29c842884c305ac3d340e19022038434385d90e4e1acc18f835b04c206b419c871304a60e2c01d45ff8abe16140e040e18bb21c9c31a86870d6603842ff90f290e33a4c75981051d0103863a380e10bb21c9c31a848316ae196c127486f85b606b2435c5870a5e11440e04863888a187442883d68b8b1714255485b80be423a423c021056120fe57e90a115b120f6709805b1d0102de1fe87bd016e172241bc5db00291b8e0008253169a152a28ac0230086002a134c3a904d20cca27bc0230bd2081a042c1890109036e26f82ef01b50e763bc9061208e00dc09884f6817b0e7405e43258a2a0c9437148239f260ff47c748219f2e) (ReplayFast.packedGroup 6 0x174c61545678bbe2a522afc45511891576270846c8aaf109421384530929143628681f883c7078c015455180420fba285c50b1cd5153626084a88a1f007422d8457084210ec232840f07e6173c1c884a7000e143c521452f81e212a2293c7310805142e76c80c71bd50406079810089e715b437944cd92061cf21c0c71707021c42076c013209502f605e80ed173e0e8c5ad44bb8bc22a6225cc42510d6109a238c46508db10942138451092911662f090f2878718cc32c85d0863b319412942df8fe62d8a0dac9310abe041a034c5e9095601a425741018a820e42055c047091a0b7c44583c308b217940058425085200742af8101086606d40e0854717560c740b582510c5202aa20fc18f09450d2602d884e863b047418e8116856312c4236404788b210a408080470bca11645d584250562007487883ed0b0a1192023c459084a0ac400e85e5020210cc02381b58b56161420f83ec808f116421280ab0c52093c22c842508ca0ac4055862121c21894080842b003a0cfc0da82710692011c7888d9b1e6229b458788ec808f133c1588459084a02ac3148101179210ac00e833f036a222c1e1884708e2011c6c38d711b92016c0b48dd4808f101c47688150ef640ec5368acd1c921c640238f91212e3f6a238cde91fae39a476b80c71492016c23843498bca11640da82df07da144434686b705b60b5c00040ab85be11642f2866f01560d242bb44958a66221a238c7d70f0a01c40be85c288cb10dc23241b588e211643388bc911160f0c2f28429084a14cc2948433038206d42fa447188b217945d58429084a13d429984658866070216fc88b05bd100e17784031491102e1778b8108072c8436643df80a20f12023c8a510c21b4402385f70e5e19d405542df88b22f2416f4225896e08943ed42df8bca116416f840b063a27841e18403085214bc2fa431d863a0f7a205c01d05610b7e1e182df0806446c08e44038bca116420142df878611642f282df08072eac16e84f5102213321e1c00505610b7e22c89e1023604740da82df0326343c2b68422820311642e98baf0a2619fc1a48577020243821a4c4590b1210a21a2c34516562cb43488b2e868b0d241a28bb486931a5434b8bc4868b1a4c5db42ed855a159a166c31b06420462165c88320050b0609585cd12150a8627a850b038100ee13e82870076149c128429b80be37fa0d8c5930e79038e0d682990032038c0d841eb89be1dba024c5cb0b9a1f7c02440698046102a024c069009238da043c2ef09be215c40940698bb2021c0348049025617346228c411cb61b441a28e551c2a0b046b6840704420a8436c86ed03d617f445182cd059612c425d84b905da21ec43e84ad09561df457e87cd0a7e133c01a88ed114e3974023847105361ccc3b343459cb612dc37686231ad90b0631180688543217483084070442153449a41eb8da20a842fe412988a207aa062c4b709b6124a043c5d30ae601a603480c50252216404384b70ba6288a0bfc7f702a31d6c4ca40c58092394c03480490bb20ff406281531ca903161fe8e6d09ae1f0c70f40698092176472d80491c2a0124062848d00d21b440a884df07fa204c2d4881f104a12c442e81850bfa2244170817e82a3012472940d58442195a034c0d500d205442ec8e4f1c8e0ff453f8e12854304ac2e6887b10f22bf40c28699078d07ae219842481ab012406a8e52833f2d340d640d580d205440f987cf10ba41843eb8afd214a08542ec83fd03ae0f1c2fd85fd0e961a5462a80d482a30124062406980d2253c2e982ef1c3501a603480491c8901a602482151ca605443e3881503aa278c593806882a321841fe86c30bf9053623081ea809305442ec804905d6387a06ac81d10520ff41e983d513c60f1c2bd846501aa154427988348093174c0cf81510bb20124727814d02e70d5437f404982a205342e9819f0bb204ac0b98e650092043c2db404987fa185470582a11cee0a1412986bd064e0122150c4450db61a9c150805f04aa18747188af31cf505ce0a885d9029a174c0cf802311ba35dc30a8e0b02e6017c71882b104820a0473b82a10c3a39ec227862b09cd0a863b68b0d0f9a1aaa0b9c14d0ba6067c13c87cb0fe22ddc4534151829a174c0cf812b05920a84110821502a2271c3f687eb114a19a425884b70582157409585cd02e612aa160c5cd1c9205cc1e1415185c20bac0a885d3033e053415082150b9608341108e1304121cfc00d8d6e85430a8425883448543174c0cf814d02a20a84164867b03ae1f2482a883b10ce1f1c452906106920b0409585cd0956101c1fb840311ba35ba201c4cf05c243b447488ff064e1734175804716761d4c37b871b0e2638821a4c5d3033e05340a882a1080e12541a2c5d3033e053415084030592075c3e490551076219c3e58afd07921a7434f834513761bc42ab87230692234224ac4b71cbe188c6b842a185920a82160c2eb05d2384a0a8c14d0592174c0cf83fd02a2265c1e384b105820a84164812b0b9a085472484ab099e204c40f882520c2415432f42c1829a174c0cf83fd02a20f1c2588997059204ac2e682c10cf6088424a84cf095615760878d70892b21044e342c1829a174c0cf83fd02a20f1c258899705920b840bf82a183ae1f1c4308b4482ff04ac2e685cb041a088410480050036))) (q (ReplayFast.packedGroup 6 0x4bc7ce850308e513761fe84dd043d222e2e48605a142430426b8604908f0ffc35e447388e604bc7ce8f9b1262203c2158f9f0136412c0098a591c6e36e402e87dc901f1784185447390fe11cc0978f9d0a07221c71b4473825e203c7528f9b025e02ac7d08f9d03d2026c281847314b236e2407c12f1f3a38dc7cd84bb1f461c263fe81328bef0ffc37c84dd964e348a0c9c2ef09be17da03dc07b0271056e3408462825f21fc0974155908e109a0a5c80f136904be0a5819309ba056c44583a7112219cc735870905ce10f427684df0a0243043cf83d7025e193c0aa90729123088c734488b82b6137453482dd1ca9056e0a5819309ba056c04d84910f7635b20adc4ed079a135c174843d0fe62dc4850815a8ce7177c33944dd9116064c0a5805d09da1d643cc87250fae000c41483a70922375400c87bb16ca13745c080d3026208341fb8a109117052c443c05d10b3000c1e648478a321104844470994d60b7470c46a98d3e1992248c3ff0d7a2392247c53f0d162f34214842b08821aa45b3862c890f017402f8e0687df137c4284193874e052c0c9907903260fbc2768ec287df1d643cc854f1e3a0bbc4f7419387de017402f819287df33ec1e6414b90fe052a09cc29f049d044e18585e10b9e041c22d8931004202ac12d8c3b017e04e424781130921052e243814b1262116c4238861028e0fbc232448f8c621c2412843ef804216ec05e42cb90c212e20dac9ff1c1505a6109848e8297121c4238169029606d4165805d1c02381c20489ff0cca1a7c70542cb82921c944728d88836b017c262872511ca13b46eb414b815612340a385e11532052c1ec81930fce23920c9ce01020a37ea0a5c48d028e017c00181330596163c3f58ddb05ce3682071c1b508b600742dd840f02960fbc48385090326038c1668a108973119425c484782d219a4243450380be140a243c169090e21fc3a3884700ba2162441c09b0f7521fe546843b17922a444dc826d0e1215ca2c0c58102d921f6001813290b339944ff8e52908b1eec6f04487908a121c0b4884700ba394c4ff8e6501c227fc42c8e64908f211c0b44859899212c427a855f052521162438169108a211e39280030266199425880e1087a3fc2422c05d00be380a41cc05f0b1d153e02f84ec82d305a41d3854f0bc217942438847126220e4422885890733fd47fb88391d85211e423814710b2219c422887988b60084430886d886602f2422c4c5108a3812433c04314b1038e071829916a9218622b831e90b3113473448479fea211472a483980be0d0a076c043107203b46c3483991da2bf44d1454f874e153c7f547eb80be18aa2a7c3a70fd605a4243c5cb090d13b6392843c88f3122c229c4e309c21192188c5cf0a7e114c2148cf507ca115c188445389c226aa0f1c47909da078a1d3c0f105b905a622981691532211c1d385d10a9e3fac29887eb9cbe01743288f268a9f0c2c2a7848700863b0c72a804f05de2d922a7c30b1532121c2a787eb1db63814164805d107229646c347eb80be1c943eb88de8a9f3b0c02f8a590b1e37521d3c5d302d3114c4238169201208541d385d10d0e3fac35082e90cf50e9e229884702d240240958feb098a3b344228e5f136a377c2a782270e8e1a820b4c30b02d2174434383a71dae3b0c76d8a0b1d0d0e9e2e8868704ea1fac1d3885782061f5a3f5cff5203e0ba446f9069138d05a618581691dae211470287eb1b0e268c2a7812b14da1f3c83080130e2d211602e81488b1f084c281c853152d05a613a805f02d20e9c13c87d682d309d402f8ff502d23cc2229c4531532211c28180ab0616408c76c805f0b1e3fda281d00b0a062a64806805f1fd6163e17482c91089114e229858f01560c2c42384c51db1214617787c48b1f114c423900b098a140e3398ecc898b017c0a4445390a24044804853f0d161294095848b0b2e140c262845308ca18842c7485181564074423c4a502560b7240cc8191eba17a47b948359eb6179c7c048198bce17947ab48178c621352409c85110a920461428baf1aba23f460347eb825603623efc2eb06591f6e1758b0c8fa7135c42747c38aea1e5633f863482a30544453478d8a0e1aca0d4c441035108b6141878d070e24041164663859209e433147899d420d3474e47858ed61db482a87cd08e9159622083f70ac91d9e86082bc8cfb08dc33e475b802638ba311c6890c451cf617588448e67205c3e6876c8e470b9c1aa46939ece3e0c77a86931b5d1c6e2ea86168e2f101c3fb82210e230b0c1c146f180863d9236cce971b5626d471446c385de22da35bc215116d1aae10988b68d3f12c4070430381360c0a34ecd4f1049158e3b6875300ee1f3442e84b10ac6075a27bc4f70e7e09c417087a50fea11043e9469b8b92430434c45b7885616da34cc4d711691a4e16489dc81ab135c06a466f830a1592334c09b14b1197e00b81de86ab0d544ea465d87fe054a32cc13109b9195e1ff83c68c7303c4087463390a222d2317c5d50d121742315c85320f51896508852b0c2d188e2ea85348acb07e428986cf10d911e623c85648c372bfc0f842a98b0a0aa22fbd06b03e112be2568503095d164e2f38ca8860b0c142c983148b6f19d431b43bb86ca0eea0fdc1fb014d15ce31d85730c7116a61d5828e88a7108c22988b88ae7) (q (ReplayFast.packedGroup 6 0x12341a1861d07d611e41aa89d116d10d5630e855b06aa3bba2adc61d13a10fae1a183eb01e60ef61de8f5487d718741de8f5506ab0fac00543439f963c9413a81391eda03cc3a6842b0a82002c52487d715fa0f2425884a907ce10a209cc27500be01642c78343088237740c3900080830ebc1c0804102723efc7ca8f0701e20f2c45a82e702f210f418780e51e9e228c2a0874d0ce2020c22b86f2827304e47518eb103e239fa09cc13906aa121617483da86ab03c477e800b02f215a47a2417980be0cbc03e41399f3203c47858bd305ce1f5482a81391ea615045b18327009e05e40c48e428273215c5e94041875e0e0409c80f100810ace7f384851f1101060208e8b1d760b9c005801d05660d520b4cebb05ce0cbc66d8b711a4e1fb406c903b05662e0a020c1690ab6165c0208ef70c47017c197879720aa2d4a020c2e702b2002c00e80411b61156e2ad85971eb9156e1978f1500be01f20b4cfe7001600740b48df6890b3d0402f875920761e5c82a89490ab640ac311902c827303c409c41f18c3a146a0a2c8d50ed904e61d783810272051430e81c703e10fae2a0874d0856276425884a907ce19c20f8c61d1d020bac3ed832d065e0b24749848b1d79051675f800b003a3a3c6c782e70426276c0f882c305921f5c3e78ee920c21c5c1c18543098e046c77183f709c20fac0a284850e3504e61d781390cfa002c3a6842b0a82187421483e70c9f193c254467d8c3a002c00e867d0d2634ac776469384ea1d0c3b68213051a364233ec4230c3a34ac175832d0fea0b2426785431ebd18ae30e89e88ad315042b44139875e0e0409c862b0a82002c00e8f191b462274164810b1e8518ae005801d1e323bec41c8da2827304e42cbc541001615a62148cf507ce115c25484c10ad104e6005801d0b2e016c02f8f611c6636d4173821313aa095412881390e3e128a2cbc01d0eaa1d64532903b17a637447f486231fc60e7611084070739122e2a0810a87a3090422083d088f30bbc1ed442385ce0f6a1dec61d0f561db21c0c0f10d1614fc2cb848b09c60e041de847908a2108a008c01103bd171602883c68b570bbc3fa86ab03e6133c6c181ed1d891666177862a8ac7088420385628b0b09041e8c27100b10cee077833a876f17141db432186420f4220ac5ab0b310e562c2841486cb0d941ca467381de246a2e2c12b0e0916560e780468a6f03c42e2425794ca3fa20c6c5e10cf9055e35680230bc21734344867302ae19f4079800b031a138c29b82570b2a44b4254452d869a3c520c6c0f3038214b40c646738dc22b0c11a873e8cb3198c7a1418d831a1bca2b4c1c101e614b425485690de5193e25889d88b0303c43dd453d9ca626d46e94535888209c40d1450f859216020cac1950d490cee19d87d10d62246c29e86c089d3214c52444a794b2360a1adc7270d0e0cec3e8835b0e261d0434387270f0d123e4bc8b8088e7083444f440387fe000c390881d099e2dbc32b40b1a14a1fcc05843e597023c82188c197140504be12f81ac81db299476940e38b1a0f942314047874e21fc023404b92461d52023c0470096139c7a58473089a38ea023c4e7008d015610989d4808f0e9c02a8047011e04bc02583111ede203c49886f101c63de42158a5901d90c4624882231b5a3de43398f7b0f7629d417384df0a02206c86082bd03c7192c327840281c70154023893110ce21e202ac4e7008e04bc02580e30a7e0b745e6842919ea041c003800916d2117c7b184410856274c5e18da91ece078c15e81930826209410680550f3a1962071c12f00963d92023c87f09ce04bc0258047074e38ac15d8e98808f011c097804b1c4e3d94247805b1d29011e097804b01c6011c29f868b05ba10a4213812b085613a429a84a507ca0c4425384b10792143c40e84090d25011e7b78e2b1d323bcc023805b05ce18ac7bd40e3825e389c77780751d2a03943eb8adc809721fc02540759ec602ac7b4404b89ce038c03a804b03363d1a2a2c4d905ce23d440d87a1214a43044bb404b89ce038c03a8f4700963baa03ac4e700e9044e3e689c480eb044c03a80e301361eec0cd85448227038c03a87150f0601d449888830866044a3c1cf6304623dc238ac80f1ec6026c3dd81691b5515162488da880eb139c07180751c4e00fc70740758a8a066c03a45458f06139e2a2844f06761f44579863109ce0e2c38a478380ea038c74a85ad80b62162274ce291d2e0aee02d84ec80eb13a415d804b00ea27842a2809b0f0501d674280751c2d13a615d80e303d2012c73e8ef11c1e02ac77b85ad009d0aee274809b13c2151415d878388ae0cec3e886c102f50aee7608e5300eb016c04d844f085627842a2875d0f060aec379817d12fe01d215dc595057513a60718f631c4e038c74a805b01c6000c09981491ed612ec7b340e390fe038a0e3c2e90a01038e246847301c6294c09781c71c2213a46c945f7920e06b414c8b4c89d301742fb41c7891a220c44840e3891a2244239812f028e231445c81070a72116c49881c70aa2038c27448c5820a3c0245cc12f117224c4215880f025e13b402e8e3d1ad210f457e88ec9173113471c41c7881e071a10fc3fd043e22de59386da912321fc44848b59d4e02ac75648a39c7202ac71f489188e604bc276850380ba017c6fe447390fe) (ReplayFast.packedGroup 6 0x1042a9416986ee2dc2026c20d0099055e6ac8796817b0bbc3fa40418082008422d8671017904e6175832d117a0c32090cbaf0aee144a05ec425020e2f242198533092a02f4270909c813f174c0c6409d80ba053a049c731093d0206127825106fa16a4251407f80b6053a020c65f008101a602e8e0c80c7017c2cc404181560102026c7cb0fe207541268b70808301040028007009a01a47528e831d8e0b74765806307123aca034c04d00d23c84034804d1dfe010400382dd00d2013403f809f1e4901fe026807f0082001c16e80691e4a156c777407f80d20134020807f0bd23c3203fc07f000a0874786407f800e0b747924069809a01041e580691f4201fc0f9807502021d342a08007000a0274122407f800e00141e58fc700fe019c03a4069809a0104003800505ba01a47d284791f1a01fc0338f4680d3010400382dd009a01a413a80810a82024c3a6409f8c3a1d3421581010a82001c002824519ea115c37989d90ada12c41aa4093885629243eb8afd079212c422984a8810311e409c8f6c80d3001c16e800500d215043a6842b00fe04d44ec84b1095213842718cf509e6070203fc10102f501a600382dd00d20ef42f48005043901a67e58f6d00cf17a400283d10489013e04a80930f490136026804f1d16013c0268041000e0b747738ead000a0bac0348ebb02d23a740808245061e0eb412a84e11136019a034c041009a013c00382dd1d5a0014034874d024210ac34481571dca3b7c16481cb069d01a62f482eb048a09042288457050201a43448ee50592226c33d8255041a0944104878b0679013e0268041000e00140278f0705ba3efc0bc809f1e9d013e0268041009e01fc04085e102023ce42628ef68103001c002854f048a3bdc228845707cd01fe026804f00fe17a478a407f808201340278005000e01fc78a808102f715043a6833f013b33d422b838081033bdc02f832f0f2e415441d809d1e7d01fe00382dd1e81013e0268041009e001c173800500fe0564040809f8a821d343388cf508ae1bcc2b681c109c212a408083b28103206c072875a80ff07a416e82b30e9a206c18780e5010239e2027c041009a0f2c027817900fe040440c407f800e001404f8f5d0a821d3418482450ba2115c34486f31fca01fc532805b1c99027e0038005067e114422b83e7067e115c22880690d123e1c298905d14c9013e020800705ba01340028fe70bd20b7419f844108a2115c2c283e71f110136020804d009e39fc00382dd1d6207c475185e9000e0b74758861d000a1f6c193832f1d2209041228541017205ea027c04d0082013c0c082e9013e1874355800f1af5060604f8e810c3a1d4c83080050bd213dc10681d705923a3434483b70ba1027e00382dd1d1d013e0268041000e0b7402782e70a021874003830f04aa29644ea82131b1d013e026804f008102760858543071e1572027c2eb009e18743fa832d161a133c164832f00ce17a40808e9280cf001c00283f307ea0d4c67c84570d120a843df8e9e809f001c16e80051d7e17a4120824508a2115c03485cd0d123ba444d825508e209442d986ad012e184a026c041013e0134027800705ba0ba41ed8f0a809f013c30e87390ff23bf400285e90482019c122404f800e0b74785404d800e0b7402682e7009e0b9c2118a631c85013600380050316187417581790fea1f6c0a784cf064e016c0268f451c6a0944040874c809b1cc416e85e909ee06040d08cf9009a110422b81fd0f4a0a8404e8093095225ac2a086d483170b747cc85e90482091413880b90882114422b805900d23d4c2e6868902ae15043a6818b12560eba04fc041013e011c1078485000e00142a78efb0a82040433881af0759083e04f8bd30faa415417387d70f3e17c40c282750fd6108c0f4907320620c3c19382c704aa094c4ea82a5041e0a3c1b383310ff60c1c3a287490d91027e020809f06860e2c30e876b20aa0e6c13887a5088219c42148eed0a320cbc3af439b84a60c9c3af883b0a32042c78b438b800e0b7478c4343808200141a183898bd20876120821d04890d0e02085e9000e0b7404f80050482091405c845108ae01a42e686890736001c16e80050bd20914228845700d21a2477d805f0cb1027e020834305f2027a0d7c4e1127a12a204fc2eb035e1cc430e8b0d029e0c9c128825304e20a943d2828f013e0e241c58a5a835f0bac00382dd035e04047b0805f0f8a299426785431fd106be00382dd000a0914220845108ae07f40d78f6107cf15043a683818de615b41d983558382138425441af85d600140a3805f032e01640d789e90c9a296a1a1c04106860d541c0439b8a821d340c5815702f615ac5ab909882430c2409043818bd2001c00283810482091413d80b908a2115c03485cd0d120e6c0ab85410e9a062c49783af82f615ac84c439b9f16299402d85311c6501a603484e108da2e6c0e0438185d617a4002805f0eb222a442d43558c3a1f6c27b876d064e08341cd4343800e0b72020c3af00820d0c7d08fc71e423b1c1e5835501e607cc03a43559d8e0f2c0f980750a82002c33883e70a9a0eb20f9c05f0e4a1f5c1778851170207cc26782131ffa07b46ec434380820ebc1c083431d963a947598e8300c7187403185aa868701041d7838106863e947c684791dfd0d0e02083af0702))))) (q (q (q (ReplayFast.packedGroup 6 0xab41c38327066e110422f845504aa0bdc2f18bdf035a05c40b281c1032a109c061842b01763fac5e18ff48177082c2879026812701b47d3407398421eec00f87910506074c03980bb05ee178c0d5803d055a0e1c0b281ad034a12c40498fef1fe61f6478d40938076024c1088ffc8127024c30e8f250ec63772049c07703922212039c7bb003e1e4414181d301260bdc11684eb0356178c01e82ad049e0e1c193816504aa06b40d284b100e6350c79540738832074c039803a81271eec5148013050613ac05d85e3007a0ab4127838708320c9c19b8255035a024c039c50f00e5082e3a98b0d20c20b8427e81d4834b0b341fc837b062e0462039c283032a22245ef84410abe050428b84b1099201cc6a18f2c80e7135c03940938c7a01b47d78f011166024a05dc01f04160ed41c280ba832b0c8c18c83f88187030c16b886e8187132408c88bf028206b205dc01f018602ec261820682ef074c4608f32808b0a0c00f8a2904a61c3c1c385e3067a0e841d1826f06fe01120abc4db02ae065407f40e38f560e62015c0e3034a00aa04fc09f03da19540bb851e872b0404387438f820a39fa19fc02108b6041c1ca83fa828713ec120833f0e6e0a0447883ad035a103c0a1434384e2110418f421980b6200201dc06d074e01b4078803b06863e547d0838f1e9e3c1c32882e700ba08621c7c03b1f4201b43388f0706d311041a9c76708790d0e01d8fa11f7e0da475683431e9e0cbc08187f116e20bac783434380763ab47d0806d0a820d0c71f805b06a63c1a1b4c03b07aa3e8201dc06d01e201b416e803a86871504546403b80da03c401d806d071e00ec1a18ea5088a3e941b48f8d04ea1e921a1c03b00da0d0c1c7c9b904da2a441be838f051e0eac15584a306122b121c7c3cb0b3d0d0e01d8369071e187401d83430c3a01b41e586710a821d34678842b08c616343a984a9208e32021c7ceb11c860aec7cc436980760da4036810f0c3a0e6c1d787530b92218c823838f099e15043a683dd09510ebe4098d7e8737110422284250ce235fc215838b0df10da67588e43088a0da40878dc286d3016c052403b80763e943dd8db906cb0ffc157c6bd069900ee03687bb073600ec18382af0b9218747cc836910350abe1f5838f0d7a19c41ff84411b860f446db403b8f761a240858ca90bb2150c26385290a66150412685bb0a0e19e435982d700760d9412989b9049e170c5f982af000a02ea1cdc7bb003e0a0c01e870f11121564127839108aa2fcc1578c4c871f1af41ff8d690fce36921bbc4df16e50bde3bb8c4d08fe096a156c03d066e0a0c12783b1055a0bdc1fc43699f320b9c78543438716053a171c03f1e0d08963d583cc80db01b47d08fb3044a3d3c0828f06844b01b47d98fa1013608942208f07050f22ec1d7422580da3ecc0cd8f9509ae026c2148519092e210c81f8699021e3702036c06d01363e741128fb71e060d0c143422581360e6c7ce406d80da0894754844505c6011c2738f911e96017c78188c9056601647d883ff04e20da2171cf9d1d5211147db861d0b92430442a8dbd05c62b1c781801b076d0b8e03f8e3a844b01b4112887f09ce0e2c17184d7069d0b8e2738dfd110e3a42112c06d044a058c752844500523bfa112c06d07960ddc01f82250c3a3ac47cc859f05c6390a112c03f044a0e3c7cc4225844a00a21c5c503097a388a14fc26d087626e414f8a4a844b1104222842508523ac421585190c3a135c3de8225092e1ebc7558eaf10860c9c2f185d5207e22941288699077218a46bf86cf22c101b60368f9d07160e6e02384e707363c0a1c5c06d1f6e3e741a1cf0309be23045b9838b1f2101b6036860507e20d347d2406d87ce04141e584eb00da139c460834280db230403643f189ce3d1c26b88f50ffa21fc71b43e787ce3bf40238f0b0c3a17243dd83eb908e364a1f3c70f0bc6135c4448f0508820ff41088b5f096e20948608f0921360d3424b8f0b0a320c121eac8c11e0d0f4626f82ef0d3a0af205ec4df01790e3e26c838e877b0bac4f742879d5211142d8406d85f20bac26c88f5214a1fcc5b8832704a609c414390370e7601b47cc43b788463e421d9c0471f210e7e1cf83ab051e0e1a18fc05b063d0ebe623819514050e6e7c88f4b11823aa42228310871f2dcc30288aa871702c445643819d46016c71a43779e1618141a64369893636f21b3c3ff06ab1ce481f83d516ea17121a9c7250fe22d8c17584df064e1c1c0ab434f888a18b21a1ceeb1e8e00fc7a24331888210ac4e9431f818e289c3ac430d8abe0c7a171c44500b606da152c445172d0a867cd8f8d054a0c347cf82a11f3a155440f8829208e278c21589251d4a1e8c77f42a19f3e0b8c2ec8ca90ee204041508e3685c70b8c7d14307860e2a42171cf9f010e3bfa150c2a11e8d067e02e82e2800300040cf432d88ca155a186cf8d008e058a183cbc9087626e4546826d05e315842b942e38a461f4a159c44500be1b6a152cf9b016e3e7a150c05d09b909362af820f88ca1092104c3ff0d7a17220f9ce0b065638320f8c0411db61d1c76e418785d6136c3cb82b10925014e03e84db0df60bc200ec00f003a01040f68411030e16341f885bb00a506be2ed86e480a714242d9805283430b8c87b418d8bd20da20c5c05d13d10606020886682f7) (q (ReplayFast.packedGroup 6 0xd447688a7019e15e2176c24104e217a4011824508820c7c30e8e2105d6136c048887b11560b362fd863f0d9902463be879f006a024445742c5848209c42f48023048a110418f82790eba000c3e587f121be029c06780cd0cca11d425a82c7055a0a0e10e8282855b1d54823803d086223b2141c0411cea080e02184d080a702ac029805b040608be0648d748407032c054c5e900460872029c0ab015237dc6cf8053029d02a60548801019735e4064c7710bb20c1a054c14f0c3a17a401182450882090413887970eba1d540019055030a437c830866508ea029c05484b509660b1416380c901960d046d182eb09b61b320e6c241068609120e0c6cf01bd054e21588ec813f031c0254067831a3b92015c15300ce04ac04f8ec1048e026c7f585a1094a3d8c02f853f179a10a467a842b0055027e03381530082027c0aec09b1d85027e12082710bd204ac87b8009048a110422882830082027c18f809b008221fc72a409f81363752033c15300ce027c16e8fea813f3e6c76084e71ec6017c04f86551fda043c6e984690442012c3aa80c71ca6004c1ce800a813f017c43e8ff080cf054c02084e700ce3b0c74a809f0caa3b2409987fd060e380204fc4a7013e1a3c66b872c813f3b140208ec31d4a070476440678046002c273804102ba073432a809f0bd2008c1228441048209c40338da9063e21fc713406780be019c43e8f2282bb139c011800b008205740e6cf6500ce3c720aec15d14b20b346dc415d8656139c52c815d1ffe3d9c0d0c7ab026505760ae8f6b038236a20aec5e900460914220824104e202ac43f805f0342073418f8279029e057472c41cd804617a46ec883f02ba17220d0ce5b063e376a0a9c15303420ab40788c59118a3e9a0d0c153074e0ab4186824702560ab417680090b3e1cdc48384e706761a1c32a84d30e4e068419c824b045e06b40e682028677026c350826f0e7a269a176c3a705da0c3604d8ecc85db0bb432a859f09ce026c806826f14c90bb609582470012167c39b890709ce0c3434384d30e4e068419c824b035a0734101831b05da1ad2186c09b1bbe4024350826f11410bde02d805f1c510a0e183802f05050ab602080070a29054e0a982ad05ba139c7d388c51e910ab615680411d52139c16dc38f1d210ab615682cd8046002c00985e9048a1104120827109ce0c7c71180671c210ab6011800b14b2139c6d280671b250a0e120827b050221842f48907035a2ee420784b884df016c54041958bc618ba0a9c2dd02a606520f8c2db17c506560ca81f1004613440c6826f020a139c1958e3084df008c268818d0656387a0f8c02309a217a47028241048a139c13884411c56016470c4195821e06540f8810509ce167c71441f189ce27fc0f884d11d0a36647788f2d00be19543aa839d1e5107c67018e291cca0a3435441959d9a397c6ef801306763dbc02f875514ca40340058655073a40220a9c2dd02a629640ca8a59004617a437384e7001609bc14181f1020a0cac74f4283831a299402e8e9884df17a4011824508820904138805b00ce0c7c532832b1b6506560ca826f06563a32137c18d1d0d06562f48023048a1104120827100b6065418f832b1b41065601185e90cc500ce258811d023605f40988071077e00ca0a9c195021e054c766810509ce3a5a0a9c05b0eb21dec2738a6502a604146d58f750e3219547b84195832a172c2f385e3021e082c76689ff1da608b639b80e10962132426582930386328407c420b80b636647948439018e088402541f790ca1c620cac1951d9a27fc3a38ed2832b016c53287471e59054e02d8ddf201a19543ac90090ef61c620a8c44707a5024e344856280e700ec7d54045803e03c416e8395008901b62f3874680a30144476401f9842007a01ec373114d007e03981d303ee0a0c3e8801f012600f44dc815302a23d947fa8feb1caa01745b284df100500f60e9801f012601cc141824f04aa00f419c81f7145217dc0a9819502a23fd47f58ff71ff20ff4368800f083201b46ea8b070c9233aa0a8c283049e095401e83270a1e40344608f3480db3fd46ea86a71fd5007e04d87bb050601cc0d287d102a226e40fb81d3003e01b47f68dd303823fc200fc4190506093c12a803d064e074c00f822d0a1e082c8098de5202e101c67586430c7e0bdc1c68b08845b3d2471c87091f59054604d815082a70a0c01e83390bee065438785cf0c2a0b5c4394151850601cc51484d703a600ec1278255034a08b4137815107fa054c0078dda84df07dc26b83511ffd08b603981a503a607dc01e828309ae00ec1278255064e1f44287822d020a09bc0a887bb00e606946d0426f850626e40fb88871ce508b67c181510f7636ca0f5c7fd138907263e086cc838312dc37641ab888206da036c06d1f35069607084c909960c3412641138226229a0b2c05d01870ffc45b86f880e730840e980c301260a0c039801f04a6093c1c3825502ca051c19e826f06fe08343bb81d508821f1c830903f0ea605dc30e900b057a34b20bbd00f057a3cda0b2c70f0bc6074c0b28ffb1fd63fdc5b48ff50c3a07aa0b2c283049e0954129832703a6007c10581650c3a05dc8054165a01e230479b40c3813601ce03980448177136c3fa40738506090403981d301261eec00f87910506094c444824f0e1e) (ReplayFast.packedGroup 6 0xcc7608dd301da3d8c0848e5300261e440c482690f360134038842b04aa092c12f8337118606b47f682350bc6081418983170ddd04267f9805b009609e47f68811069a3fba076c04300663b040158ff300be148c42784db1e3500ce08486390212010c01580331daa361407880ed0a821d34049842b1da60b2474281cb1d9e2044768861d0fbd03b60218033005604242cf8e971c0601740a78ed50c3a3b442c980ec821300ac02180331d9a050c76a81091d2e03bc0b48ed10a4a0a1415b80bb000a094c12a879f1d0a0c9c44982c309b60bac6a18393025905a674287c104f5050e76a861d1da20a141298e85064e17cc26d86f5093d04c639280ba82133b340828e84819f1a24263853681771f2c3f880a68153004c39b826d15220db420f87b4814f179c14282b70cee094a049c689021101c612986b10ce614ec360406f85d602ea01ec03d084d019e0ba87570de500ce021859f0065019614282b704a60954033404d911e093a01ec08302e900ce026803d0066010c03286031cbe065428f82e11cca226c12a801b0a4a094473183270545019601e803300860134037805b003614940ca860300c901be02d80330086180c53286392019013e398861d0ca500ce0218033009a00f4015804f032a397c4088e630c3a1ce4452827b1c2d013e026803d008600ac73282c91022398c30e87df1c2d00ce0198043009a00f4015805b009e065413c834d1022402a027c05b04f22994408806e8067010c026803d00b6178c0198285056e094c12a8725064e1f2c3f886468067016c2f1804f018e000c3ac875514261dec3c082c301361994019800500e208340e882070da609c42158b13063d01c6258805b0eaa1e043ac877b018e01dc01883bf02622674038404f80b6013a037c34d202d013e4008de2809b010c015803d1cce016c532901b032a403c04d8f2f020a01f417582831eed00f6027804d008600f472f8e610c7235bc110840700de398c2928285048e0adc002825304aa0c9c45388930e221f2a037c61d0e6601240498e6480cf0c9c287403d809e0134021803d00361494021805b0c720196400900a807b016c01e90091bc2029c5328593202500f602d8065056e299412a803d1bbe164c6f2406580b6029c033404f809a010c015900f1cce405402586391bcd0136021802b00ca180c037804f050a0adc123825304aa0c9c44982c3009a39842038221114e1f2c3e4838320aa00140b4404d850a094c19382b704aa224c161824700b6031c13c80030eb21d543bd8781009a19940028032809f029c73084071cc6088430e875313d21de40278034814f016c400804b202101be6b7809b00b601bc2928005030e082a037c05b00cf18ac6f140659cce405404d804b021e379a025c05b03ed010e025804300563b2c05580a91d8d012e032804b02f6008c2f48241048a1abc60f404b809601940bd80430156008c2f48241048a09c4220806701520c7c72c40678156008c2f4821d1bb101960258043008202ac0338ff70c3a03242f48023048a11041208271008239540328dd51e3a01640a18f6480cb016c063806480cf032433480ab004617a40338091043a3962033c0ab1bb2029c6b6406596061d42025c0430056012c0208ffb004617a40bd8241048a37741388441063e3974029c09b09a1012e01580430192400472e80411ff6026c12082710bd2008c1228441009629646ee404b80b61c6406381fa808700ac02980410156010c0378ee71db2019c52c8d8b009617540e68e9d020a3a2a025c0ab1dbe0884011804100863b642688e091d160bac26d804b00ca033a037c06f004617a402081f3004617a410e818d1dd217540e68ea1020a3a3a037c0230bd2010403781f3843a3b72037c5e9004608740c6804100863b8c0648a5903e6363c747840704420bac26d804b00ca21ec45582cd0b910196203877d15fa00d403288ec8097088420387250fba012c3e5806e809b0a14168857f05c2013213dc4db16e5014e01185e9008200ac055805302f609ec1568deb04820914021827108820c7c2688e6a855b010402180230bd208740118041055a134473742ad812205ec2f48023008208746f7427b80a600ac13d818d0082010c01180ab0bd20904122827108820ab418f84d11cee17540e68e2f020a3872156c18d015637d42ea81cd015636c4140c1051b3d09ee01185e9043a008c0208043031a0ab42688e7b0baa0b1471981cd848209ec14085e90046091405581cc858b041471042ad8bd2008c1228441048209c4020804300b60c7c6d1810505d601f46da8283864e055a0e6c3ad09f6103420a81ad046a185a053c61d013f016c4f4407780b6027a029c0410056219c055804100a601dc0488043014e032473540a78046134401185e90082087473740918bd2008c0e64077808202ac01185e91bde08746f5405380460104029807700861344055824104e217a4011824508820c7c0538e791ce2101c1108e1d05d6136c04880cf8fe222ac40385c8814f0104021824104e217a4011824508820c7c05582790eba000c3e587f121be11d405382c7019e033433284b5055a134473840778046010402184d100a6090413885e900460914220831f058a0a0c011824104e217a41228441063e101c11082ed00ee17243b68785096a1df457e87cd058e))) (q (ReplayFast.packedGroup 6 0x29414285bd1022094c19e8151120606a2076c9c51ff9033e3d58829079619543438447056605440528441050a43ac1b08a84814f1eac4e28dd6814b08947fb4091844a3752016c023005200b402f80c2805b376c0d08dd5074e37743d58103138a375c408834d1bb100ae2228854805300ac0048023005200b46be809105ba3a841b28e9d050a0adc1298255064e044c2878e9b032a3a7a048cd7d0012001474c80a5108e0602016c02d005200ac004800500460b74048854302161a240678195099e14640be80a7025a0424076412d8bce0a142de85d1039a094a084c3cb1dce3b7c0a1876e81db1e5c39287b3017605841978ee6814f002416e83cb01da017405381ca81db053c390861d07fe363a048c00905ba03b40488a6500ca0f2c096409181223b946c680bb07fe430406940ed87960264532839700ba1db4053c61d0b3e383204ccd8d06ca3ba2016c02d005206b4015802900460adc12a828504a60c9c00480050176224c86090a1058602646c38e8707fe034a04cc0ed0d3235ea048ce8b00ca3a32029ced900ca3b6a016c023005200b431e8053020a35ec42385c90c3a05a474740538796361c2cf81651c0900b61e5802d14ca01740c6402d9db604147464029805600240118029013200b416e80530bce0a1415b85bd04a6095419e832707420e8c4808205041a09240ca81d50f9241542878b7105d63be2029c009079636c40298689032a3e041b3804b0121014e1e580a700a500b60118099005200ac0168009000a02961428253064e0adc12a80bb1126430485082c3014a364434c8ef2814b03b405280d281db136448f849709621464131811c805b0f2c7bd8db11dee136401680a780b60422016c3ff0df22c9c0164099805200ac011815700be0a340028a65014e017c3cb87b30216033c0ca851902fa02640b08a2501d9029e02f87970f3a040c3f887cb014e0ef479f4157804600a4081828d00be02ec1e680c31bd503b64e28f3880a71c9453280bb1f0d00a601580090046014c01482dd0052055c02d83cb02f60ffc076417b8c7a0f2c35e80910b91055e222834f0b8206d2014c44502ae05ec1e581b7088a18f41e581f30e3a0ffc32a8d9120be00a20f9c44507a6207c82383c50856109c28c883082f7016c1e5817b13fe06de2cf826e82f70f2c2cf8e3082af1b6c05281b707fe3642029c4450012017c146834f1052133c53280530a860b7440088551bf1014e146882900be0acc2228a6500a6017c0a7861d051a11140bd865502ad014e02981b710aa36820e6c33d06c2240c33641cb80120d9c1aa83fd1b1106d653286db07fe36ca052c3ff1b59014e1ff8dec8057008c01580a50a4a014c58f86bd03023a641d38788830327fc2e48e9f20c605a632a818080a7149402d80531c5e134404d8d0a80a7016c2928053074e156458b82091acd014e222805b0a4a0f2c02983ff10aa16bc40f9047078a10ac21284270b0e118c2da85470b3e12c420e80e11c61014e6d680531acd02962928169074e02946be9063041102960b485590a4a02946d88e2f14ca012c7c381951f0102960b483a70a4a029482f89e882d314940da816920c6053a0dac525036a030c6d841b5900206d4052c445014906d622283cb1b6a36b44ff8db30db6195438e41ad9d16041476c402b8056149402e805f00460f2c0d683a70ab238340da8d62835b008c015852500ba017c1e583d9035a06d60a18208835b06b429283cb036a167c70241b58136134470680490caa08b20d6c3cb031b167c0da8e04805700ac0118525031a20040618d8a831b14943d58a65031a20040618df5138a06546f8418d8a4a200406182811bd500ae011802b02d2363c0018a651dd206341e68edc831b03c4344840283031764116416994ca000c4e280c31b1219546c6402b804600ac3d58525030206342f18168831b1494532902d19520f34812418194ca1eac159834f099e06042a18600830311140bdc82910aa0f346f7402b874e149401585e302ae05a63d589c5018637c20abc7ab088a20a44e28855079a37a2015c3a70e4a1fc453287ab0a4a00ac0ab81690caa0f343514169938a1d1c814415794ca0acc1d381570caa030c6d081051bd9055e3a380c307fa37ca0a1c61d025b167c69341098b3e38ba076c59f1acd02462cf8b16809b1a2c20282dc80571edc2a4882e804700ac0118033803603bc8c84023804600cc6dd8ea71f3601347d3802b0e9a167c2158e3900b63c0436987ad00f900ae01980231d4e00ac7d78f9b1e9205e4780404d8066008c7cd802b1d4e23147a4804d000a00247808091015238e2048c05b030d01367d7852500e61e4410c8e38804700cc02680411f3a19a4019804d1d4a36e401180ed012238da076c04100a63e72026c023009a0104101404d830209cc026803301da008c084812d071222d2096c5e900460914220824104e202443d28e3e821303bc0208dbd1afe35a402d8109064e364c1758156821301f46c940ed809a00cc01185e9008209041228271088203b408482db1d5104262f48023048a110412082710082024471d8e230a460cbc3a78e1081db01046de8d7f1b4a148c197874f1b250136019802b1d62390c0488dc2808715040494033809a010c0198ec1005618e46e9859f0212394a026c04300663fac301802b0086) (q (ReplayFast.packedGroup 6 0x35fc1ff8e7f00760a14129832700a500f636d844110921092015c023005200ec142803d0056179c12985bd01220cf44818d5d00c902462f380ba807b008c014803b0a4a0a1400d8253064e00f47818dbd07fe014e26f884116c500f601d852500360adc244824700a6364c1ff822509ae1a643908eeb104a016c84d8e11092e146401e405380760a14129832700a501961d083a31202171a029c2df0799013601d85e7009900ae01180290076179c1e58525193a091c14280050b7a094c19383390b3e000401587250fe22dc41708321040900ce01180290a4a00ea015c02909ce0e2a014c05300660194014802b02ba043a015c0290056019401480230122180c76c8e991dba0cbc30e85c9161a0b8428f8a051dad024603280230796167c0488e991c0a01745328edb0caa038476b84b107fa0f1c40a903f01a63a1a048c603005100ce019802880cb014c014801b0a4a00a40198091004600a403286031ec90196053890700be0294222862b00ca3fea053c7ab1052029415983f7138a03542f182370a3e126c2e989270c2e0c6405740918052006c292802300520f2c2cf8639021e00cc04d826f00061d6453289c50f32024479983bd1ef5024600188290e4a006c007815f021e0f2c22285c90db618741fb809102ee134c32a832704022ada048c01b203e178c11b862480a718e4014403780be033a015c01b0a4900a601180370056360c01480530ce2110458d813680a700dc01580910052008c6c18ec3163605442f38053014e1092048c023006e00ac76380291b062c6c0a880ec805700a401580910bce168405dc0530e990246014802b004600dc093802901e6008c1e58cf10a820374338874d08c610ac2c6864e8057008c01b8029005602ec01b80290046055c08980910efe2f2c4088e550e323fd2089c023005200dc0ab85e7056e20440298255084a109c08984410a32311c78f410989b2066205dcdd501761d942f38bcb00a635b4212805b0356365a05dcdd51bb620ac6cb402b806e00a401181430412008c1ff81610bb202ec42387cb021210ac1e28815207e00ac096410987fe0f2c21284270a76118c23d847d0c6e095408981d5041a249c0848ffc8177038405d84b10b5d05861ff815702c23fdc80187e31e410586222861d0b5e10b4803415787fe054605d8855103e411c35f83c4828700a40118dd501ba1fa46cb40dd89ce037209bcbbf02a103766ee861d1bb103567fe82a51fe902ee22089e080a70adc142862904a619b45428337036100de02980d501ba00dc01180bb1b0e05ec76c40bb806e008c05d813187fe135c585881f104a411c84d89528177362c30280ba81bb04c401b8023026e03743f482091af504de01480ef006e051c011861d01ba363c6468c8909ae1a641ff8939103e2094259904721360f1424b8e8f08360a1a098c053005218f41ad403780a600dc06ac48b0051032e26b805b069d00de0b280368153135c5cb8565161500de01b8023015204c4104805b0796222c2cf8d70815308244458deb1bde11142d88d9a806f00a4011815700b600dc40883cb0152167c735861d1cdd02a61e580a90196167c73c860507fe38743f880cd82de1bec5b140cb8796111430e859f1c42026c14340a9815218742cf8d748153167c6bc4037804600a40ab805b006e02ec42380cb015235c2065c605004500de0ab805b0796032c06680d5006e167c73540d58b3e39c201bc14304aa0ccc17f825504a20c9c20082210c0a0f3426b80d50fe221ec3bf817f037a1d2436b8b7116c617ec01b82c705ca04dc14e8c74819b016c1e584450c3a03342cf8e74819b016c110840102860f4c12a881f104a0ccc128877920c2217482a82ff064e00d43fb85fb16e206fc06682c70e96096457382e52225032e065861d045d055e39280bb10b2030c6f5834d1bdd050e35388a70442100404a873480cb135c31640538052008c029814302d601942a081571af501962a0806507fe0582032c5410b42363c2148065088216c46c5416b8a8236340abc157085105461ff816b0789050e1e581430b3e16840a8812787fe19c43a684410856049a0b0c427072e10ac04c41518592284c1cb816102a21db20a1c3cb0b3e050a0abc3310e99050e2d081570b4215040a1817d00b61be40b5c42b0e99050e73d842700b610ac37c40538052008c0a18052813320741e2405389ce02641cb813300a603766c383651db902666c68edb01320ffc04d8ee501ba02ec127852504a62bf412a8005064e195c1e28893096210ac161811d02d6109a0a1c02303020c1c0a1865d072e0194532882900b600ac735414393fe050a0c0c02302ca0c1c0ab81691cf605f61b28e7702f7211c05d416980b6030a0abcd7700b61c940ab815113d1059627380288287050c6b8416180b635d40328d7682af02ec6fa41518c3a35e46fc814380b62992096c6991fed00b638c878f114d00a6014802d00463a541e5812d00b6167c713412d805200b401180c31b51033e02d8e26805b00b40118029019d03b61b28eca819f360c1e580c300ba167c70040a7884e110428c885e81230ffc414881d11c500b60118029079600b40488689032a029c22380cf01d90426157900081db1eac15980ec819f179c026812c814f00a405380228123008c01480910f5620a41e580cf0056) (ReplayFast.packedGroup 6 0x1740c981271fb218747ee411181f218747ec85811b9903e67ee85811ba10386070819315f203e430e8ebb1fb2016c0218a651fc903e67ee8ebf0086016c12b40e181c23aec7f3810302f214b2070c61d1d7e11141888f18817f073c02280bf0113004c43f826d137210ec5e481db0112020205fc02d039e011405f84e701c206944ff809b1c9e3d7c7e987bb00ba030c6e740e193fe038475e81111ebd03863a380e10bb221dc2f584b109ea0a4c0e1830501f214e40ad4111844a3f4a05fc18d013602fc3dd80d70c3a3f440988dcc81af3f54065c1311ba102fe05f8ebb0b5a3f4205fc61d1faa032c75f402d839e0114016813509ce3d5443f8e45059601047e188770e123f22016c041039e01140168fd90c3a3f74020887f1c92139c7ac805d059621dc83f402d839e0114016807787c60a7a016c9ff039e0114016886100ee02fc7274077833a29640bf802d024a218403b802108b621b4498407782fe00b443081110bc201dc05fc0e1062a12c4264886b052500b60e78045031a05fc22c819d13fe296401684fb0302008422d8931020e0a4c06b8465086612c412d8c3b017e2fcc0b3829904a2050412a811905860b5c44a82eb1e2d06060cc861d1d7637340258fde82231164185811100ed00b603d808104aa00b20bfc1cf008a173c185817f033a06340c081930332187475d805b1e2a1e9c0ca4199833a3afc02d8f1905d60656141807c83273d8430e8f5c8303073c022817f03020636728861d1c99060608287e70a5a3c62016c1810c3a3aec6e6802d1fbd060675f8dd1005a3f8a0bfc1cf008a17342e790f709ce05fc4ff8f5e82ff073c02285cf0b9a43dc4ff81051e2d01de0e78045033a27fc52c8dcf1fc23af4410840700ed05f60be8e9300b638920bec05d053505ee71480e51d2d05de4da8e8482df2114767406783121504033416b9ae62cd46ba40fd89be2e0407e81930faa0fdc220866e82cb093429488c682c309fc3e141179fee045c763415f890e38b20aec5dd05aa08e40f041578156176c133824f04a2055c13e830b020e203c2b08c1a82af093c128837d051e0a9c5d241518a6614720a1c4d706a104de7988b351e6504be32d8b56825b137c745411781364102087c10f0851044e2308120821f14ec090404d827e03c42d9804c82030b9c30d40ed985e1a1460785b506be2132071c2ef1d1d037e02d865081bb026c53a40cf8e622c5205dc05d0a4102a607289a2814b185c2958056810b0304469904080f7010419f401d8bc20072038c041052d014e00f8f90808b011400d401f803e006a015c02b00f6006c01580711d520104753803b1d4602143448ca9166a014c15040858056006c0388ea900823a9c7578ea3010a3aac0438e7e810b00ac00d80711d520104753803b1d4a3a8c054844106a639fa03dc01b008e3a8a038c01b00563a8c752803f1cfd00ae015807100363e44023802b00e2029400d8f911f6e3e9c0558fb308f200a2038c0a50036033c7c7807100f612ec7c980ab06b63d1402f809b14b236dc34f87a880f701c400d80cf1f2e139c7a28f8d096e2fba038c0a50036033c7c78f99017602ac7c68071070220047ca407181362964055801b073e004c2688efd020a3d141b7807103121e6c2648337022e01ec0a0812f010902ee067801b1f3202947c78f97013612dc52c829308ae02ec07184d11e8a1bac210879a819f033c0528f9b01ab00fc78040cf808e02ac06a8275019e18740e38eff09b6149a067c0cf1f4903561718fa0819f00fc78540a58056006c0528f911f3a0ba440d830f04da039471d40a581aa0294347801b00760f3406e81af019e032206ec01b0702000a06ac0a500360f2c0cd82a1007617542d680cf1c6d034e05780a8819f19fc56240a58056006c05283b3014a006c06784e71e8a3e340828efc819f011c05240bb8036033a052c02b014a006c05d83071f220aec71d40bb860e006c05d8f97019f0e0443e40bb814a151478480a50a8a1bf443e40a580360f2c150803b060e028413880a9088202bc10683cb0056006c05284d7172e209484d8881078102be22e867f0ba6037c11585110932119448488c6814b3e4471d805b014902a62148121014f162428940a5807619fc2e985df00db068c3ac4065880206ca015c01b005601047c780471f5e0194174806d07b63eaa036c04100da153c7a4406d8c7a150454682bb114501960208f9a80570e9c015404d898217d2015c02b007601942e6806d05d2013433f80a104e20a2481b87d70d7a0fdc0fc822b06460004135821704a10136015806d01920134338874d088210ac5e182bb1c7901b6015801b00820a840368efe81432ebc6ae845d0999024625484130a1901b601d84df05de0fbc7a386710882064c0ee820d03810196015801b0076010459a82a1019201942e882bb0091019601d8b3500a70324080804d871613b2019c2e909be0282015c01b007601047cc8f8d00561a240888b350202208c7a28efd065e014a015c01b060e0e0477e87590f3240fc1de82bd05e63d12014cf0300823c02011c829115a02a200dc023005200ac7528033009a00ec292809100363d1c77f8db90f560ffc41480d2806700a40158f9d004600ec019801b1dfe36e43f18fa300ca258c4088f9e80cb01b401d402b804600ac01480330036)))) (q (q (ReplayFast.packedGroup 6 0x3fea04cc045011205bc30e80f902f205fc020845b12621ee4215855101620fdc04c417f9cce11347bb41798c3a03e40bc8581033613b402e8e6e82f303e40cd85811efd05ce01d8fae82df011407c80c102de18746ee8dd1011235e40b9844d20bd05ce07c81791bce05cc6f7867106d2368a0b9c0f902e505e607c80411bde05ce01f8da282df03040228dd91b9a05bc6f180411bd600fc6cf416f8182011407c8dcd1bb205bc82f819b1bd619c41b48d9e82df030402280891aea37342268dd8821b043426f81e281f303e40b3c65f0089056e121816e81f303e409ec65f008d03e632f8173074e21fc273890702f200ac0be802d02ce01943a3815b013605f4007813d0ae20b0c0018a1301f105e6043802d1106014a0b9c87f0cbe139c6db8d6b1b4e01746e2802d0156371c0f58a651b962f9c6e7416f84ba0cd42a54167920e1b8a0add07f1f8505560e9801a812303cc2a0832d0b7202420a9c20d015d044e6ad8533022503f608780af041a03f207bc7950ad603da092c05b1c2501962ef806502a617948048125010e3b5c7fa80331e61054e2ef85e5024a01940a981550446268c04380e51d99055611180c91cbd0196032812502aa021c32f802b013617942ef815b1fda059c1778f1a82cf102440e85df0b9e172c40686ff05860954128824f0cce1094214842b079212c433c86bb064a169c0dd811882b70ba401f81731e510556092806509ae05541fe8555130e207c258906110ba056c3658215058617f4367867882b705542aa8829024a197c2f285df0bce02c415041558bbe0494043819b1d8a03242d68e5682a7197c09bc087005504962f285e7024a04dc0438eb4826f04dc092815300c9050e0a18fc082a7179c2f28fc10bca179c2ef8143811e026c7e780c92116391c05f8f8f0096371c00781871e1d049609b80650286179c2ef85cf010e054c7498eb9024a3acc75f82110962135c2e785cb0c0a05543b787f111561bd437d86c7117a0afa0a9c5df0bce054c28c80c902aa392c26b834882ab135c41641538136177c2f3863d084e10a4215844108ba199c12781531786392c26b880a82a710a422084270856020c5e186f31069050e09b85df0bce021c1128eb912c63a0209bc5e70bca3f342ef8fd707fa021c75b803d00b60324724408785163404060801988c2356c00c88ce80cb179c03280871fb6179c2f28fcd0bbe3f5c1fe8f1103b23f0a043c065010e050c2f385df1fc20ff42aa881f208e0f1421581550849021e2f380650bca3f4c25b85e50bce177c7e78fc110ea3c3a032c5df0cbe17940328087201a407c1118fb4818b136c3d186c30816212c37a8496810f01942f285df0cbe021c8098fad0136032473280c5001e41040548ed2818b17942ef90130cbe3eb46f280c111ca3b4c3be8718810f17942ef85e7010e066c7ff40878cbe172c043821503360a82043c555103e2174823906107fa197c2b782a103aa0f142fd82550b6d01960628065096e021c10a813707fa209c17e881504aa22c209bc21513fe0dd42f28f1a810f12dc04d865f0bca00ac17a821b088501962ef865f018a17942f38137010e054c1118dbd00ca0a82043c2230cbe021a0a9c00f0cbe41040a0c223005504de2f2865f1f4e3c9c5058fea810f021c54540c58cbe17942ef80c51f62402409b8de904260b647984137801e177c2f290090b9e18f47fa8137010a00cc76b40c58cbe17942ef80c902863ea473080c51bc2084c44f8fec818b009c04d816f00b6031479441398cbe3c3c77e813901563c5209cc63d005904c63ba842681f304cc7e4407f9b963ae44418fd6805b073c022807f1f8e00b407c8fc100823f0c04d85c914b22bf46e281311d6609e402d80771c8904c6407893102a63f1207cc0f91f8603c410485c91b8a430400790411e1a232c75940f98fd23c3206bc3e90aa101fe01681cf008a022403f80d700823924020819d0b9205141648fdb0e1a29646e480f91d6e048e02d827881f30104185880f0b9e158c7eb40e19c92039475b40d7839e0114044807f005a035c7e88fd904121db46e687cd011604447f240d780fe073c0228089005a073c022876d0b921f3404580d701f2038427383a71eb2040c75b40f9817e27a2070c76b030a082407080f902223fa41bb8f16822303c400785430216010c026859c81f33f7475b842f10c503864f48d8100b635aa06bc0e101ae06941d38fda81c33f347e985d90a86131c34484cf02723c3a06bc76b030a082407c8377167a1eec6ca407f839e0114044802d00fe139c06b82cb10ee27fc7af818b1c9d035e04480e1034a27fc04d85c91fa61eec4238dce80ff073c0228089005a01fc07080d71fa2135c319809b0f76373206bc08901c2026c3dd80d7111601bc78740e1891a10bc4f480bf0c0e172205fce4700b63ad203fc02d00fe116c4988107085614642e490a1092e133c2a883f707bd01fe0e78045011201fc7268e5100de384a03fc1cf008a00b405f807f1d7502fe0e78045017e016c75f806f1d0102fe4f4802d839e011401680bf1f8204d443f8e4509ce3d5402e80e11f8614fc78681230851038643f8e4509ce3d5402e81091e1902fe0e780450112073c022802d017e03841d384e71f9a3f647248f5900ba10bc1a78eb714ca06947ed40e1831a0d2c07081110186) (q (ReplayFast.packedGroup 6 0x8c00e80ab01f2016401b8e031ca6398431180251c5100de32f8019001602ac011800d0072054402c804901f2018c7008e570bbe19fc0508025024209c401b844100d9018e32f8019001602ac006803902a2016407c806300660d4c70384410241018e32f8019001602ac011800d003a016407c8dfb1c36188c0128e0e80b3197c01582230cbe00ac1188e528073197c00c800b003a02ac006802b0072397c70180591cc208540628e1680b3197c00c800b001a02ac01180391c0603e4050802504e20bdc2748e168073007432f801900160034011802b01f2088c01c8e051cd2009471586231ca9009601280a08073197c00c802b00160034111802301f2066c7008e57044a02847138025851213ec0878001047a02ba011c65f003200ac01182230cbe002c01185ed0192006401580ab00b2268a011c0230cbe006400580ab005603e40128ddf1bc2054459a81210d1202bc6e984731bc9009632f800b00320094305836b0071009601280230cbe006400580f91baa360c6eb8d6d02a2174c2ef867f00b6048405085350eb10096011865f0032002c01580f9004a361c6c481510bbe048431780af08e63632012c4ed0046197c005863d003200ac07c805f00b635c46b98d67009205ac27d868901ee35dc17483288047197c00580ab004600946f0819b1bad009632f80190046032400580ab0056268c01280599ade03946c240258cbe00640a040238cbe002c33f85d3158a016405580231ade0aec6e940238cbe002c33f85d3158a007407c80a104e2066c6b6819f004636a4852802480b3197c00c800b015636140cd8d82807310ec0758a4a804b07bc0a9810e803b197c00c800b015603e40f4801d1b1e368c01280391af2016c3288ddc80731564268809b1bdd007601c865f003203e402c801d1d963c943d1886880b3197c00c802b0072002c07c822300b2018c03390211dba0fbc07e8f7e80cf197c0058151003200ac07c822300ce024480040678cbe006407c8ecb07de3db2031c0f91e49016632f8019005600e400580f90446016479e8f370bbe18bc7a18a6501e23a3c02d805f1c42019c77d40598cbe0064015803901f2088c173830f04aa226c44a82c300663b747718ee9001e01c201cc65f001602ac00c80f91daa3cbc01c900f01e23fcc328805b00be399c0338f768073197c07c800b01563fcc00ec65f001602ac07c819b007e3cba005c01901b6016403480990016362c6f580411bc60fbc6cf400b8132006402c80450112036c03480630056037c005801d00823fbc0ac8f2a803b349c805801d02924072005c019008a026406d805900d2022406f800b07de3cca005c3cb0016011404481108017036c00c802b00b2088c078800f001602640a380450112013407c839f01be349c031808104aa1c9401e87b70f960fdc16181d50ae2083401c80a51e7205647fe40a58ba614ac052861907221a0424a40df9c121134763406980c6016406d8099003200ac022852300d2362c0448d270292213c76f84cf03da04b476840698132036c02c80690a9e3762034c2250cd2017c3cb909b0eb21e6439288ab0fae09dc795406380b203e46fb806320320104334902480c7026407c805900323b9c06d83ef01bd016607c861d021a016479b861d0132018c02c806900be03e408b406981f2187402c810d1e6e03e406d861d0132018c334854f1bb9018e02c861d003203e47474059821a036c30e8099003203e403180591b1e19a476e4059828e03e413a819700b211043258641084a10a428c86d507f61c2c2c48327151e18a412840638132036c031810d0c3a026400c804501f23b7476a808900d20422086c0db0c3a026400c804501f2010409a8ed50112383402e810d1d1d04d602080db0c3a026407c805f026a15f43288ff2826b036c04c861d01bf03e42a78f2481330064015802d026a026430e801901f205bc09d8b1720c6037c77b413b82763a2c15d8e1c82770b9c328881b218200fc0bc80410ce204ec22082bc82f339ac02d8ed8826b026430e8dd9026a026430e8019008a3b1c7b480891cb2016c0d38f211fde04247fb867119e20be4220802f08c60bbc26f8b1d0eae16345bf4135808a03e409a40998132036e00c802d0055026600c802b008a03e404c80db008205e48318ed50ce23b2c22083531d1d05e6044805b1cba01040448e791c66399c13a80f3088a0d4c0bc40db8132036c07c816f02fe060402d81a71c6506060bf80f90032026406d81a720c505fe07c8019013205fc02d8edd1daa3b2c00c80f914823a3a0bfc0f902de39bc733819b1cb905be022808881b7006402280f91b1e016c0448d78813303e404c8f410ca2401204cc01901f2026476586511d1d026600c809902de03e450a802b04ea036c0bcc0411df619c4021854119e23c947a1846305921d5c20b823281b703e4328804101b63fca0b7c0f91dba3dfc6f781a7201e036c79b40998032026407c90631b1e069c76a81091d1d026607c8275013213a46d14099813603e452c8099022f2164797409981f2194400188691fe500660b780991a020a2c00c4099822e02640b780450f7616040bc802d1f2905e60228089013639ac68587031a59045e04c816f011e003c2c08116813305bc515861d008a03e404c802d1f31026630e816f01f202643dd85810136) (ReplayFast.packedGroup 6 0x38d47cc805d09ce3d12008c0110002030c32f800500563e3c08380410a3203fc0294011800a000406181388017001400081cf008a002c09c80c3039e01140028001004e00b40608e81001a0492005c011000a00b40e780450002009c060800d0016391402d8eb2801700040558027018200140e78045001a02fc42387f102fa049c1ff84e70016006402d80cd1d6d006600083ff000a03347244011802200140168001004e030400687250f9602ac0e780450186391c00c807d1f9e0c9c017879304a100460e780450002001401680c3002100660e7804500020014013802d0096030c05580c11d690016000801911ca211c02483270032000447280050426009c00e80c1001a00cc01e810100433b040728e52803b007430e8049064e0064000800504263cac0808fee803b012419380190002001410985951e5e04047f94005809207a405580770002009c010812901ce00644728afd0b2a0014018861d003a038c13a803904aa093c03483710372000400c82130b2a07a4138837d044e00e439d828f068e0c0414882ab006a25d456b874b01f61da43f0811f11d900d61b8861d0372000400c82130b2a1d1431f876912e61f8412c82ef018e3a3a00ec0310092008405580010032084c2ca81e9003a0954127837d00d21cec14783b105560bec555863f155d00c6002804903d202ac03b8001004e008409480e70032239402083cb042616540188255049e09c41be8069044e1cec147834707620aac17d803515562abc4b781ff06f2160c446889908de432c3f286f500c6047c5548aa508422a8a01ac03505de3a2a01ac01905de048c70e40318002006452787c72076007410982e907c90016024802100ae07a405580770002009c09480e7003223943be80410426165432f80590bda174c2f0800503fa019c0348b4d049e08fc12a8805064600e400e806d00ca00d4018895712ce0fdc27f82e9059e1844313896880db000400c82130b2a187413a8e8f091e3b72033c0010032084c0f48955147e019431f864d147628b4341837d051d001602c85e10092008402b8019000207a405580770082084c2128429048a0014004806700ca01e40368a3f0c9628da024c049003101b601080ab0cbe07a4000802700d22d34127859b04c2201408a406986fa0a9c1474067884a10dc21485e10ba6008402b81e9015601dc00080270252039c00c88e50efa01041098595006a25541fb83ed0f720aa43088629056a09441278337051d019600c8001004e142c0328e1d018e3a2a032c213091d018e000846b00c50166010805703d202ac03b8001004e04a4073804107960064109865f03ea2d5c51d895508ee01642148a370a3219040ff888d2196018e22580c7012a39ac07f8e1c80b3000400c8213004e197c0f481f5015601dc010812901ce015c4aa8b5714760e7c020859503fa28fc31f81ff111a225c30f83e10dea1bdc3748a39146228f421081bb01a21ca451a89c90262051c0c1405780ae10a422b80b90639015e5f9858b00ab1b04129402180320004013802107c6116c083812917422fcc024c25304a209c412a80388033197c0238019008202ac0b180490c3a3c2c01f8fb68093197c783803f1f65006632f80470056000401380c1003100f6742805b1c2d00e661f8000805f02bc01780a7085100ce4738000805f174c33f822b079e02bc288820e803b0154000401982e61874039401181563f02005c0011d7e39440b48fd480070b4c0ad400181f2000401180448003000441b808900320032000c02f0002007407c80031fba39246e4861d00223f6400c80ab004a3adc7e68fd700b6087a001c02f003a03e40018d6b1ba218746e680ab010e371c2d68d80800700bc00e80f9002200640058025000603e4008800b004a02ac017801d0032000405f803300b601fc4b1883c806703e4008800b004a00bc00e8e4b12c6384a001c003026621640558eb502863f4a017c00101f2007c011c243210a099c2ed824f04a20a5401185750452078416a80ec8047176c1338c17109900060118001210a0552000c01d004600bc6b580c11b02016c0208dc701f200f41fb83fd1b9608ac05081f906460002017c011003200440118151065a16ec2d98041005e003c078813f09820134088811b0ce215041ae831b0952071402b4023803a197c06d401d803a197c00c802b0072088c01980f90016008c0128ec500b600340078f1f02123fd45308151065a01342dd813f09821504021802f023612a41ae831b00b100e601980f90cbe002c011801d00320094055865f00563fb40548ec08067197c00c802b0066268c10a801d001602ac39180e504463a12019c0f90cbe002c0118025003a02ac00c803900920c242a080f3012600ca01cc43d01ca3b3c3028ed68067197c00580f90066019430740338cbe0064005800d02a20cb42dd802f007203e40118025003a02ac226803309f615043a680f30ad618d4007813f0982046c25487ef00b3141402b403981f2197c0058023004a00740558019007218a4313842507861a343a68049889a00ce74d8f7100663bd201cc0f90cbe002c0118025003a0064015824f04a209c432d8c2b064e1744214868d0a82113411982c91f0500de1788250804b0284000823d01a5000614485d3000209ac0b08250803b197c00c800b001a))) (q (q (ReplayFast.packedGroup 6 0x5441968087001a011a024c0411d81011601a8002808702cc2974007800e05da01bc00703e100ce003853c805f001c3dd402d800e1b6200fc0070b85006600390408023001c4da4009800e0472001c00302ce002401c8011010e003407040118006197c004802d00a500260038167001200440218f5502ce002400885d9008a019c7224009800e0b7401c8afd0032095400482510d12010c26a83590ee610fa00cc0070082007c0b3801900da0b0c03880930bb214cc017832d005900be0038689097e1ae428384aa803f197c0b3802b010e018a008c167003e01040088fc0803f001c004816705ba01a43e6865f003e0754106802d0047001c16e8151015e048200fc0410056018c08982a08013001c004816700e20b74017804b0ff201fc07a80690fe60954127825104e20c9c019842b011a12c400f8037166a12b428c856100ee18d434b8675057e008a01bc2550066059c32f801f086e09440208097009a0192011c04f1f8d007e00381670cbe0b74017807104aa00cc215808d00ae10dc1288009007a2174020801f0ba200dc04b88230c6a008c33a82c903a21a542fc8fc4806700cc213403784a210dc04581e48047001c12a801f0ba201fc07a8251064e0264127803915fa0c1c16e883302a20cb413f85b30b7613c4074809711f218ec21486710856146424e84a109aa0f14048807707521dcc1ab86910dbe0d144bd89f7166615ec233806a803f001c128824f072200cc2b08433025e18d2004c00702ce01c416e802f00fe03d403487cd0cbe0c1c02085cb0b9a174c184801f001216cc2d280230a32011c26084ab0dba00dc0248255049e09440198577064e10ac310842100ee024433586970ebe01ca024c00700320b0c08c85bf077609ac2c8403782ce00ac0a680628067109401b824e8047001c257401f8a660b0421440098612059c18381650091000e2468009003e176c246801f00461234001801e802300cc7e2400980220024215842500b62444486405b8856109c00485d704ce18ec486824f04a21a0c2ba815d0ac1004600480ad211601c2004c009002200b404380ab000a015403e80be801300ac043800900c500460168087002202ac03e8f5700be002a017c09b1fba02240178e5100b60214215805d084e15047b0409b8136004401780a31ca1026e00380890f76032a044cfd5015600b4004402f811200bc7ea4089811202946e84089800e03647ea89b500223c6405382bd088201f47ee80850ce2017c7b040858016197c7cc405b810a0f141ff8dd1000a017402d8f6114560042042cafd007101ee0038a58809b174c3ca4047801e0132017cfcb00823f741e580551ec2041409c401788b6041c49885190856015c03f83f72136035a004c007005e412c00b8007005e412c0078db71262203c21580511f25001e04d80f100f6001c0138008800f001c02381df00a5011e0238af9005a002c02f88d3002101ee00280471f86197c7ce85951ff6002450380ef00ba017c72a8ec311a601ec7fb80bd1fd5011e1d2801e808b26e45628bc90cc2022200ac28d00d1002606e8009013600540ce89a6802b3c740208f1a8013011c1e5812b000e00e43f380091c26040c0088085002900260048007008a099401c87e7025600cc0f34015805a0054031404781362d9404d865f008e01a43f980b501e23cda05ac32f16a501ee03d845b02950166138805881670d8c40481f904560c8c32240ad896e0232054c72b102d029e81f804a8147016c002407380e612040eb408b89062d5a02ac18901de022c02a86b102ea10a41bf8c6880ab022c29d80a302e20152051c9b90ce6092c46c408b81de13440c4801320821e6c0458421014e19cc05180ad222d029e0598bf304a5022e0ba80b508510006000808a80a3000402840a58002082204fc001038d0276000860c811b00040464099800213e204ac00113a1024600089d880ff00043b5407780021c02038c0710cbe3e5a038c30700ee3f6c727802d00823f4c0198fe100fe3d7c03880af0ce101fe000809d1c9d01de03b8fd300fb000444540798002027a03bc0ab02ae00b47cb4071800201047e980f100663f84338844100e2373c3dd823b0022027c7cb40718002204a037c2c900020512036c2c9003101a6000876c80cf01740024065805a018e01d8f8e80b300043a1405780020f7a025c0010e7101260be8004807b00043a9403980021722008ceb3007200040088eb71d66360402483cb015604e475d887109b61ffc00d803d1d720144037842b089e3afa024c00100223adc34d8eb4807b36040088eb709b600f475a80ab09763aec0378ebe807b0004319403980223adc04d8a59001e3ad42178e8100020bac2f782b10ed500d600086088067000405b4031800202ea017c65f0055006e000801b1d7a197c015802f1da6010476d809b0eda1f348528a590b46363200dc02f1da6010476d8303003500be0178edb003a3a32017c001074e3ba4746865f003600ac75e82ef0b92137c3b686b721820f5c3fa81c9214a3b842208ee50e5e40dc2ef8448804f000428d401d80021fa200cc0010ec1004675980110002010475a85c9218219c422082bd1d01004600083a71d7e1db43f98e93065e2d8c740400b800227a2002c14f0003002c0b380110cbe00140008027005603047ca80890c3a) (ReplayFast.packedGroup 5 0x3c841528e828023000476180e51ca9002632f803b002236e2001c001007a4184001859500aa004c00a801b001212c427a8091085604c200dc0030b2a0b0c3b9816d04aa135200ac00100aa063c0c884d5010604c2008c07b000d0016002800d80d202c400140058cbe04dc0438005015601f4003400580023b0c00280791ca90016000800500be01547b2400b8016029400380030cbe01140158931101e10ac0288f9f007e3c12005c0450002000c32f809f1f39001e0008007001a3faa003c00b000e023c02a801500220184001865f003600d44628f9a8037010c019401580c2197c7a480450059001e001865f005601a40058045000e00e40818014800f001c01f8ec0802b000c02a80b11ec5002e0058e530016005400d80450072374c51580208037197c7cd40158cbe00540338f48802b011400a803900ce05ea00ac02f00ce36aa005c00b001b000400180271e4d002e0018039001600fc74280e51c2d002e017800b008a010a005c0030cbe0352003c0071b09000632f8015000200ac043803a80030004001813d0016008c050820d00b1002e0008087001a000c00a8069081200dc01240018006000409e80150016000c0228dd91b2e02f46ee400b8002000c09e8015005e012c00588a51d963b1c0678e828017000c000801500163c8401b83ef1ed1002e02587f9207640fc001801509ca41ec13a86c50139000600180150922007c014800b005e00dc000806f1b650006001849100d21f3401880011aed002e014801f002a00dc03487cd0072002c000801b00be03947184037809640fc338874d0a82110421583d7011a133c258852e8053042c2a085330a521a2400f80150006088c025903f0a86131c26783d7088210940148037000604f412685d901521e3201bc003027a07a4040863108ca17643c64029810e159c012c0390016057c24380e51d35007e183810b0a8214cc001813d002a150c00984cf009640fc1eb8441084a10d415c85ff003e00dc27740158082009401480151fde011c0228dd2808f000c020813d1fe600bc02484791e3500560208029008a0054338874d0a8233c4215803915fa0f24258852f0b1a118c0178042802b00a402280030082009c6cc8041005e0052014c65f00823e6c001865f091a009c01440159d0a005477840438006009c6cc4025808e1504001865f010e00ac020810b009640ec03487cd0b46054409e832d009a009c3d8804f004a16e4021404f80823ca2026c0030cbe021c015813d0082374c01287b11fd9011e00180870c7a011c024809500e9011e04380030cbe00ac0208047009601a481d87cd0b4636141468daa808f)) (q (ReplayFast.packedGroup 1 0x2401c80031ada00040728d82800300040088007001e005c6ea40118002003c6ea801d1b2d003e002800900f6001c0078019000600e48608011003a) (ReplayFast.packedGroup 0 0x2c0068005001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44463 : (runProg 6 (evenMask 217) (s44463,get4 s44463 0) p44463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 24] [15] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 60] [63] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6339 := (m.poolC false [12, 57] [63] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h37 h50 h51 h57 h59 h69 h74 h75 h85 h89 h101 h117 h118 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s44463 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3596,(R Z7722 u89 89),(R u1 Z13 1)⟩,⟨Z980,Z5137,Z980,Z980⟩,⟨Z1828,Z5958,Z1828,Z1828⟩,⟨Z2662,(R Z6890 u89 89),Z2662,Z2662⟩⟩,⟨⟨Z292,Z3820,Z292,Z292⟩,⟨(R u85 Z1185 85),Z5293,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2067 112),Z6157,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u118 Z2878 118),(R Z7055 u75 75),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u74 Z496 74),Z4221,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u32 Z1414 32),Z5543,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2261 48),Z6398,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3130 u57 57),(R Z7311 u75 75),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z680,Z4843,Z680,Z680⟩,⟨(R u96 Z1602 96),Z5741,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2410 48),Z6735,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3372,Z7475,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3644,Z7822,(R u65 Z127 65)⟩,⟨Z1005,Z5184,Z1005,Z1005⟩,⟨(R u101 Z1899 101),Z6014,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u118 Z2772 118),(R Z6931 u75 75),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z316,Z3849,Z316,Z316⟩,⟨(R u32 Z1219 32),Z5353,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2121,(R Z6260 u75 75),Z2121,Z2121⟩,⟨Z2973,Z7081,Z2973,Z2973⟩⟩,⟨⟨Z518,Z4529,Z518,Z518⟩,⟨(R u96 Z1456 96),Z5586,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2311,(R Z6498 u89 89),Z2311,Z2311⟩,⟨Z3181,(R (R Z7349 u75 75) u89 89),Z3181,Z3181⟩⟩,⟨⟨Z740,Z4916,Z740,Z740⟩,⟨(R u96 Z1644 96),Z5776,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2465 48),(R Z6776 u75 75),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3430,(R Z7518 u89 89),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z176,Z3697,Z176,Z176⟩,⟨Z1037,Z5211,Z1037,Z1037⟩,⟨Z1977,(R Z6057 u89 89),Z1977,Z1977⟩,⟨Z2790,Z6956,Z2790,Z2790⟩⟩,⟨⟨(R Z350 u69 69),Z3868,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R (R Z1280 u9 9) u57 57),Z5391,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u74 Z2166 74),Z6300,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u59 Z3006 59),(R Z7119 u89 89),(R u59 Z3006 59),(R u59 Z3006 59)⟩⟩,⟨⟨(R u74 Z607 74),Z4729,(R u74 Z607 74),(R u74 Z607 74)⟩,⟨(R u32 Z1521 32),Z5661,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u101 Z2339 101),Z6590,(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨(R Z3262 u123 123),(R Z7394 u75 75),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5046,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5832,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u112 Z2484 112),Z6802,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3462,(R Z7579 u89 89),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z247,Z3761,Z247,Z247⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5260,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u101 Z2019 101),(R Z6108 u75 75),(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨Z2823,Z7003,Z2823,Z2823⟩⟩,⟨⟨Z380,Z3981,Z380,Z380⟩,⟨Z1360,Z5440,Z1360,Z1360⟩,⟨Z2217,Z6348,Z2217,Z2217⟩,⟨(R Z3101 u123 123),Z7160,(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨(R Z643 u9 9),Z4778,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1559 96),Z5701,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2377 112),Z6708,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3323,Z7422,Z3323,Z3323⟩⟩,⟨⟨(R Z931 u81 81),Z5071,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1800,Z5865,Z1800,Z1800⟩,⟨(R u113 Z2604 113),Z6850,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3531,Z7620,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,Z7776,(R u65 Z25 65)⟩,⟨(R Z986 u81 81),Z5143,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1843,Z5970,Z1843,Z1843⟩,⟨Z2671,Z6897,Z2671,Z2671⟩⟩,⟨⟨(R Z296 u69 69),Z3824,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 Z1189 85),Z5304,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u112 Z2074 112),Z6165,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2927 113),(R Z7062 u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u74 Z500 74),Z4249,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1425 32),Z5550,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2275 112),Z6414,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3141,(R Z7317 u75 75),Z3141,Z3141⟩⟩,⟨⟨(R u74 Z702 74),Z4854,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1606 96),Z5745,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2430 112),Z6742,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3384,Z7485,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z158,Z3651,Z7837,Z158⟩,⟨Z1017,Z5191,Z1017,Z1017⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z6026,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨(R u118 Z2776 118),Z6937,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z326 u3 3),Z3855,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u96 Z1235 96),Z5358,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2131 u97 97),(R Z6272 u75 75),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2982,Z7088,Z2982,Z2982⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4617,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1478,Z5624,Z1478,Z1478⟩,⟨(R u101 Z2326 101),(R Z6510 u89 89),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨(R u118 Z3201 118),(R Z7364 u75 75),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z749,Z4931,Z749,Z749⟩,⟨(R u96 Z1648 96),Z5785,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2471 48),(R Z6782 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3436,Z7533,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z184,Z3704,Z184,Z184⟩,⟨Z1041,Z5227,Z1041,Z1041⟩,⟨(R Z1999 u37 37),Z6066,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2797,Z6964,Z2797,Z2797⟩⟩,⟨⟨Z356,Z3873,Z356,Z356⟩,⟨Z1316,Z5399,Z1316,Z1316⟩,⟨(R u74 Z2178 74),Z6316,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u59 (R (R Z3021 u51 51) u57 57) 59),(R Z7125 u89 89),(R u59 (R (R Z3021 u51 51) u57 57) 59),(R u59 (R (R Z3021 u51 51) u57 57) 59)⟩⟩,⟨⟨Z620,Z4751,Z620,Z620⟩,⟨(R u32 Z1531 32),Z5671,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2349 48),Z6638,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7402,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5057,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5837,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6811,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3493,(R Z7585 u89 89),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z257,Z3765,Z257,Z257⟩,⟨(R u85 Z1129 85),Z5265,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u48 Z2038 48),Z6116,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2833,Z7016,Z2833,Z2833⟩⟩,⟨⟨Z403,Z4017,Z403,Z403⟩,⟨(R u59 Z1375 59),Z5470,(R u59 Z1375 59),(R u59 Z1375 59)⟩,⟨(R (R Z2238 u75 75) u123 123),(R Z6358 u89 89),(R (R Z2238 u75 75) u123 123),(R (R Z2238 u75 75) u123 123)⟩,⟨Z3107,Z7171,Z3107,Z3107⟩⟩,⟨⟨Z650,Z4782,Z650,Z650⟩,⟨(R u32 Z1573 32),Z5706,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2387 112),Z6717,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3327,(R Z7440 u89 89),Z3327,Z3327⟩⟩,⟨⟨Z936,Z5091,Z936,Z936⟩,⟨Z1810,Z5870,Z1810,Z1810⟩,⟨(R u113 Z2617 113),Z6863,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3540,Z7631,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3620,Z7783,(R u65 Z64 65)⟩,⟨Z991,Z5147,Z991,Z991⟩,⟨Z1854,(R Z5986 u89 89),Z1854,Z1854⟩,⟨Z2675,(R Z6918 u75 75),Z2675,Z2675⟩⟩,⟨⟨Z302,Z3828,Z302,Z302⟩,⟨Z1201,Z5311,Z1201,Z1201⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6234 u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2958,Z7068,Z2958,Z2958⟩⟩,⟨⟨(R u74 Z504 74),Z4397,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1432 32),Z5569,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2285 112),Z6426,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3152 u117 117),(R Z7325 u75 75),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R u74 Z715 74),Z4877,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1628 32),Z5751,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2434 112),(R Z6764 u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3394,Z7494,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3660,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1022,Z5197,Z1022,Z1022⟩,⟨(R (R Z1948 u37 37) u54 54),(R Z6038 u75 75),(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u118 Z2780 118),Z6943,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z336,Z3859,Z336,Z336⟩,⟨(R u96 Z1242 96),Z5363,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2136,(R Z6282 u75 75),Z2136,Z2136⟩,⟨Z2989,Z7094,Z2989,Z2989⟩⟩,⟨⟨Z565,Z4645,Z565,Z565⟩,⟨(R Z1490 u21 21),Z5635,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u101 Z2330 101),(R Z6524 u89 89),(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨(R u59 Z3222 59),(R Z7377 u75 75),(R u59 Z3222 59),(R u59 Z3222 59)⟩⟩,⟨⟨(R Z773 u75 75),Z4946,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1652 96),Z5815,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2476 112),Z6789,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3445,Z7546,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z188,Z3735,Z188,Z188⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5242,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u101 Z2004 101),Z6086,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨Z2807,Z6970,Z2807,Z2807⟩⟩,⟨⟨Z365,Z3877,Z365,Z365⟩,⟨(R Z1333 u10 10),Z5405,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2193,Z6328,Z2193,Z2193⟩,⟨(R u59 Z3054 59),Z7141,(R u59 Z3054 59),(R u59 Z3054 59)⟩⟩,⟨⟨Z627,Z4762,Z627,Z627⟩,⟨(R u32 Z1535 32),Z5686,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2359 48),Z6650,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7408,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z894,Z5062,Z894,Z894⟩,⟨(R (R Z1787 u3 3) u33 33),Z5852,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6817,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3500,Z7601,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3773,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1148,Z5272,Z1148,Z1148⟩,⟨(R u48 Z2045 48),(R Z6128 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2837 u117 117),Z7023,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4097,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1381,Z5506,Z1381,Z1381⟩,⟨Z2242,Z6368,Z2242,Z2242⟩,⟨Z3114,(R Z7298 u75 75),Z3114,Z3114⟩⟩,⟨⟨Z660,Z4789,Z660,Z660⟩,⟨(R u32 Z1578 32),Z5714,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2401,Z6724,Z2401,Z2401⟩,⟨Z3335,Z7455,Z3335,Z3335⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5110,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1814 u97 97),(R Z5891 u75 75),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2646,Z6870,Z2646,Z2646⟩,⟨Z3560,(R Z7702 u89 89),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3637,Z7793,(R u65 Z115 65)⟩,⟨Z997,Z5167,Z997,Z997⟩,⟨(R Z1867 u98 98),Z6002,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2679,(R Z6925 u75 75),Z2679,Z2679⟩⟩,⟨⟨Z309,Z3832,Z309,Z309⟩,⟨(R u32 Z1212 32),Z5334,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2110,(R Z6244 u75 75),Z2110,Z2110⟩,⟨(R (R Z2967 u50 50) u57 57),Z7075,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z508 74),Z4489,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u96 Z1446 96),Z5576,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2295,Z6438,Z2295,Z2295⟩,⟨(R Z3157 u117 117),(R Z7331 u75 75),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z736,Z4904,Z736,Z736⟩,⟨(R u32 Z1636 32),Z5767,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2456 48),(R Z6770 u75 75),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3424,Z7500,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z172,Z3679,Z172,Z172⟩,⟨Z1030,Z5203,Z1030,Z1030⟩,⟨(R u101 Z1959 101),Z6046,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6950,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z346,Z3863,Z346,Z346⟩,⟨Z1255,Z5372,Z1255,Z1255⟩,⟨(R u34 Z2150 34),(R Z6292 u75 75),(R u34 Z2150 34),(R u34 Z2150 34)⟩,⟨Z2996,Z7101,Z2996,Z2996⟩⟩,⟨⟨Z590,Z4689,Z590,Z590⟩,⟨(R u85 Z1507 85),Z5652,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u101 Z2335 101),Z6576,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3235,(R Z7384 u75 75),Z3235,Z3235⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4998,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1656 96),Z5824,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2480 112),(R Z6795 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3455,Z7553,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z193,Z3756,Z193,Z193⟩,⟨(R (R Z1119 u21 21) u54 54),Z5254,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u101 Z2015 101),Z6092,(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z2819,(R Z6988 u89 89),Z2819,Z2819⟩⟩,⟨⟨Z375,Z3881,Z375,Z375⟩,⟨(R u74 Z1350 74),Z5415,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2204,Z6338,Z2204,Z2204⟩,⟨Z3078,Z7154,Z3078,Z3078⟩⟩,⟨⟨Z634,Z4772,Z634,Z634⟩,⟨(R u96 Z1549 96),Z5695,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2363 48),Z6672,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3319,Z7416,Z3319,Z3319⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5067,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1796,Z5859,Z1796,Z1796⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6835 u89 89),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3506,Z7614,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z288,Z3797,Z288,Z288⟩,⟨Z1173,Z5286,Z1173,Z1173⟩,⟨(R u112 Z2058 112),Z6144,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2864 u54 54),Z7033,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R u74 Z489 74),Z4189,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R (R (R Z1410 u75 75) u89 89) u123 123),Z5526,(R (R (R Z1410 u75 75) u89 89) u123 123),(R (R (R Z1410 u75 75) u89 89) u123 123)⟩,⟨(R u48 Z2254 48),Z6380,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3121,(R Z7304 u75 75),Z3121,Z3121⟩⟩,⟨⟨(R Z669 u69 69),Z4822,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1582 32),Z5733,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2405 48),Z6730,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3351,Z7468,Z3351,Z3351⟩⟩,⟨⟨Z969,Z5127,Z969,Z969⟩,⟨(R u34 Z1819 34),Z5943,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6882,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3572,(R Z7715 u89 89),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3613,(R Z7727 u89 89),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R Z983 u81 81),Z5138,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u34 Z1830 34),Z5960,(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨Z2663,Z6892,Z2663,Z2663⟩⟩,⟨⟨Z293,Z3821,Z293,Z293⟩,⟨(R u85 Z1186 85),Z5298,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2070 112),Z6158,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u118 Z2879 118),(R (R Z7057 u75 75) u89 89),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R u74 Z497 74),Z4229,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1419 32),Z5545,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2269 112),Z6400,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3131 u57 57),(R Z7313 u75 75),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z693 u10 10),Z4847,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1603 96),Z5742,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2411 48),(R Z6737 u89 89),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3375,Z7476,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,Z7827,(R u65 Z130 65)⟩,⟨Z1010,Z5185,Z1010,Z1010⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z6016,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨(R u118 Z2773 118),Z6932,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z320,Z3850,Z320,Z320⟩,⟨(R u32 Z1221 32),Z5354,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2122,(R Z6266 u75 75),Z2122,Z2122⟩,⟨Z2976,Z7082,Z2976,Z2976⟩⟩,⟨⟨Z519,Z4557,Z519,Z519⟩,⟨(R u96 Z1457 96),Z5597,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2314,(R Z6500 u89 89),Z2314,Z2314⟩,⟨(R Z3182 u54 54),(R (R Z7350 u75 75) u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z741,Z4921,Z741,Z741⟩,⟨(R u96 Z1645 96),Z5777,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2466 48),(R Z6778 u75 75),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3432,(R Z7519 u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z177,Z3699,Z177,Z177⟩,⟨Z1038,Z5217,Z1038,Z1038⟩,⟨Z1994,(R Z6058 u89 89),Z1994,Z1994⟩,⟨Z2791,Z6958,Z2791,Z2791⟩⟩,⟨⟨(R Z352 u69 69),Z3869,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1307,Z5393,Z1307,Z1307⟩,⟨Z2168,(R Z6306 u89 89),Z2168,Z2168⟩,⟨(R u59 Z3009 59),(R Z7121 u89 89),(R u59 Z3009 59),(R u59 Z3009 59)⟩⟩,⟨⟨Z611,Z4733,Z611,Z611⟩,⟨(R u32 Z1522 32),Z5662,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2340,Z6592,Z2340,Z2340⟩,⟨Z3264,(R Z7396 u75 75),Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5053,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5834,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u112 Z2485 112),Z6805,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3465,(R Z7581 u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z249,Z3762,Z249,Z249⟩,⟨(R u85 Z1126 85),Z5262,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z2028,Z6110,Z2028,Z2028⟩,⟨Z2830,Z7005,Z2830,Z2830⟩⟩,⟨⟨Z385,Z3985,Z385,Z385⟩,⟨(R u59 Z1370 59),Z5441,(R u59 Z1370 59),(R u59 Z1370 59)⟩,⟨Z2226,Z6350,Z2226,Z2226⟩,⟨(R Z3103 u123 123),Z7162,(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R Z644 u9 9),Z4779,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1560 96),Z5702,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2378 112),Z6713,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3324,(R Z7435 u89 89),Z3324,Z3324⟩⟩,⟨⟨(R Z932 u81 81),Z5072,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1801,Z5867,Z1801,Z1801⟩,⟨(R u113 Z2605 113),Z6852,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3533,Z7622,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3617,Z7778,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z988 u81 81),Z5144,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1850,Z5974,Z1850,Z1850⟩,⟨Z2672,Z6898,Z2672,Z2672⟩⟩,⟨⟨(R Z297 u69 69),Z3825,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 Z1190 85),Z5305,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u112 Z2076 112),Z6166,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2936 113),(R Z7064 u75 75),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u74 Z501 74),Z4289,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1426 32),Z5560,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2279 112),Z6416,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3143,(R Z7319 u75 75),Z3143,Z3143⟩⟩,⟨⟨(R u74 Z703 74),Z4863,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1607 96),Z5746,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2431 112),Z6744,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3385,Z7487,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z159,Z3654,Z7839,Z159⟩,⟨Z1018,Z5192,Z1018,Z1018⟩,⟨Z1924,Z6028,Z1924,Z1924⟩,⟨(R u118 Z2777 118),Z6939,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z331,Z3856,Z331,Z331⟩,⟨(R u96 Z1236 96),Z5359,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2133 u97 97),(R Z6278 u75 75),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2984,Z7089,Z2984,Z2984⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4625,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1479,Z5625,Z1479,Z1479⟩,⟨Z2327,(R Z6512 u89 89),Z2327,Z2327⟩,⟨(R u118 Z3202 118),(R Z7366 u75 75),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z764,Z4932,Z764,Z764⟩,⟨(R u96 Z1649 96),Z5787,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),Z6784,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3437,Z7535,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z185,Z3706,Z185,Z185⟩,⟨(R u85 Z1070 85),Z5229,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z2000 u37 37),Z6074,(R Z2000 u37 37),(R Z2000 u37 37)⟩,⟨Z2801,Z6965,Z2801,Z2801⟩⟩,⟨⟨Z357,Z3874,Z357,Z357⟩,⟨Z1322,Z5400,Z1322,Z1322⟩,⟨(R u74 Z2181 74),Z6322,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R u59 (R (R Z3023 u51 51) u57 57) 59),(R Z7127 u89 89),(R u59 (R (R Z3023 u51 51) u57 57) 59),(R u59 (R (R Z3023 u51 51) u57 57) 59)⟩⟩,⟨⟨Z621,Z4755,Z621,Z621⟩,⟨(R u32 Z1532 32),Z5681,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2350 48),Z6640,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7404,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5058,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,Z5847,Z1765,Z1765⟩,⟨(R u113 Z2506 113),Z6812,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3495,(R Z7587 u89 89),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z261,Z3767,Z261,Z261⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5266,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u48 Z2039 48),Z6118,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2834 u117 117),Z7018,(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z404,Z4025,Z404,Z404⟩,⟨(R u59 Z1376 59),Z5491,(R u59 Z1376 59),(R u59 Z1376 59)⟩,⟨(R (R Z2239 u75 75) u123 123),(R Z6359 u89 89),(R (R Z2239 u75 75) u123 123),(R (R Z2239 u75 75) u123 123)⟩,⟨Z3108,(R Z7293 u75 75),Z3108,Z3108⟩⟩,⟨⟨Z654,Z4783,Z654,Z654⟩,⟨(R u32 Z1574 32),Z5707,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2388 112),Z6718,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3328,(R Z7441 u89 89),Z3328,Z3328⟩⟩,⟨⟨Z941,Z5097,Z941,Z941⟩,⟨Z1811,Z5871,Z1811,Z1811⟩,⟨(R Z2626 u123 123),Z6865,(R Z2626 u123 123),(R Z2626 u123 123)⟩,⟨Z3553,(R Z7698 u89 89),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3632,Z7784,(R u74 (R u65 Z66 65) 74)⟩,⟨Z992,Z5152,Z992,Z992⟩,⟨Z1864,(R Z5988 u89 89),Z1864,Z1864⟩,⟨Z2676,(R Z6919 u75 75),Z2676,Z2676⟩⟩,⟨⟨Z303,Z3829,Z303,Z303⟩,⟨(R u32 Z1203 32),Z5312,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6238 u75 75),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2959,Z7069,Z2959,Z2959⟩⟩,⟨⟨(R u74 Z505 74),Z4445,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u96 Z1440 96),Z5570,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2286 112),Z6428,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3153 u117 117),(R Z7326 u75 75),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z721,Z4900,Z721,Z721⟩,⟨(R u32 Z1629 32),Z5752,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2435 112),(R Z6765 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3395,Z7495,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3672,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1023,Z5198,Z1023,Z1023⟩,⟨(R u118 (R u101 Z1953 101) 118),(R Z6040 u75 75),(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6945,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z343,Z3860,Z343,Z343⟩,⟨(R u96 Z1244 96),Z5368,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u34 Z2138 34),(R Z6283 u75 75),(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨Z2993,(R Z7096 u89 89),Z2993,Z2993⟩⟩,⟨⟨Z573,Z4669,Z573,Z573⟩,⟨(R u85 Z1500 85),Z5640,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u101 Z2332 101),(R Z6530 u89 89),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨(R u59 Z3223 59),(R Z7379 u75 75),(R u59 Z3223 59),(R u59 Z3223 59)⟩⟩,⟨⟨Z774,Z4992,Z774,Z774⟩,⟨(R u96 Z1653 96),Z5816,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2477 112),Z6790,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3446,Z7548,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z189,Z3737,Z189,Z189⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5247,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u101 Z2006 101),Z6088,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨(R Z2809 u51 51),(R Z6983 u89 89),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨Z366,Z3878,Z366,Z366⟩,⟨(R u74 Z1347 74),Z5407,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u59 Z2201 59),Z6334,(R u59 Z2201 59),(R u59 Z2201 59)⟩,⟨(R u59 Z3055 59),Z7142,(R u59 Z3055 59),(R u59 Z3055 59)⟩⟩,⟨⟨Z628,Z4763,Z628,Z628⟩,⟨(R u96 Z1546 96),Z5690,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2360 48),Z6652,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7410,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z905 u50 50),Z5064,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5855,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6830 u89 89),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3501,Z7602,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3774,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1155,Z5274,Z1155,Z1155⟩,⟨(R u48 Z2047 48),Z6134,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z2839 u117 117),Z7024,(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨(R u65 Z450 65),Z4109,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1407 u75 75) u89 89),Z5508,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u48 Z2243 48),Z6374,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3115,(R Z7300 u75 75),Z3115,Z3115⟩⟩,⟨⟨(R Z665 u69 69),Z4795,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1579 32),Z5720,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2402 48),Z6725,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3337,Z7457,Z3337,Z3337⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5116,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1815 u97 97),Z5918,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2647,Z6871,Z2647,Z2647⟩,⟨Z3561,(R Z7704 u89 89),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3639,Z7795,(R u65 Z117 65)⟩,⟨Z999,Z5173,Z999,Z999⟩,⟨(R Z1868 u98 98),Z6004,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2680,(R Z6926 u75 75),Z2680,Z2680⟩⟩,⟨⟨Z310,Z3842,Z310,Z310⟩,⟨(R u32 Z1215 32),Z5336,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2112,(R (R Z6250 u75 75) u89 89),Z2112,Z2112⟩,⟨(R (R Z2968 u50 50) u57 57),Z7076,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z509 74),Z4497,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u96 Z1450 96),Z5581,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2302,Z6440,Z2302,Z2302⟩,⟨Z3158,(R (R Z7344 u75 75) u89 89),Z3158,Z3158⟩⟩,⟨⟨Z737,Z4909,Z737,Z737⟩,⟨(R u32 Z1638 32),Z5770,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2458 48),(R Z6772 u75 75),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3425,(R Z7513 u89 89),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z173,Z3680,Z173,Z173⟩,⟨Z1031,Z5204,Z1031,Z1031⟩,⟨(R u118 (R u101 Z1960 101) 118),Z6048,(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6952,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R Z347 u69 69),Z3864,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1275 u9 9),Z5374,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R u34 Z2153 34),Z6294,(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨Z2997,Z7103,Z2997,Z2997⟩⟩,⟨⟨(R Z591 u10 10),Z4709,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u85 Z1512 85),Z5657,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u101 Z2336 101),Z6578,(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨(R Z3259 u123 123),(R Z7385 u75 75),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5001,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1657 96),Z5825,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2481 112),Z6797,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3456,Z7554,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3758,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1120 u21 21) u54 54),Z5257,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨(R u101 Z2016 101),Z6098,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z2820,(R Z6989 u89 89),Z2820,Z2820⟩⟩,⟨⟨Z377,Z3884,Z377,Z377⟩,⟨(R u74 Z1352 74),Z5416,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u59 Z2205 59),Z6339,(R u59 Z2205 59),(R u59 Z2205 59)⟩,⟨Z3092,Z7155,Z3092,Z3092⟩⟩,⟨⟨Z638,Z4773,Z638,Z638⟩,⟨(R u96 Z1556 96),Z5696,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2364 48),Z6692,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3320,Z7417,Z3320,Z3320⟩⟩,⟨⟨Z920,Z5068,Z920,Z920⟩,⟨Z1797,Z5860,Z1797,Z1797⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6836 u89 89),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3510,Z7615,Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z289,Z3799,Z289,Z289⟩,⟨(R u85 Z1175 85),Z5287,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2061 112),Z6146,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2865,Z7035,Z2865,Z2865⟩⟩,⟨⟨(R u74 Z491 74),Z4197,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R (R Z1411 u75 75) u123 123),Z5529,(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,⟨(R u48 Z2255 48),Z6388,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3125,(R Z7306 u75 75),Z3125,Z3125⟩⟩,⟨⟨(R Z670 u69 69),Z4835,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u96 Z1599 96),Z5735,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2406 48),(R Z6732 u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3352,Z7470,Z3352,Z3352⟩⟩,⟨⟨Z971,Z5132,Z971,Z971⟩,⟨(R u34 Z1820 34),Z5951,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6885 u75 75),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3589,(R Z7717 u89 89),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R Z7729 u89 89),(R u65 Z19 65)⟩,⟨(R Z984 u81 81),Z5139,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u34 Z1833 34),(R Z5966 u75 75),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨Z2664,Z6894,Z2664,Z2664⟩⟩,⟨⟨(R Z294 u69 69),Z3822,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 Z1187 85),Z5302,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u112 Z2071 112),Z6159,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2891,(R Z7059 u75 75),Z2891,Z2891⟩⟩,⟨⟨(R u74 Z498 74),Z4241,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1420 32),Z5547,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2273 112),(R Z6406 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3132,(R Z7314 u75 75),Z3132,Z3132⟩⟩,⟨⟨(R Z694 u10 10),Z4848,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1604 96),Z5743,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2428 112),Z6739,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3378,Z7478,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3647,Z7829,(R Z139 u75 75)⟩,⟨Z1014,Z5186,Z1014,Z1014⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z6018,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨(R u118 Z2774 118),Z6933,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R Z322 u3 3),Z3852,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u96 Z1229 96),Z5355,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2125,(R Z6268 u75 75),Z2125,Z2125⟩,⟨Z2978,(R Z7084 u89 89),Z2978,Z2978⟩⟩,⟨⟨Z522,Z4577,Z522,Z522⟩,⟨(R u96 Z1458 96),Z5603,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2317 u37 37),(R Z6506 u89 89),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨(R Z3184 u54 54),(R (R Z7352 u75 75) u89 89),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z742,Z4925,Z742,Z742⟩,⟨(R u96 Z1646 96),Z5778,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2468 48),Z6779,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3433,(R Z7521 u89 89),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z179,Z3701,Z179,Z179⟩,⟨Z1039,Z5224,Z1039,Z1039⟩,⟨Z1996,(R Z6059 u89 89),Z1996,Z1996⟩,⟨Z2795,(R Z6960 u89 89),Z2795,Z2795⟩⟩,⟨⟨Z353,Z3870,Z353,Z353⟩,⟨Z1309,Z5394,Z1309,Z1309⟩,⟨(R u74 Z2169 74),(R Z6308 u89 89),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u59 Z3018 59),(R Z7122 u89 89),(R u59 Z3018 59),(R u59 Z3018 59)⟩⟩,⟨⟨(R Z616 u75 75),Z4734,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u32 Z1523 32),Z5668,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u101 Z2341 101),Z6600,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7398,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5055,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5835,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2487 112),(R Z6807 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3488,(R Z7582 u89 89),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z251,Z3763,Z251,Z251⟩,⟨(R u85 Z1127 85),Z5263,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u48 Z2032 48),Z6112,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2831,Z7006,Z2831,Z2831⟩⟩,⟨⟨Z400,Z3993,Z400,Z400⟩,⟨(R u59 Z1373 59),Z5459,(R u59 Z1373 59),(R u59 Z1373 59)⟩,⟨(R Z2236 u123 123),Z6352,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3104,Z7167,Z3104,Z3104⟩⟩,⟨⟨Z647,Z4780,Z647,Z647⟩,⟨(R u96 Z1561 96),Z5704,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2385 112),(R Z6715 u75 75),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3325,(R Z7437 u89 89),Z3325,Z3325⟩⟩,⟨⟨(R Z933 u81 81),Z5077,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1808,Z5868,Z1808,Z1808⟩,⟨(R u113 Z2613 113),Z6853,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3534,Z7627,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3618,Z7779,(R u65 Z62 65)⟩,⟨Z989,Z5145,Z989,Z989⟩,⟨Z1852,Z5978,Z1852,Z1852⟩,⟨Z2673,Z6900,Z2673,Z2673⟩⟩,⟨⟨(R Z298 u69 69),Z3826,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1193,Z5306,Z1193,Z1193⟩,⟨Z2083,Z6167,Z2083,Z2083⟩,⟨(R (R Z2942 u89 89) u123 123),(R Z7065 u75 75),(R (R Z2942 u89 89) u123 123),(R (R Z2942 u89 89) u123 123)⟩⟩,⟨⟨(R u74 Z502 74),Z4345,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1430 32),Z5562,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2280 112),Z6422,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3147,(R (R Z7321 u75 75) u89 89),Z3147,Z3147⟩⟩,⟨⟨(R u74 Z704 74),Z4865,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1608 96),Z5747,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2432 112),Z6745,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3388,(R Z7490 u89 89),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z160,Z3656,Z7850,Z160⟩,⟨Z1019,Z5194,Z1019,Z1019⟩,⟨(R u34 Z1937 34),Z6030,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨(R u118 Z2778 118),Z6940,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z332,Z3857,Z332,Z332⟩,⟨(R u96 Z1238 96),Z5360,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2134 u97 97),(R Z6280 u75 75),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2985,Z7091,Z2985,Z2985⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4633,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1482,Z5629,Z1482,Z1482⟩,⟨Z2328,(R Z6520 u89 89),Z2328,Z2328⟩,⟨Z3207,(R Z7367 u75 75),Z3207,Z3207⟩⟩,⟨⟨Z765,Z4940,Z765,Z765⟩,⟨(R u96 Z1650 96),Z5788,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),Z6786,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3439,Z7536,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z186,Z3708,Z186,Z186⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5230,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z2001 u37 37),Z6076,(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2802,Z6967,Z2802,Z2802⟩⟩,⟨⟨Z359,Z3875,Z359,Z359⟩,⟨Z1325,Z5401,Z1325,Z1325⟩,⟨(R Z2183 u98 98),Z6324,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u59 (R (R Z3025 u51 51) u57 57) 59),Z7138,(R u59 (R (R Z3025 u51 51) u57 57) 59),(R u59 (R (R Z3025 u51 51) u57 57) 59)⟩⟩,⟨⟨Z622,Z4756,Z622,Z622⟩,⟨(R u32 Z1533 32),Z5683,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2351 48),Z6643,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7405,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5059,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1770,Z5849,Z1770,Z1770⟩,⟨(R u113 Z2508 113),Z6814,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3496,Z7598,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z262,Z3769,Z262,Z262⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5267,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u48 Z2041 48),Z6120,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2835 u117 117),Z7019,(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z405,Z4037,Z405,Z405⟩,⟨(R u59 Z1379 59),Z5492,(R u59 Z1379 59),(R u59 Z1379 59)⟩,⟨(R (R Z2240 u75 75) u123 123),(R Z6360 u89 89),(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,⟨Z3109,(R Z7294 u75 75),Z3109,Z3109⟩⟩,⟨⟨Z656,Z4785,Z656,Z656⟩,⟨(R u32 Z1575 32),Z5712,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2389 112),(R Z6720 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3331,(R Z7443 u89 89),Z3331,Z3331⟩⟩,⟨⟨(R Z958 u51 51),Z5100,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R Z1812 u97 97),Z5872,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2628,Z6866,Z2628,Z2628⟩,⟨Z3555,(R Z7699 u89 89),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3633,Z7786,(R u65 Z67 65)⟩,⟨Z993,Z5156,Z993,Z993⟩,⟨(R Z1865 u98 98),Z5994,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2677,(R (R Z6921 u75 75) u89 89),Z2677,Z2677⟩⟩,⟨⟨Z304,Z3830,Z304,Z304⟩,⟨(R u32 Z1206 32),Z5330,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6240 u75 75),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2962,(R Z7071 u89 89),Z2962,Z2962⟩⟩,⟨⟨(R u74 Z506 74),Z4473,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u96 Z1444 96),Z5573,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2287 112),Z6434,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3155 u117 117),(R Z7328 u75 75),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z724,Z4902,Z724,Z724⟩,⟨(R u32 Z1632 32),Z5764,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2436 112),(R Z6766 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3397,Z7497,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3675,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1024,Z5199,Z1024,Z1024⟩,⟨(R u101 Z1954 101),Z6042,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6946,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨Z344,Z3861,Z344,Z344⟩,⟨(R u96 Z1245 96),Z5369,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u34 Z2141 34),(R Z6284 u75 75),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨Z2994,Z7098,Z2994,Z2994⟩⟩,⟨⟨(R Z587 u10 10),Z4677,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u85 Z1501 85),Z5649,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2333,(R Z6532 u89 89),Z2333,Z2333⟩,⟨(R u59 Z3228 59),(R Z7380 u75 75),(R u59 Z3228 59),(R u59 Z3228 59)⟩⟩,⟨⟨(R Z775 u75 75),Z4993,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u96 Z1654 96),Z5820,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2478 112),Z6792,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3452,Z7549,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z191,Z3739,Z191,Z191⟩,⟨Z1095,Z5252,Z1095,Z1095⟩,⟨(R u101 Z2007 101),Z6089,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R Z2810 u51 51),(R Z6985 u89 89),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨Z372,Z3879,Z372,Z372⟩,⟨Z1348,Z5413,Z1348,Z1348⟩,⟨Z2202,Z6336,Z2202,Z2202⟩,⟨(R u59 Z3056 59),Z7144,(R u59 Z3056 59),(R u59 Z3056 59)⟩⟩,⟨⟨Z632,Z4768,Z632,Z632⟩,⟨(R u96 Z1547 96),Z5692,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2361 48),Z6660,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3317,(R Z7412 u89 89),Z3317,Z3317⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5065,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5856,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2550 113),(R Z6832 u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3503,Z7604,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3793,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1167,Z5276,Z1167,Z1167⟩,⟨(R u48 Z2048 48),Z6136,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2840,Z7026,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z486 74),Z4117,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R Z1408 u89 89) u123 123),Z5514,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R u48 Z2248 48),Z6376,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3119,(R Z7301 u75 75),Z3119,Z3119⟩⟩,⟨⟨(R Z666 u69 69),Z4798,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1580 32),Z5726,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2403 48),Z6727,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3339,Z7458,Z3339,Z3339⟩⟩,⟨⟨Z967,Z5122,Z967,Z967⟩,⟨(R Z1817 u97 97),Z5930,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2648,Z6878,Z2648,Z2648⟩,⟨Z3563,(R Z7712 u89 89),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3641,Z7819,(R u65 Z118 65)⟩,⟨Z1001,Z5178,Z1001,Z1001⟩,⟨Z1869,Z6006,Z1869,Z1869⟩,⟨(R u49 Z2692 49),(R Z6928 u75 75),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z314,Z3847,Z314,Z314⟩,⟨(R u32 Z1216 32),Z5337,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2115,(R (R Z6252 u75 75) u89 89),Z2115,Z2115⟩,⟨(R (R Z2970 u50 50) u57 57),Z7078,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z510 74),Z4501,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u96 Z1451 96),Z5583,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2305,Z6446,Z2305,Z2305⟩,⟨(R Z3179 u54 54),(R (R Z7346 u75 75) u89 89),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z738,Z4910,Z738,Z738⟩,⟨(R u32 Z1642 32),Z5773,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2461 48),(R Z6773 u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3427,(R Z7515 u89 89),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z174,Z3683,Z174,Z174⟩,⟨Z1035,Z5206,Z1035,Z1035⟩,⟨(R u118 Z1966 118),Z6050,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2787,Z6953,Z2787,Z2787⟩⟩,⟨⟨(R Z348 u69 69),Z3866,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R (R Z1278 u9 9) u57 57),Z5376,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R Z2159 u10 10),Z6296,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2998,Z7104,Z2998,Z2998⟩⟩,⟨⟨(R u74 Z605 74),Z4717,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1515 u89 89),Z5658,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2337,Z6580,Z2337,Z2337⟩,⟨(R Z3260 u123 123),(R Z7387 u75 75),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5007,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1658 96),Z5826,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2482 112),Z6799,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3458,Z7556,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3759,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u85 Z1122 85),Z5258,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u101 Z2017 101),Z6100,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨Z2821,(R Z6991 u89 89),Z2821,Z2821⟩⟩,⟨⟨Z378,Z3885,Z378,Z378⟩,⟨(R u74 Z1353 74),Z5417,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u59 Z2206 59),Z6340,(R u59 Z2206 59),(R u59 Z2206 59)⟩,⟨(R Z3099 u123 123),Z7157,(R Z3099 u123 123),(R Z3099 u123 123)⟩⟩,⟨⟨(R Z639 u9 9),Z4774,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1557 96),Z5697,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2375 112),Z6700,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3321,Z7419,Z3321,Z3321⟩⟩,⟨⟨Z921,Z5069,Z921,Z921⟩,⟨Z1798,Z5861,Z1798,Z1798⟩,⟨(R u113 Z2557 113),(R Z6838 u89 89),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3512,Z7617,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z290,Z3800,Z290,Z290⟩,⟨(R u85 Z1177 85),Z5288,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u112 Z2064 112),Z6148,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z2866 u54 54),(R Z7053 u75 75),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R u74 Z492 74),Z4205,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R (R (R Z1412 u75 75) u89 89) u123 123),Z5531,(R (R (R Z1412 u75 75) u89 89) u123 123),(R (R (R Z1412 u75 75) u89 89) u123 123)⟩,⟨(R u48 Z2259 48),Z6390,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3127 u57 57),(R Z7307 u75 75),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z671,Z4839,Z671,Z671⟩,⟨(R u96 Z1600 96),Z5736,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2407 48),Z6733,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3357,Z7471,Z3357,Z3357⟩⟩,⟨⟨Z972,Z5133,Z972,Z972⟩,⟨(R u34 Z1821 34),Z5954,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6887,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3591,(R Z7719 u89 89),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R Z7731 u89 89),(R u65 Z21 65)⟩,⟨(R Z985 u81 81),Z5140,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u34 Z1834 34),(R Z5968 u75 75),(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2670,Z6895,Z2670,Z2670⟩⟩,⟨⟨(R Z295 u69 69),Z3823,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 Z1188 85),Z5303,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2073 112),Z6160,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2924 113),(R Z7061 u75 75),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u74 Z499 74),Z4245,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1424 32),Z5548,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2274 112),(R Z6408 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3138,(R Z7316 u75 75),Z3138,Z3138⟩⟩,⟨⟨(R Z697 u10 10),Z4853,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1605 96),Z5744,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2429 112),Z6741,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3382,Z7483,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z141,Z3649,Z7831,Z141⟩,⟨Z1015,Z5189,Z1015,Z1015⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z6020,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R u118 Z2775 118),(R Z6935 u89 89),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨(R Z323 u3 3),Z3854,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1232 96),Z5357,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2130 u97 97),(R Z6270 u75 75),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2979,Z7086,Z2979,Z2979⟩⟩,⟨⟨Z531,Z4585,Z531,Z531⟩,⟨Z1466,Z5616,Z1466,Z1466⟩,⟨(R Z2319 u37 37),(R Z6508 u89 89),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨(R u118 Z3189 118),(R Z7363 u75 75),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z748,Z4926,Z748,Z748⟩,⟨(R u96 Z1647 96),Z5784,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2469 48),Z6780,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3434,Z7532,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z183,Z3703,Z183,Z183⟩,⟨Z1040,Z5225,Z1040,Z1040⟩,⟨Z1997,(R Z6060 u89 89),Z1997,Z1997⟩,⟨Z2796,Z6962,Z2796,Z2796⟩⟩,⟨⟨Z354,Z3871,Z354,Z354⟩,⟨Z1312,Z5396,Z1312,Z1312⟩,⟨(R u74 Z2172 74),Z6314,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u59 (R (R Z3020 u51 51) u57 57) 59),(R Z7124 u89 89),(R u59 (R (R Z3020 u51 51) u57 57) 59),(R u59 (R (R Z3020 u51 51) u57 57) 59)⟩⟩,⟨⟨Z618,Z4745,Z618,Z618⟩,⟨(R u32 Z1530 32),Z5669,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2344,Z6632,Z2344,Z2344⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7400 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5056,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5836,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u49 Z2501 49),Z6809,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3489,(R Z7584 u89 89),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z256,Z3764,Z256,Z256⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5264,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u48 Z2035 48),Z6114,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2832,Z7008,Z2832,Z2832⟩⟩,⟨⟨Z401,Z4001,Z401,Z401⟩,⟨Z1374,Z5467,Z1374,Z1374⟩,⟨(R Z2237 u75 75),(R Z6357 u89 89),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3105,Z7169,Z3105,Z3105⟩⟩,⟨⟨Z648,Z4781,Z648,Z648⟩,⟨Z1572,Z5705,Z1572,Z1572⟩,⟨(R u112 Z2386 112),Z6716,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3326,(R Z7438 u89 89),Z3326,Z3326⟩⟩,⟨⟨(R Z934 u81 81),Z5083,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1809,Z5869,Z1809,Z1809⟩,⟨(R u113 Z2614 113),Z6855,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3539,Z7629,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3619,Z7781,(R u74 (R u65 Z63 65) 74)⟩,⟨Z990,Z5146,Z990,Z990⟩,⟨Z1853,Z5980,Z1853,Z1853⟩,⟨Z2674,(R Z6917 u75 75),Z2674,Z2674⟩⟩,⟨⟨Z300,Z3827,Z300,Z300⟩,⟨Z1199,Z5309,Z1199,Z1199⟩,⟨Z2084,Z6168,Z2084,Z2084⟩,⟨Z2946,(R Z7067 u75 75),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z503 74),Z4389,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1431 32),Z5563,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2281 112),Z6424,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3150,(R Z7323 u75 75),Z3150,Z3150⟩⟩,⟨⟨(R u74 Z714 74),Z4867,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u32 Z1627 32),Z5749,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2433 112),Z6747,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3393,Z7492,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z161,Z3658,Z161,Z161⟩,⟨Z1021,Z5196,Z1021,Z1021⟩,⟨(R u34 Z1942 34),Z6032,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R u118 Z2779 118),Z6942,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨Z333,Z3858,Z333,Z333⟩,⟨(R u96 Z1241 96),Z5362,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2135 u97 97),(R Z6281 u75 75),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2988,Z7092,Z2988,Z2988⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4637,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1485,Z5630,Z1485,Z1485⟩,⟨(R u101 Z2329 101),(R Z6522 u89 89),(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3211,(R Z7369 u75 75),Z3211,Z3211⟩⟩,⟨⟨(R Z772 u75 75),Z4942,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1651 96),Z5813,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2475 112),Z6787,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3443,Z7538,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z187,Z3733,Z187,Z187⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5231,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z2002,Z6078,Z2002,Z2002⟩,⟨Z2803,Z6968,Z2803,Z2803⟩⟩,⟨⟨Z360,Z3876,Z360,Z360⟩,⟨(R Z1330 u10 10),Z5404,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2189,Z6326,Z2189,Z2189⟩,⟨Z3052,Z7139,Z3052,Z3052⟩⟩,⟨⟨Z626,Z4757,Z626,Z626⟩,⟨(R u32 Z1534 32),Z5684,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2352 48),Z6644,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7407,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z883,Z5061,Z883,Z883⟩,⟨(R (R Z1786 u33 33) u51 51),Z5851,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2512 113),Z6815,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3498,Z7599,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z263,Z3771,Z263,Z263⟩,⟨(R u118 Z1140 118),Z5269,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u48 Z2044 48),(R Z6126 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2836 u117 117),Z7021,(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4045,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u59 Z1380 59),Z5505,(R u59 Z1380 59),(R u59 Z1380 59)⟩,⟨(R (R Z2241 u75 75) u123 123),Z6366,(R (R Z2241 u75 75) u123 123),(R (R Z2241 u75 75) u123 123)⟩,⟨Z3113,(R (R Z7296 u75 75) u89 89),Z3113,Z3113⟩⟩,⟨⟨Z657,Z4787,Z657,Z657⟩,⟨(R u32 Z1576 32),Z5713,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2390 112),Z6722,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3333,Z7454,Z3333,Z3333⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5104,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1813 u97 97),Z5879,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2645,Z6868,Z2645,Z2645⟩,⟨Z3559,(R Z7701 u89 89),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3635,Z7791,(R u74 (R u65 Z69 65) 74)⟩,⟨Z996,Z5160,Z996,Z996⟩,⟨(R Z1866 u98 98),Z5996,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2678,(R Z6923 u75 75),Z2678,Z2678⟩⟩,⟨⟨Z308,Z3831,Z308,Z308⟩,⟨(R u32 Z1209 32),Z5333,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6242 u75 75),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2965,Z7073,Z2965,Z2965⟩⟩,⟨⟨(R u74 Z507 74),Z4481,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u96 Z1445 96),Z5574,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2292,Z6436,Z2292,Z2292⟩,⟨(R Z3156 u117 117),(R Z7329 u75 75),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z735,Z4903,Z735,Z735⟩,⟨(R u32 Z1633 32),Z5765,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2437 112),(R (R Z6768 u75 75) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3399,Z7498,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3677,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1025,Z5200,Z1025,Z1025⟩,⟨(R u118 (R u101 Z1958 101) 118),Z6044,(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R Z6948 u89 89),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z345,Z3862,Z345,Z345⟩,⟨(R u96 Z1247 96),Z5370,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u34 Z2144 34),(R Z6290 u75 75),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2995,Z7100,Z2995,Z2995⟩⟩,⟨⟨(R Z588 u10 10),Z4681,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u85 Z1506 85),Z5651,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2334,Z6574,Z2334,Z2334⟩,⟨(R u59 Z3229 59),(R Z7382 u75 75),(R u59 Z3229 59),(R u59 Z3229 59)⟩⟩,⟨⟨Z777,Z4996,Z777,Z777⟩,⟨(R u96 Z1655 96),Z5821,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2479 112),Z6793,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3454,Z7551,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z192,Z3741,Z192,Z192⟩,⟨(R Z1116 u21 21),Z5253,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u101 Z2014 101),Z6090,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R Z2813 u51 51),(R Z6986 u89 89),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z374,Z3880,Z374,Z374⟩,⟨(R u74 Z1349 74),Z5414,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u59 Z2203 59),Z6337,(R u59 Z2203 59),(R u59 Z2203 59)⟩,⟨(R u59 Z3060 59),Z7152,(R u59 Z3060 59),(R u59 Z3060 59)⟩⟩,⟨⟨Z633,Z4771,Z633,Z633⟩,⟨(R u96 Z1548 96),Z5694,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2362 48),Z6664,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3318,Z7414,Z3318,Z3318⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5066,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5857,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2552 113),(R Z6833 u89 89),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3505,Z7612,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z287,Z3794,Z287,Z287⟩,⟨(R Z1172 u21 21),Z5280,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u48 Z2050 48),Z6142,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2846,Z7031,Z2846,Z2846⟩⟩,⟨⟨(R u74 Z488 74),Z4185,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R (R Z1409 u75 75) u89 89) u123 123),Z5524,(R (R (R Z1409 u75 75) u89 89) u123 123),(R (R (R Z1409 u75 75) u89 89) u123 123)⟩,⟨(R u48 Z2249 48),Z6378,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3120,(R Z7303 u75 75),Z3120,Z3120⟩⟩,⟨⟨(R Z668 u69 69),Z4820,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1581 32),Z5727,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2404 48),Z6728,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3341,Z7460,Z3341,Z3341⟩⟩,⟨⟨Z968,Z5124,Z968,Z968⟩,⟨Z1818,Z5942,Z1818,Z1818⟩,⟨(R (R Z2649 u50 50) u51 51),Z6880,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3564,(R Z7714 u89 89),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3642,Z7820,(R u65 Z126 65)⟩,⟨Z1002,Z5183,Z1002,Z1002⟩,⟨(R Z1870 u98 98),Z6008,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R (R Z2705 u21 21) u37 37) u54 54),(R Z6929 u75 75),(R (R (R Z2705 u21 21) u37 37) u54 54),(R (R (R Z2705 u21 21) u37 37) u54 54)⟩⟩,⟨⟨Z315,Z3848,Z315,Z315⟩,⟨(R u32 Z1218 32),Z5345,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2116,(R Z6258 u75 75),Z2116,Z2116⟩,⟨(R (R Z2971 u50 50) u57 57),Z7079,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z511 74),Z4509,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u96 Z1452 96),Z5585,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2308,Z6448,Z2308,Z2308⟩,⟨(R Z3180 u54 54),(R (R Z7347 u75 75) u89 89),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z739,Z4915,Z739,Z739⟩,⟨(R u96 Z1643 96),Z5775,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2462 48),(R Z6775 u75 75),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3428,(R Z7516 u89 89),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z175,Z3684,Z175,Z175⟩,⟨Z1036,Z5207,Z1036,Z1036⟩,⟨(R u118 Z1970 118),Z6052,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2789,Z6955,Z2789,Z2789⟩⟩,⟨⟨(R Z349 u69 69),Z3867,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R (R Z1279 u9 9) u57 57),Z5381,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2165,Z6298,Z2165,Z2165⟩,⟨(R u59 Z3005 59),Z7106,(R u59 Z3005 59),(R u59 Z3005 59)⟩⟩,⟨⟨(R u74 Z606 74),Z4725,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u32 Z1520 32),Z5660,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u101 Z2338 101),Z6588,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3261,(R Z7392 u75 75),Z3261,Z3261⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5020,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u34 Z1723 34),Z5827,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2483 112),Z6800,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3460,Z7563,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3760,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1124 85),Z5259,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z2018 101),(R Z6106 u75 75),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z2822,Z7002,Z2822,Z2822⟩⟩,⟨⟨Z379,Z3886,Z379,Z379⟩,⟨(R Z1355 u89 89),Z5436,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u59 Z2209 59),Z6346,(R u59 Z2209 59),(R u59 Z2209 59)⟩,⟨(R Z3100 u123 123),Z7159,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨(R Z640 u9 9),Z4775,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1558 96),Z5700,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2376 112),Z6706,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3322,Z7420,Z3322,Z3322⟩⟩,⟨⟨Z927,Z5070,Z927,Z927⟩,⟨Z1799,Z5862,Z1799,Z1799⟩,⟨(R u113 Z2602 113),Z6849,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3528,Z7619,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z291,Z3801,Z291,Z291⟩,⟨(R u85 Z1178 85),Z5291,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u112 Z2065 112),Z6156,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u118 Z2867 118),(R Z7054 u75 75),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u74 Z495 74),Z4213,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1413,Z5537,Z1413,Z1413⟩,⟨(R u48 Z2260 48),Z6392,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3128 u57 57),(R (R Z7309 u75 75) u89 89),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z679,Z4840,Z679,Z679⟩,⟨(R u96 Z1601 96),Z5738,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2408 48),Z6734,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3359,Z7473,Z3359,Z3359⟩⟩,⟨⟨Z979,Z5134,Z979,Z979⟩,⟨(R u34 Z1822 34),Z5956,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2659,Z6888,Z2659,Z2659⟩,⟨Z3595,(R Z7720 u89 89),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44463 ok44463)
