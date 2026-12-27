import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s34317 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3490145) (lf 1108000964973576242) (lf 286731)) (node (lf 1360121175547961358) (lf 9371846801737359360040) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 122059751022790) (lf 882796797234806822) (lf 122059751022790) (lf 122059751022790)) (node (lf 16443662547) (lf 84671925010446) (lf 16443662547) (lf 16443662547))) (node (node (lf 783713206245908614) (lf 963883575726948387) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 135252682408119) (lf 9298059835337991585850) (lf 135252682408119) (lf 135252682408119)) (node (lf 48934106488855) (lf 1108000967859552338) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905641238745) (lf 945840589646282774) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10404369013426501148682) (lf 7379517368183718068248) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819325103) (lf 134151224172660) (lf 12819325103) (lf 12819325103)) (node (lf 1126021967331868826) (lf 11006148616) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3227907) (lf 9224110711864247484442) (lf 3227907) (lf 3227907))) (node (node (lf 1368103) (lf 9372062967922403770396) (lf 1368103) (lf 1368103)) (node (lf 127008023044231) (lf 1157559254183215118) (lf 127008023044231) (lf 127008023044231)) (node (lf 1990887) (lf 9076491715581447454732) (lf 1990887) (lf 1990887)) (node (lf 3440941) (lf 107763145932836) (lf 3440941) (lf 3440941)))) (node (node (node (lf 40133852274697) (lf 3408241) (lf 8560235113882099269700) (lf 40133852274697)) (node (lf 7583703081) (lf 7600959373956556062766) (lf 7583703081) (lf 7583703081)) (node (lf 14027448465) (lf 115459526115378) (lf 14027448465) (lf 14027448465)) (node (lf 139104933028021) (lf 7305658328797149446158) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1728659) (lf 7895918111459421437968) (lf 1728659) (lf 1728659)) (node (lf 12416622745) (lf 9372080998813587701818) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061571270) (lf 639588113840177160) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 67627146502203) (lf 891803990382395414) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 10478164982626875817996) (lf 6641539521041959993372) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1564861) (lf 108862456250376) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 1044942872669356040) (lf 16980353237) (lf 16980353237)) (node (lf 3326217) (lf 1107970178647736346) (lf 3326217) (lf 3326217))) (node (node (lf 1035927981128999046) (lf 7379517371482252951582) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 114912455614661) (lf 127554154201110) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781927) (lf 882782497342373900) (lf 16577781927) (lf 16577781927)) (node (lf 3473723) (lf 134151425392676) (lf 3473723) (lf 3473723)))) (node (node (node (lf 42334217707533) (lf 3424633) (lf 9224317901636362715206) (lf 42334217707533)) (node (lf 1378133375436873762) (lf 9371873829932193398836) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 133605361377491) (lf 1157552660737228868) (lf 133605361377491) (lf 133605361377491)) (node (lf 1684415537855774774) (lf 7748515294555805351950) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 810733705035399300) (lf 9371873810140984098832) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 12819325083) (lf 9372081008709192351820) (lf 12819325083) (lf 12819325083)) (node (lf 14564384981) (lf 78068681129992) (lf 14564384981) (lf 14564384981)) (node (lf 2072701) (lf 1044942872669356054) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798358) (lf 6862963500321660567580) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1613893) (lf 738678858970333196) (lf 1613893) (lf 1613893)) (node (lf 17114587355) (lf 16509747208) (lf 17114587355) (lf 17114587355)) (node (lf 3326231) (lf 115459056353306) (lf 3326231) (lf 3326231))) (node (node (lf 128104447402149) (lf 8043681222930297585694) (lf 128104447402149) (lf 128104447402149)) (node (lf 7181393997) (lf 891801247240732698) (lf 7181393997) (lf 7181393997)) (node (lf 136905372803273) (lf 9224263826554996965388) (lf 136905372803273) (lf 136905372803273)) (node (lf 3342661) (lf 108862791794726) (lf 3342661) (lf 3342661)))) (node (node (node (lf 25840603766799) (lf 3539325) (lf 9224471030620763357266) (lf 25840603766799)) (node (lf 31339772796967) (lf 9371900852629469298742) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330785989) (lf 17248600134) (lf 121510330785989) (lf 121510330785989)) (node (lf 9372063017957968363702) (lf 9224317870850037137422) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 84628054252200188107210760) (lf 6641539518842936737816) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107357) (lf 9150666042126304673878) (lf 12685107357) (lf 12685107357)) (node (lf 67626341195803) (lf 137447140933640) (lf 67626341195803) (lf 67626341195803)) (node (lf 9445881521099733975230) (lf 1126027458379579414) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 303139) (lf 8855274910680699322396) (lf 303139) (lf 303139)) (node (lf 1026937276696404100) (lf 1157562552583929868) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1827025) (lf 693631310174011404) (lf 1827025) (lf 1827025)) (node (lf 3522845) (lf 7748380198661611896868) (lf 3522845) (lf 3522845))) (node (node (lf 11068316686594672459788) (lf 9372080983420424912926) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12249052440094493409292) (lf 891802896977936420) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16980418733) (lf 78068681195534) (lf 16980418733) (lf 16980418733)) (node (lf 3162451) (lf 9224480013630762303526) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 1108013059601662002) (lf 1204359)) (node (lf 11745419407) (lf 9371927866530652176424) (lf 11745419407) (lf 11745419407)) (node (lf 5436465229) (lf 1044926383820439590) (lf 5436465229) (lf 5436465229)) (node (lf 1126035163149394130) (lf 6125057700878335901710) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 927837191354310790) (lf 7526956208386795044880) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8120639543) (lf 8043735281518988918842) (lf 8120639543) (lf 8120639543)) (node (lf 47834326425623) (lf 17248878696) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445854497302006923448) (lf 1107970178647539734) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 120409073885339) (lf 8043618169236979400728) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292319) (lf 88520215609352) (lf 12819292319) (lf 12819292319)) (node (lf 6241869853) (lf 1044926379994693640) (lf 6241869853) (lf 6241869853)) (node (lf 3318163) (lf 7748380193164053757978) (lf 3318163) (lf 3318163))) (node (node (lf 1324087979945549858) (lf 7379454321087469649950) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1035945575462789254) (lf 90170758299670) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 15638241477) (lf 7231862344203410636812) (lf 15638241477) (lf 15638241477)) (node (lf 3457327) (lf 8560181053094384680996) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1188989886728896521) (lf 3506545) (lf 9003056050843736145988) (lf 1188989886728896521)) (node (lf 11879702673) (lf 9371873826633658515502) (lf 11879702673) (lf 11879702673)) (node (lf 16174948553) (lf 1318962) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040563618513076) (lf 9002758783581515202574) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14295474323) (lf 7379454313390888255504) (lf 14295474323) (lf 14295474323)) (node (lf 16711622809) (lf 9371873840927309676616) (lf 16711622809) (lf 16711622809)) (node (lf 1108007568621101254) (lf 76969169485832) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 13946297033705294348346) (lf 1098969576328445974) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 14832345243) (lf 7526983236581629083676) (lf 14832345243) (lf 14832345243)) (node (lf 2105535) (lf 127554154201096) (lf 2105535) (lf 2105535)) (node (lf 16980353181) (lf 13288128520) (lf 16980353181) (lf 16980353181)) (node (lf 3211535) (lf 8560172040397571784730) (lf 3211535) (lf 3211535))) (node (node (lf 31338833174565) (lf 7379535385880762466334) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107668906183) (lf 134149076582422) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642313) (lf 9395650572) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375425) (lf 9224471005331995918372) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9887797121271134789642) (lf 3187075) (lf 9224416980828165046342) (lf 9887797121271134789642)) (node (lf 64324987412517) (lf 9372080995515052818484) (lf 64324987412517) (lf 64324987412517)) (node (lf 1089990970819895442) (lf 1098986069875916868) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 140204444672231) (lf 9076680867865308987406) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 954862087519223940) (lf 9371927853336512643088) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 4094124085) (lf 9371909873022863589454) (lf 4094124085) (lf 4094124085)) (node (lf 14564368585) (lf 1044913185854963720) (lf 14564368585) (lf 14564368585)) (node (lf 114852675792889672658288700) (lf 945864778902454294) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 999903581619609754) (lf 8043564128240474112028) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 178125984563269) (lf 882794047046451212) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587343) (lf 1126035154961088520) (lf 17114587343) (lf 17114587343)) (node (lf 3473689) (lf 127553684439066) (lf 3473689) (lf 3473689))) (node (node (lf 8560118009301034123428) (lf 7896134291938117009438) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107553803) (lf 10335035418) (lf 6107553803) (lf 6107553803)) (node (lf 9150666052579048063176) (lf 127552744914956) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293511) (lf 115459861659686) (lf 3293511) (lf 3293511)))) (node (node (node (lf 43432789794827) (lf 3539327) (lf 9076897090125446414440) (lf 43432789794827)) (node (lf 34638307680295) (lf 9298122883533751631926) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916741) (lf 1157560357452955718) (lf 14295916741) (lf 14295916741)) (node (lf 9372058511608756486326) (lf 9224416950041839468558) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 17044376608779) (lf 7526983234382605828120) (lf 17044376608779) (lf 17044376608779)) (node (lf 16980091061) (lf 9150666044325327929434) (lf 16980091061) (lf 16980091061)) (node (lf 8255135771) (lf 882790193923571720) (lf 8255135771) (lf 8255135771)) (node (lf 1056895) (lf 1108019656671526934) (lf 1056895) (lf 1056895))) (node (node (lf 29140078370853) (lf 8043681221830785957916) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468220762757857351) (lf 738678859104550926) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810641) (lf 891789696731103244) (lf 1810641) (lf 1810641)) (node (lf 3178789) (lf 9076545771971115532324) (lf 3178789) (lf 3178789))) (node (node (lf 1450157) (lf 9150395800859894513704) (lf 1450157) (lf 1450157)) (node (lf 14832738501) (lf 1157552658589745188) (lf 14832738501) (lf 14832738501)) (node (lf 138554573095084) (lf 1044913185855029262) (lf 138554573095084) (lf 138554573095084)) (node (lf 3293523) (lf 13153894450) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 13221601413) (lf 3342691) (lf 16778215474) (lf 13221601413)) (node (lf 3288719405) (lf 8043618180232095678508) (lf 3288719405) (lf 3288719405)) (node (lf 5436448841) (lf 1098969579348983846) (lf 5436448841) (lf 5436448841)) (node (lf 66528305913909) (lf 7748371179367729233934) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 82209907356971112272592904) (lf 6715317483540607893520) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825541145) (lf 8855419042361449857082) (lf 3825541145) (lf 3825541145)) (node (lf 65427317907479) (lf 1157562558757945448) (lf 65427317907479) (lf 65427317907479)) (node (lf 69827377979483) (lf 882795691481792534) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 981871590655615122) (lf 7896134288639582126104) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 516157) (lf 17247158280) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 107756703334408) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 9076545766473557393434) (lf 3449251) (lf 3449251))) (node (node (lf 127005338443943) (lf 7527046288075924013086) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259987013) (lf 10804936726) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876133) (lf 9002749775282748817420) (lf 1876133) (lf 1876133)) (node (lf 3277107) (lf 9224263839749136498724) (lf 3277107) (lf 3277107)))) (node (node (node (lf 106507) (lf 3342709) (lf 135253084520516) (lf 106507)) (node (lf 16174686381) (lf 9372026949020989390894) (lf 16174686381) (lf 16174686381)) (node (lf 50033618231379) (lf 135250735710258) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040562678857908) (lf 891790796242960398) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14295474329) (lf 7896026197850478526480) (lf 14295474329) (lf 14295474329)) (node (lf 34638576115739) (lf 9371927884122838220872) (lf 34638576115739) (lf 34638576115739)) (node (lf 8120901719) (lf 9395339272) (lf 8120901719) (lf 8120901719)) (node (lf 139105067229371) (lf 115454224252950) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1302559) (lf 8043492070646436053020) (lf 1302559) (lf 1302559)) (node (lf 2105533) (lf 134151224066056) (lf 2105533) (lf 2105533)) (node (lf 6376087583) (lf 1098993765584617480) (lf 6376087583) (lf 6376087583)) (node (lf 3408145) (lf 9224254827052323602458) (lf 3408145) (lf 3408145))) (node (node (lf 57727649128487) (lf 7896044219945569435678) (lf 57727649128487) (lf 57727649128487)) (node (lf 972891882211819716) (lf 137449758998550) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1621361844068098088) (lf 7748515293456293724172) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3506497) (lf 945847186716246054) (lf 3506497) (lf 3506497)))) (node (node (node (lf 112711552966797) (lf 3309947) (lf 9076897071433748742214) (lf 112711552966797)) (node (lf 11363716799950966136868) (lf 8855337975369133785142) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 51132995625029) (lf 1157562556342026308) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775440055) (lf 108861181181966) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 47832447000599) (lf 5829873772398985314328) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094074925) (lf 9372081009808703979598) (lf 4094074925) (lf 4094074925)) (node (lf 14564270233) (lf 1125977980355592200) (lf 14564270233) (lf 14564270233)) (node (lf 16980549821) (lf 1107994367903711254) (lf 16980549821) (lf 16980549821))) (node (node (lf 270367) (lf 7896026204447548293148) (lf 270367) (lf 270367)) (node (lf 125907840344261) (lf 1044923633632083980) (lf 125907840344261) (lf 125907840344261)) (node (lf 778329) (lf 7231763265011608305676) (lf 778329) (lf 778329)) (node (lf 3244315) (lf 134150754304026) (lf 3244315) (lf 3244315))) (node (node (lf 1044936280432255140) (lf 8043735266125826129950) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1486237360290627594) (lf 1157559254988521498) (lf 1486237360290627594) (lf 1486237360290627594)) (node (lf 9150666052579047833768) (lf 135249326424076) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3457353) (lf 127554489745446) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9961593105864873598986) (lf 918813493921341456) (lf 137455329034356) (lf 9961593105864873598986)) (node (lf 65424633258007) (lf 9371927874227233570870) (lf 65424633258007) (lf 65424633258007)) (node (lf 134705007206597) (lf 1157552661676752978) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528306077785) (lf 9076897040647423164430) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 50031738724379) (lf 6715371531134182948888) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341883) (lf 9372063002007264231514) (lf 8523341883) (lf 8523341883)) (node (lf 122610245066907) (lf 10334978056) (lf 122610245066907) (lf 122610245066907)) (node (lf 2105599) (lf 738675004639838234) (lf 2105599) (lf 2105599))) (node (node (lf 1315079681447600162) (lf 8043735265026314502172) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 179226167328839) (lf 882794047180668942) (lf 179226167328839) (lf 179226167328839)) (node (lf 2105561) (lf 1107962482066112524) (lf 2105561) (lf 2105561)) (node (lf 3326245) (lf 945846087204618276) (lf 3326245) (lf 3326245))) (node (node (lf 12684992653) (lf 8855256902879259574312) (lf 12684992653) (lf 12684992653)) (node (lf 1695823) (lf 1098968479837356068) (lf 1695823) (lf 1695823)) (node (lf 1657395039200477232) (lf 1125977980355657742) (lf 1657395039200477232) (lf 1657395039200477232)) (node (lf 3539285) (lf 945864778902454322) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 11208351879) (lf 3309929) (lf 8560181070686570725444) (lf 11208351879)) (node (lf 3288703017) (lf 9372062976718496792620) (lf 3288703017) (lf 3288703017)) (node (lf 7583965201) (lf 1125991177113255974) (lf 7583965201) (lf 7583965201)) (node (lf 1675407238955171892) (lf 9076536752677232869390) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 7674638256168252850316) (lf 6346391609265000529936) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639145) (lf 9298239979323086733370) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415303) (lf 16778535034) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727731871803) (lf 11006148630) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1286173) (lf 9372062965723380514840) (lf 1286173) (lf 1286173)) (node (lf 499761) (lf 141298384551944) (lf 499761) (lf 499761)) (node (lf 14832853197) (lf 409608) (lf 14832853197) (lf 14832853197)) (node (lf 3383707) (lf 945840589646479386) (lf 3383707) (lf 3383707))) (node (node (lf 127005338427527) (lf 8043564129339985739806) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259970569) (lf 108862456250390) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577798375) (lf 91268860657676) (lf 16577798375) (lf 16577798375)) (node (lf 3424565) (lf 9224317882944665042980) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1155085) (lf 3309943) (lf 9224480030123436720196) (lf 1155085)) (node (lf 32439284441139) (lf 9150485879449511854132) (lf 32439284441139) (lf 32439284441139)) (node (lf 185823505596499) (lf 891820489163980868) (lf 185823505596499) (lf 185823505596499)) (node (lf 66528440148023) (lf 1098956382189010958) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12147990661) (lf 8043681215233716191248) (lf 12147990661) (lf 12147990661)) (node (lf 11585104751533025091634) (lf 9372081006510169096264) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 5973385241) (lf 78066802081800) (lf 5973385241) (lf 5973385241)) (node (lf 1144052860663513274) (lf 135247849472022) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 34636696870927) (lf 9371657643955939688476) (lf 34636696870927) (lf 34636696870927)) (node (lf 1450145) (lf 725157614727577612) (lf 1450145) (lf 1450145)) (node (lf 6375989279) (lf 1099005860212703240) (lf 6375989279) (lf 6375989279)) (node (lf 3522833) (lf 9002902905366661087258) (lf 3522833) (lf 3522833))) (node (node (lf 57727112224777) (lf 9297996769550045495326) (lf 57727112224777) (lf 57727112224777)) (node (lf 1044953874766045380) (lf 88521021210650) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 132506789404841) (lf 7748524300655548481548) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195205) (lf 7748515307749944885286) (lf 3195205) (lf 3195205)))) (node (node (node (lf 918828892453732493) (lf 3416479) (lf 9003056058540317540434) (lf 918828892453732493)) (node (lf 12685058213) (lf 8043708257722201391158) (lf 12685058213) (lf 12685058213)) (node (lf 12544200349672429731908) (lf 1044943976006484038) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204310323383) (lf 8560235084195285319694) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1252047979033067543) (lf 7526974227183351070744) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8389107757) (lf 9372062998708729348180) (lf 8389107757) (lf 8389107757)) (node (lf 51133398278171) (lf 108856348950536) (lf 51133398278171) (lf 51133398278171)) (node (lf 115457138711704186634616894) (lf 1126015363751493654) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319071) (lf 7527109337371195686940) (lf 1319071) (lf 1319071)) (node (lf 117111747289221) (lf 1098966829160628236) (lf 117111747289221) (lf 117111747289221)) (node (lf 1056849) (lf 78074720927756) (lf 1056849) (lf 1056849)) (node (lf 3391773) (lf 9224470999834437779482) (lf 3391773) (lf 3391773))) (node (node (lf 1523884) (lf 9298140884738121613342) (lf 1523884) (lf 1523884)) (node (lf 1679437) (lf 747687708901818404) (lf 1679437) (lf 1679437)) (node (lf 16980517069) (lf 9224479999337111142412) (lf 16980517069) (lf 16980517069)) (node (lf 3244363) (lf 135251071254566) (lf 3244363) (lf 3244363)))) (node (node (node (lf 113811198713999) (lf 918828887084204067) (lf 113811198713999) (lf 113811198713999)) (node (lf 135802102669479) (lf 9372062982216054931510) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406084) (lf 17248698450) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 113643749955257345633878072) (lf 747682203089190934) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 50031738707979) (lf 7527046284777389129752) (lf 50031738707979) (lf 50031738707979)) (node (lf 4228243487) (lf 9372081032898448162936) (lf 4228243487) (lf 4228243487)) (node (lf 999920078253867162) (lf 747687700647411720) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162371) (lf 8560027925209495666714) (lf 3162371) (lf 3162371))) (node (node (lf 1026919682631073957) (lf 9150566931048665137180) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 127008023060679) (lf 945844441963970574) (lf 127008023060679) (lf 127008023060679)) (node (lf 9445732885817342951584) (lf 693631311784656908) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3309863) (lf 1125990074983792676) (lf 3309863) (lf 3309863))) (node (node (lf 1433647) (lf 9297996775047603634216) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 1125990077601628196) (lf 5302181903) (lf 5302181903)) (node (lf 16175145137) (lf 7231817309306648477710) (lf 16175145137) (lf 16175145137)) (node (lf 3375457) (lf 1107994367903711282) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 17314365450) (lf 3514795) (lf 1126015363751493682) (lf 17314365450)) (node (lf 11879702695) (lf 8855364989270316662824) (lf 11879702695) (lf 11879702695)) (node (lf 999913480378695822) (lf 1157532867514368038) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16846348531) (lf 9002704740385986658318) (lf 16846348531) (lf 16846348531))) (node (node (lf 927828394321764486) (lf 1144046255204073507) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1107989974287311014) (lf 9371846811632964010042) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 52232641470535) (lf 1157560358258262098) (lf 52232641470535) (lf 52232641470535)) (node (lf 136905641238713) (lf 1044919782924828694) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 102815008792731) (lf 7600878297068635340824) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325087) (lf 137449759055994) (lf 12819325087) (lf 12819325087)) (node (lf 6241869909) (lf 1125990074983677960) (lf 6241869909) (lf 6241869909)) (node (lf 3252619) (lf 747682203894595610) (lf 3252619) (lf 3252619))) (node (node (lf 30239724216359) (lf 9372080982320913285148) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575865450695) (lf 1107974028549603342) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16242229476) (lf 9224065668171392303116) (lf 16242229476) (lf 16242229476)) (node (lf 3506477) (lf 9076680879959936892964) (lf 3506477) (lf 3506477)))) (node (node (node (lf 40134926016521) (lf 3441009) (lf 115461874925636) (lf 40134926016521)) (node (lf 7583703057) (lf 9371846805035894243374) (lf 7583703057) (lf 7583703057)) (node (lf 14027432137) (lf 141301337702450) (lf 14027432137) (lf 14027432137)) (node (lf 136905641074869) (lf 7748380186566983991310) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 14161240211) (lf 8043492064049366286352) (lf 14161240211) (lf 14161240211)) (node (lf 16711622837) (lf 9371864833728054919240) (lf 16711622837) (lf 16711622837)) (node (lf 999917878962176198) (lf 693631310173929480) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 13946306041455445885018) (lf 945847186716147734) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 10478164998020239958042) (lf 6715326497336932417564) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1564857) (lf 141300532297736) (lf 1564857) (lf 1564857)) (node (lf 14832803997) (lf 13153894408) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 1125984577425653786) (lf 3178765) (lf 3178765))) (node (node (lf 1035927981531652230) (lf 7600878300367170224158) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125765) (lf 141302814277654) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 891789696731332620) (lf 15503777959) (lf 15503777959)) (node (lf 3506491) (lf 135250937036836) (lf 3506491) (lf 3506491)))) (node (node (node (lf 42334217805837) (lf 3449251) (lf 127556637229126) (lf 42334217805837)) (node (lf 1482805) (lf 9371900851529957670964) (lf 1482805) (lf 1482805)) (node (lf 1089990970954121427) (lf 13154656324) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204444672243) (lf 8560172033800502018062) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 954848893111255172) (lf 9371900831738748370960) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 16845889723) (lf 8043744299713359953998) (lf 16845889723) (lf 16845889723)) (node (lf 14564384969) (lf 882783596853706760) (lf 14564384969) (lf 14564384969)) (node (lf 68727732084797) (lf 13153894422) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 86441664369572614550798350) (lf 8043555121041219354652) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 46734412161093) (lf 1157515273583230988) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038159) (lf 16778215432) (lf 14967038159) (lf 14967038159)) (node (lf 3375385) (lf 9002956948562189631514) (lf 3375385) (lf 3375385))) (node (node (lf 128104984289447) (lf 9371846796239801221150) (lf 128104984289447) (lf 128104984289447)) (node (lf 6107537419) (lf 945844442769276954) (lf 6107537419) (lf 6107537419)) (node (lf 136905372803241) (lf 115458116829196) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162439) (lf 9002902911963730853926) (lf 3162439) (lf 3162439)))) (node (node (node (lf 43432789811215) (lf 3359103) (lf 134155988795496) (lf 43432789811215)) (node (lf 65424767508531) (lf 8043744286519220420662) (lf 65424767508531) (lf 65424767508531)) (node (lf 134705007206611) (lf 1098987171535028294) (lf 134705007206611) (lf 134705007206611)) (node (lf 9372063017957968232630) (lf 127552879132686) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 10330573028833030774792) (lf 6715326495137909162008) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 16980091067) (lf 9372026971011221946454) (lf 16980091067) (lf 16980091067)) (node (lf 8255135827) (lf 738675003700232200) (lf 8255135827) (lf 8255135827)) (node (lf 1153061709118423230) (lf 16375513110) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 319523) (lf 9150422815860589019164) (lf 319523) (lf 319523)) (node (lf 1026937276964839556) (lf 88520215674894) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2105567) (lf 738667307118805004) (lf 2105567) (lf 2105567)) (node (lf 3359007) (lf 8560036937906308562980) (lf 3359007) (lf 3359007))) (node (node (lf 1351112876781576204) (lf 7600842277067709333544) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 14027432133) (lf 945846092506480676) (lf 14027432133) (lf 14027432133)) (node (lf 15369609389) (lf 882783596853772302) (lf 15369609389) (lf 15369609389)) (node (lf 3195219) (lf 891820483057057842) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 9798992004) (lf 3228003) (lf 1126027458379579442) (lf 9798992004)) (node (lf 12819226767) (lf 9372026945722454507560) (lf 12819226767) (lf 12819226767)) (node (lf 5436465225) (lf 1157552658723962918) (lf 5436465225) (lf 5436465225)) (node (lf 2007157) (lf 738668407570071566) (lf 2007157) (lf 2007157))) (node (node (lf 9346855575561) (lf 7895891089861657165840) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825639465) (lf 8043744288718243676218) (lf 3825639465) (lf 3825639465)) (node (lf 65426781003799) (lf 1099005861085216872) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445854496202495295672) (lf 1125984577425457174) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 102815008776339) (lf 7527172385566955733016) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819226783) (lf 78073982730248) (lf 12819226783) (lf 12819226783)) (node (lf 6241820749) (lf 11140382728) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 8560036932408750424090) (lf 3326211) (lf 3326211))) (node (node (lf 1324087980348203042) (lf 7895963155152276619294) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1035945575865442438) (lf 141298250317846) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15638241445) (lf 7305649320498383061004) (lf 15638241445) (lf 15638241445)) (node (lf 3162419) (lf 108862657576996) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1188989886728962057) (lf 3539313) (lf 9076843027138708570180) (lf 1188989886728962057)) (node (lf 16174686383) (lf 9150566940944269787182) (lf 16174686383) (lf 16174686383)) (node (lf 14027399313) (lf 2105394) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040563618382004) (lf 9076545759876487626766) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14295670931) (lf 7895963147455695224848) (lf 14295670931) (lf 14295670931)) (node (lf 1531963) (lf 9371900862525073948744) (lf 1531963) (lf 1531963)) (node (lf 1108007568553951430) (lf 891789696731021320) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 13946306040904549089338) (lf 1125991174495322134) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 12684861581) (lf 7600770212876601507868) (lf 12684861581) (lf 12684861581)) (node (lf 1548473) (lf 141302814277640) (lf 1548473) (lf 1548473)) (node (lf 6376087639) (lf 1098987168514752520) (lf 6376087639) (lf 6376087639)) (node (lf 3244303) (lf 107762474844186) (lf 3244303) (lf 3244303))) (node (node (lf 22542605918217) (lf 7527109338470707314718) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 141303619682326) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642281) (lf 1098955282677383180) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408193) (lf 9224480012531250675748) (lf 3408193) (lf 3408193)))) (node (node (node (lf 95118293082253) (lf 3219847) (lf 134153707094086) (lf 95118293082253)) (node (lf 64325255864357) (lf 8043618185729653817398) (lf 64325255864357) (lf 64325255864357)) (node (lf 1089990970954113170) (lf 1157559257807093828) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 140204444672215) (lf 9224254820455253835790) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 954862087519273092) (lf 9372026932528314974224) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 4094124077) (lf 9150666037728258162766) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 9529573384) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025499227422780) (lf 1044943972181000214) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 8191210140627843104910) (lf 6862999529118679597084) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 178126521434181) (lf 891801246301208588) (lf 178126521434181) (lf 178126521434181)) (node (lf 14966972575) (lf 5682236762817187397644) (lf 14966972575) (lf 14966972575)) (node (lf 3490073) (lf 9003056027753991962650) (lf 3490073) (lf 3490073))) (node (node (lf 1044931881915957412) (lf 8855364983772758523934) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7181295627) (lf 10805788698) (lf 7181295627) (lf 7181295627)) (node (lf 9150666052579048063144) (lf 9003056020057410568204) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342663) (lf 9002956955159259398182) (lf 3342663) (lf 3342663)))) (node (node (node (lf 43433863536651) (lf 702640709056036880) (lf 9224471042715391262824) (lf 43433863536651)) (node (lf 65425170161715) (lf 9371909859828724056118) (lf 65425170161715) (lf 65425170161715)) (node (lf 16443416787) (lf 1126008769299300422) (lf 16443416787) (lf 16443416787)) (node (lf 2039929) (lf 134149948997646) (lf 2039929) (lf 2039929))) (node (node (lf 32437673631771) (lf 7600770210677578252312) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341815) (lf 9298239996915272777818) (lf 4228341815) (lf 4228341815)) (node (lf 138003542139091) (lf 891797393312530440) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056893) (lf 1126034055449444374) (lf 1056893) (lf 1056893))) (node (node (lf 10773132750418941878306) (lf 9371846795140289593372) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1468220762757857351) (lf 1157515273717448718) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105565) (lf 945832893064855564) (lf 2105565) (lf 2105565)) (node (lf 3195173) (lf 9224119724561060380708) (lf 3195173) (lf 3195173))) (node (node (lf 12684992677) (lf 7379517376979811090472) (lf 12684992677) (lf 12684992677)) (node (lf 121509793800333) (lf 11006148641) (lf 121509793800333) (lf 121509793800333)) (node (lf 131956697825452) (lf 9529638926) (lf 131956697825452) (lf 131956697825452)) (node (lf 3342675) (lf 1098986069003108402) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1351813) (lf 3178857) (lf 1108019656671526962) (lf 1351813)) (node (lf 3288719401) (lf 7896107278036934131756) (lf 3288719401) (lf 3288719401)) (node (lf 5436448785) (lf 1157559255793827878) (lf 5436448785) (lf 5436448785)) (node (lf 68727329169461) (lf 8560027918612425900046) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907429036952849072140) (lf 6862891436130552741904) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8120639529) (lf 9150566947541339553850) (lf 8120639529) (lf 8120639529)) (node (lf 65426780905495) (lf 17248977012) (lf 65426780905495) (lf 65426780905495)) (node (lf 69827377979451) (lf 891802890870751254) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 981886983952629915) (lf 9371873814539030609944) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 516153) (lf 88521021014024) (lf 516153) (lf 516153)) (node (lf 6241755165) (lf 108856349179912) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 9224119719063502241818) (lf 3482023) (lf 3482023))) (node (node (lf 127004935774343) (lf 8043555122140730982430) (lf 127004935774343) (lf 127004935774343)) (node (lf 40136939708425) (lf 17247387670) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 9076536751577721241612) (lf 16443547845) (lf 16443547845)) (node (lf 3309875) (lf 8560235096289913225252) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1812062219) (lf 3211639) (lf 137452107808836) (lf 1812062219)) (node (lf 11879653521) (lf 9372080992216517935150) (lf 11879653521) (lf 11879653521)) (node (lf 1522266157846528083) (lf 141303753916466) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2023543) (lf 945833992576712718) (lf 2023543) (lf 2023543))) (node (node (lf 12147957893) (lf 9371765723749927010320) (lf 12147957893) (lf 12147957893)) (node (lf 67624193450035) (lf 9372026963314640552008) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973401625) (lf 1098955282677071880) (lf 5973401625) (lf 5973401625)) (node (lf 140204578660539) (lf 127550328553494) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 17044242358287) (lf 8855148809891132719132) (lf 17044242358287) (lf 17044242358287)) (node (lf 1515697) (lf 141303619682312) (lf 1515697) (lf 1515697)) (node (lf 6376054863) (lf 1108000964973576200) (lf 6376054863) (lf 6376054863)) (node (lf 3440913) (lf 7748524308352129875994) (lf 3440913) (lf 3440913))) (node (node (lf 31338833174537) (lf 8043618172535514284062) (lf 31338833174537) (lf 31338833174537)) (node (lf 1044949476249747652) (lf 1157515274522755098) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1621357445551554600) (lf 8560172032700990390284) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3522881) (lf 11140481062) (lf 3522881) (lf 3522881)))) (node (node (node (lf 774704907479523460) (lf 3342715) (lf 9224471024023693590598) (lf 774704907479523460)) (node (lf 12416622757) (lf 9150485880549023481910) (lf 12416622757) (lf 12416622757)) (node (lf 64327135158341) (lf 945864784204152902) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775308983) (lf 9002902898769591320590) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47832447049751) (lf 6198808653873847435288) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 9371909876321398472788) (lf 4094074909) (lf 4094074909)) (node (lf 16711884953) (lf 84664140349448) (lf 16711884953) (lf 16711884953)) (node (lf 9445872513900345000124) (lf 14093533206) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270365) (lf 8043600157037493141532) (lf 270365) (lf 270365)) (node (lf 112713432342661) (lf 1157552656979132428) (lf 112713432342661) (lf 112713432342661)) (node (lf 761945) (lf 7305550241306580729868) (lf 761945) (lf 761945)) (node (lf 3277083) (lf 135250265948186) (lf 3277083) (lf 3277083))) (node (node (lf 12550791341) (lf 8043744273325080887326) (lf 12550791341) (lf 12550791341)) (node (lf 1486246156383649802) (lf 1107974029354909722) (lf 1486246156383649802) (lf 1486246156383649802)) (node (lf 9150666052578913616040) (lf 137448349712396) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3490121) (lf 9003056034351061729318) (lf 3490121) (lf 3490121)))) (node (node (node (lf 87420906365063) (lf 963849490866135056) (lf 137455463252086) (lf 87420906365063)) (node (lf 65425170161703) (lf 9150666024534118629430) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832804037) (lf 14093533217) (lf 14832804037) (lf 14832804037)) (node (lf 113643749955258445950943288) (lf 9224470993237368012814) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 32437673615371) (lf 7379454317788934766616) (lf 32437673615371) (lf 32437673615371)) (node (lf 4228309039) (lf 9372081016405773746266) (lf 4228309039) (lf 4228309039)) (node (lf 138003676356763) (lf 1098962979258581000) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105597) (lf 7231862351899992031258) (lf 2105597) (lf 2105597))) (node (node (lf 99517413531813) (lf 9371900838335818137628) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393167559) (lf 1157532865903755278) (lf 118211393167559) (lf 118211393167559)) (node (lf 1777825) (lf 1125976880844029964) (lf 1777825) (lf 1777825)) (node (lf 3162407) (lf 1044925280483164196) (lf 3162407) (lf 3162407))) (node (node (lf 1548461) (lf 9150404808059149271080) (lf 1548461) (lf 1548461)) (node (lf 5436465223) (lf 1157559255659610148) (lf 5436465223) (lf 5436465223)) (node (lf 13577380161131920359472) (lf 6051225688587089690638) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3359063) (lf 1044943972181000242) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 13355835527) (lf 3342697) (lf 108864805060676) (lf 13355835527)) (node (lf 3288702993) (lf 7600878309163263246382) (lf 3288702993) (lf 3288702993)) (node (lf 14027448525) (lf 107762944606258) (lf 14027448525) (lf 14027448525)) (node (lf 139104664576181) (lf 9224110705267177717774) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 936845490254913678) (lf 6715326490739862650896) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 12416639129) (lf 9372026955618059157562) (lf 12416639129) (lf 12416639129)) (node (lf 122609976631495) (lf 17249026170) (lf 122609976631495) (lf 122609976631495)) (node (lf 69827243630683) (lf 1107975676205760534) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 33537051025421) (lf 9372080980121890029592) (lf 33537051025421) (lf 33537051025421)) (node (lf 466993) (lf 10804936712) (lf 466993) (lf 466993)) (node (lf 16980353243) (lf 134148203626504) (lf 16980353243) (lf 16980353243)) (node (lf 3178761) (lf 1044919782925025306) (lf 3178761) (lf 3178761))) (node (node (lf 819750800968704134) (lf 7896017198347805163550) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 99135754527527676485877828) (lf 141300532297750) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 9002758782482003574796) (lf 15638257863) (lf 15638257863)) (node (lf 3473717) (lf 127554355527716) (lf 3473717) (lf 3473717)))) (node (node (node (lf 15944059559947) (lf 3342711) (lf 115462009143366) (lf 15944059559947)) (node (lf 11289668611578937106466) (lf 9371846808334429126708) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 120410953392339) (lf 1157533969039278148) (lf 120410953392339) (lf 120410953392339)) (node (lf 69826975031351) (lf 1107963581577969678) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14295474309) (lf 9371846788543219826704) (lf 14295474309) (lf 14295474309)) (node (lf 11585104751533025091610) (lf 9371900864724097204300) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 8120901705) (lf 693632409685573640) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663316666) (lf 137447141163030) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 52228882915343) (lf 6715371533333206204444) (lf 52228882915343) (lf 52228882915343)) (node (lf 2105521) (lf 1157503178955145228) (lf 2105521) (lf 2105521)) (node (lf 8523603999) (lf 1108013059601661960) (lf 8523603999) (lf 8523603999)) (node (lf 3211543) (lf 9076689881661633511450) (lf 3211543) (lf 3211543))) (node (node (lf 89464347826477860678582280) (lf 9371783745845017919518) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 6107553869) (lf 84671052791834) (lf 6107553869) (lf 6107553869)) (node (lf 128108608430249) (lf 108861046964236) (lf 128108608430249) (lf 128108608430249)) (node (lf 3227973) (lf 8560172046994641551398) (lf 3227973) (lf 3227973)))) (node (node (node (lf 918828892453707908) (lf 3441021) (lf 134154512400466) (lf 918828892453707908)) (node (lf 16443154597) (lf 9150512902146787754038) (lf 16443154597) (lf 16443154597)) (node (lf 12544308438262711230546) (lf 1157552660871446598) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 140204310192311) (lf 115458251046926) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1252047979033116695) (lf 7895909108658213191704) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 8389107741) (lf 9372081013107238862932) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978075) (lf 127550328324104) (lf 67626206978075) (lf 67626206978075)) (node (lf 14093889002893577273406) (lf 15570108438) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1319069) (lf 7600896313666168111132) (lf 1319069) (lf 1319069)) (node (lf 1026937276964864197) (lf 1157559254048997388) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 106390194915959185433296928) (lf 9002650696090946486284) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3440925) (lf 9224480007033692536858) (lf 3440925) (lf 3440925))) (node (node (lf 1523886) (lf 9371927861033094037534) (lf 1523886) (lf 1523886)) (node (lf 5436448837) (lf 90170758414372) (lf 5436448837) (lf 5436448837)) (node (lf 16980517037) (lf 693632409685639182) (lf 16980517037) (lf 16980517037)) (node (lf 3293515) (lf 137450094542886) (lf 3293515) (lf 3293515)))) (node (node (node (lf 96217938911367) (lf 927841584031383587) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802505322663) (lf 9372080996614564446262) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 1098993765584617505) (lf 1761367) (lf 1761367)) (node (lf 136905775554793) (lf 84665750994966) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10404224882845128286218) (lf 7527055291976643887128) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8523341871) (lf 88520082333708) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029675162) (lf 90163309215752) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 90170288537626) (lf 3187075) (lf 3187075))) (node (node (lf 1026915284316102788) (lf 9298140883638609985564) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 118210990497927) (lf 1157540562485264398) (lf 118210990497927) (lf 118210990497927)) (node (lf 23757406242) (lf 8559982881516640485388) (lf 23757406242) (lf 23757406242)) (node (lf 3326247) (lf 7305793448880598712356) (lf 3326247) (lf 3326247))) (node (node (lf 26941189316623) (lf 9371783751342576058408) (lf 26941189316623) (lf 26941189316623)) (node (lf 6375989263) (lf 1157562554194542628) (lf 6375989263) (lf 6375989263)) (node (lf 1153054011328954544) (lf 7305604285601620901902) (lf 1153054011328954544) (lf 1153054011328954544)) (node (lf 3408225) (lf 1126008766681628722) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 1106053) (lf 3539297) (lf 15570108466) (lf 1106053)) (node (lf 11879702671) (lf 9150512894450206359592) (lf 11879702671) (lf 11879702671)) (node (lf 122059751022734) (lf 891803996489564198) (lf 122059751022734) (lf 122059751022734)) (node (lf 16577880275) (lf 9076491716680959082510) (lf 16577880275) (lf 16577880275))) (node (node (lf 927837190414786694) (lf 1144052852273938467) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3825655861) (lf 8043699252721969889338) (lf 3825655861) (lf 3825655861)) (node (lf 52232641470487) (lf 1126015366369067090) (lf 52232641470487) (lf 52232641470487)) (node (lf 9445854497302812360920) (lf 10334978070) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 120407194837147) (lf 7896026202248525037592) (lf 120407194837147) (lf 120407194837147)) (node (lf 17114325179) (lf 141296639508488) (lf 17114325179) (lf 17114325179)) (node (lf 6241869901) (lf 91262820859912) (lf 6241869901) (lf 6241869901)) (node (lf 3260675) (lf 7231871359099246788634) (lf 3260675) (lf 3260675))) (node (node (lf 10846928735012546469922) (lf 6715371534432717832222) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 963883583378350214) (lf 88521021014038) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1908965) (lf 6125057699778824273932) (lf 1908965) (lf 1908965)) (node (lf 3522861) (lf 9224254832549881741348) (lf 3522861) (lf 3522861)))) (node (node (node (lf 40134926082057) (lf 3457393) (lf 9002956971651933814852) (lf 40134926082057)) (node (lf 11879702701) (lf 8855364992568851546158) (lf 11879702701) (lf 11879702701)) (node (lf 16174948557) (lf 127554154201138) (lf 16174948557) (lf 16174948557)) (node (lf 139104664330421) (lf 8560036925811680657422) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12147957907) (lf 6641584550441164013584) (lf 12147957907) (lf 12147957907)) (node (lf 12416524441) (lf 8855365006862502707272) (lf 12416524441) (lf 12416524441)) (node (lf 1108007568621101266) (lf 738667307118723080) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 13946306041455445884986) (lf 1044926379994693654) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 10478164998020239958028) (lf 6862900449926877265948) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1564849) (lf 115459526115336) (lf 1564849) (lf 1564849)) (node (lf 16980353229) (lf 1107993268392067080) (lf 16980353229) (lf 16980353229)) (node (lf 3244301) (lf 7305793443383040573466) (lf 3244301) (lf 3244301))) (node (node (lf 1384489) (lf 7896026205547059920926) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 1318934) (lf 128106595147973) (lf 128106595147973)) (node (lf 1108013067185733798) (lf 945832893065084940) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3522875) (lf 137449960325156) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9887652997286160605194) (lf 3506553) (lf 9003056051943247773766) (lf 9887652997286160605194)) (node (lf 31339638579237) (lf 9372026952319524274228) (lf 31339638579237) (lf 31339638579237)) (node (lf 981902380739747986) (lf 17248583748) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 136905775538391) (lf 107761669537806) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 954862087519273106) (lf 9150566924451595370512) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 16845856923) (lf 9150548944137946316878) (lf 16845856923) (lf 16845856923)) (node (lf 16711885015) (lf 891790796242665480) (lf 16711885015) (lf 16711885015)) (node (lf 14020102025499227619420) (lf 1098986069003108374) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 86441664369572614550765582) (lf 9297933718055750565916) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1459212463857270853) (lf 747686058225090572) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 17114587351) (lf 1108019656671526920) (lf 17114587351) (lf 17114587351)) (node (lf 3408153) (lf 9076743924857162055706) (lf 3408153) (lf 3408153))) (node (node (lf 128105521160359) (lf 7896125284738862252062) (lf 128105521160359) (lf 128105521160359)) (node (lf 7181279243) (lf 1044923634571608090) (lf 7181279243) (lf 7181279243)) (node (lf 132506789159081) (lf 9002956940865608237068) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211591) (lf 9076689888258703278118) (lf 3211591) (lf 3211591)))) (node (node (node (lf 43433863553039) (lf 3383707) (lf 135255500439656) (lf 43433863553039)) (node (lf 31339772698647) (lf 8855401025763917086774) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832804051) (lf 1157559257941311558) (lf 14832804051) (lf 14832804051)) (node (lf 9150697582724241866934) (lf 9003056021156922195982) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118759605141657) (lf 6862900447727854010392) (lf 118759605141657) (lf 118759605141657)) (node (lf 12685058221) (lf 9372062999808240975958) (lf 12685058221) (lf 12685058221)) (node (lf 6107586587) (lf 747682203089190920) (lf 6107586587) (lf 6107586587)) (node (lf 1153061708849987774) (lf 16509747222) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 417827) (lf 9297996768450533867548) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 141296773808142) (lf 1630279) (lf 1630279)) (node (lf 1826977) (lf 747674506507763724) (lf 1826977) (lf 1826977)) (node (lf 3440927) (lf 91270471270436) (lf 3440927) (lf 3440927))) (node (node (lf 1351112876580175884) (lf 7379508369780556333096) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 114912724033677) (lf 1157540563961659428) (lf 114912724033677) (lf 114912724033677)) (node (lf 16980222125) (lf 891790796242731022) (lf 16980222125) (lf 16980222125)) (node (lf 3227987) (lf 945863679390810162) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1155205) (lf 3260771) (lf 16375513138) (lf 1155205)) (node (lf 105015105872015) (lf 9372062974519473537064) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965263) (lf 11141390374) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867093) (lf 7231862345302922264590) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 44531361882121) (lf 5829873768000938803216) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825639449) (lf 9298122885732774887482) (lf 3825639449) (lf 3825639449)) (node (lf 65427317907527) (lf 1157559260223012968) (lf 65427317907527) (lf 65427317907527)) (node (lf 2056315) (lf 747687700647411734) (lf 2056315) (lf 2056315))) (node (node (lf 120409073901723) (lf 7896107267041817853976) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325167) (lf 141296773742600) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 1098969576328445960) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 91269800181786) (lf 3350935) (lf 3350935))) (node (node (lf 100617059377319) (lf 8043537107742221467678) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 91270269943830) (lf 1646665) (lf 1646665)) (node (lf 2007269) (lf 7748371178268217606156) (lf 2007269) (lf 2007269)) (node (lf 3195187) (lf 9002902910864219226148) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1006739467) (lf 3178869) (lf 9224416979728653418564) (lf 1006739467)) (node (lf 11879686313) (lf 9298140893534214635566) (lf 11879686313) (lf 11879686313)) (node (lf 16174948497) (lf 134149076582450) (lf 16174948497) (lf 16174948497)) (node (lf 9150688575524852891828) (lf 9224119712466432475150) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10537345157) (lf 6715425569931664982032) (lf 10537345157) (lf 10537345157)) (node (lf 33539064487963) (lf 9371909869724328706120) (lf 33539064487963) (lf 33539064487963)) (node (lf 5973401685) (lf 945832893064773640) (lf 5973401685) (lf 5973401685)) (node (lf 140204713140467) (lf 107756703334422) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 14832345229) (lf 7822131141761518780444) (lf 14832345229) (lf 14832345229)) (node (lf 1548465) (lf 1318920) (lf 1548465) (lf 1548465)) (node (lf 6376087631) (lf 1107994367903711240) (lf 6376087631) (lf 6376087631)) (node (lf 3293455) (lf 9002893898167406329882) (lf 3293455) (lf 3293455))) (node (node (lf 57727112241189) (lf 7600896314765679738910) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906181) (lf 135250735710230) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 1107962482066341900) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440961) (lf 882796790993535014) (lf 3440961) (lf 3440961)))) (node (node (node (lf 112710479126669) (lf 3244411) (lf 135253218738246) (lf 112710479126669)) (node (lf 64325524299813) (lf 9297996782744185028662) (lf 64325524299813) (lf 64325524299813)) (node (lf 1744981) (lf 1157560357318737988) (lf 1744981) (lf 1744981)) (node (lf 140204444672183) (lf 7748524301755060109326) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 30238650343447) (lf 9372062961325334003728) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094124061) (lf 9372026966613175435342) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 1098956382188716040) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025498824769596) (lf 13288128534) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 999903581619609742) (lf 8043591149838238384156) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 178126521466949) (lf 945844441829752844) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587295) (lf 6051171644292049518604) (lf 17114587295) (lf 17114587295)) (node (lf 3522841) (lf 9076843004048964386842) (lf 3522841) (lf 3522841))) (node (node (lf 1044936279962468516) (lf 9150512888952648220702) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7181393931) (lf 10335821850) (lf 7181393931) (lf 7181393931)) (node (lf 8855486620552901755048) (lf 9076842996352382992396) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408201) (lf 9076743931454231822374) (lf 3408201) (lf 3408201)))) (node (node (node (lf 43433863667727) (lf 711647908310794256) (lf 9224480049914646020200) (lf 43433863667727)) (node (lf 30239992635415) (lf 9150566945342316298294) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771141) (lf 1126008767151816774) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440393833) (lf 135249460641806) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 50029859676187) (lf 7895918115857467949080) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341807) (lf 9372026973210245202010) (lf 4228341807) (lf 4228341807)) (node (lf 121510733439131) (lf 945840589646282760) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056889) (lf 1126035154961088534) (lf 1056889) (lf 1056889))) (node (node (lf 1315075283132653602) (lf 8043699236229295472668) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 179225630408775) (lf 747686058359308302) (lf 179225630408775) (lf 179225630408775)) (node (lf 1810593) (lf 9395421196) (lf 1810593) (lf 1810593)) (node (lf 3260709) (lf 882795691481907236) (lf 3260709) (lf 3260709))) (node (node (lf 11611185293) (lf 7600878305864728363048) (lf 11611185293) (lf 11611185293)) (node (lf 13758931085) (lf 11006910500) (lf 13758931085) (lf 13758931085)) (node (lf 138554572898476) (lf 1098956382188781582) (lf 138554572898476) (lf 138554572898476)) (node (lf 3391829) (lf 1107993268392067122) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1613957) (lf 3211625) (lf 1126035154961088562) (lf 1613957)) (node (lf 3288719377) (lf 9150485875051465343020) (lf 3288719377) (lf 3288719377)) (node (lf 7583965257) (lf 1107976778603741222) (lf 7583965257) (lf 7583965257)) (node (lf 1675407239156768820) (lf 90169483231246) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 82209907429036952849072136) (lf 8043483056850111528976) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 9298140900131284402234) (lf 8120639513) (lf 8120639513)) (node (lf 103367511432038939215052822) (lf 16510099574) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727732002907) (lf 945846087204503574) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 981886983818403986) (lf 9371900836136794882072) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 516145) (lf 90170758299656) (lf 516145) (lf 516145)) (node (lf 8389369885) (lf 115454224252936) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 882790193923768346) (lf 3514795) (lf 3514795))) (node (node (lf 100617059360903) (lf 6862972508620426952734) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 107762944606230) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 7305658327697637818380) (lf 16443547813) (lf 16443547813)) (node (lf 3326259) (lf 115459727441956) (lf 3326259) (lf 3326259)))) (node (node (node (lf 122891) (lf 3252619) (lf 9076897070334237114436) (lf 122891)) (node (lf 16174686377) (lf 9371765743541136310324) (lf 16174686377) (lf 16174686377)) (node (lf 185823237144659) (lf 137449758998578) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827109511255) (lf 1044913185855258638) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14295441541) (lf 8043618164838932889616) (lf 14295441541) (lf 14295441541)) (node (lf 67624193450011) (lf 9298276015816687157320) (lf 67624193450011) (lf 67624193450011)) (node (lf 5973385289) (lf 1107962482066030600) (lf 5973385289) (lf 5973385289)) (node (lf 138005018534075) (lf 409622) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 34636696870935) (lf 9150296715071022415900) (lf 34636696870935) (lf 34636696870935)) (node (lf 1515681) (lf 141303753916424) (lf 1515681) (lf 1515681)) (node (lf 8523604055) (lf 1126015363751493640) (lf 8523604055) (lf 8523604055)) (node (lf 3457297) (lf 8560181047596826542106) (lf 3457297) (lf 3457297))) (node (node (lf 57728185999399) (lf 8855274911780210950174) (lf 57728185999399) (lf 57728185999399)) (node (lf 1044953874296258756) (lf 747686059164614682) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1621361843598065704) (lf 107761535320076) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3547567) (lf 1098969576328544294) (lf 3547567) (lf 3547567)))) (node (node (node (lf 918820095555379332) (lf 3375485) (lf 9224480031222948347974) (lf 918820095555379332)) (node (lf 134702591025317) (lf 9371846809433940754486) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 945864782056669254) (lf 64327403610181) (lf 64327403610181)) (node (lf 135805995245751) (lf 9076689875064563744782) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1252030385236410391) (lf 6715317487938654404632) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8389107765) (lf 9371927890719907987540) (lf 8389107765) (lf 8389107765)) (node (lf 1794139) (lf 91262015422472) (lf 1794139) (lf 1794139)) (node (lf 2089087) (lf 1098993765584617494) (lf 2089087) (lf 2089087))) (node (node (lf 270361) (lf 9371765730346996776988) (lf 270361) (lf 270361)) (node (lf 125908377215173) (lf 10805673996) (lf 125908377215173) (lf 125908377215173)) (node (lf 761937) (lf 7748272099076415275020) (lf 761937) (lf 761937)) (node (lf 3293467) (lf 137449289236506) (lf 3293467) (lf 3293467))) (node (node (lf 12483674284) (lf 8855419026968287068190) (lf 12483674284) (lf 12483674284)) (node (lf 1486246157188956170) (lf 1157560354500165658) (lf 1486246157188956170) (lf 1486246157188956170)) (node (lf 1007723) (lf 9076897039547911536652) (lf 1007723) (lf 1007723)) (node (lf 3162443) (lf 9076843010646034153510) (lf 3162443) (lf 3162443)))) (node (node (node (lf 96216999387271) (lf 774704900767768604) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424633159703) (lf 9372026953419035902006) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443482325) (lf 14094180434) (lf 16443482325) (lf 16443482325)) (node (lf 113643749955258445950812216) (lf 9224480000436622770190) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50029859659787) (lf 7527028270378879615000) (lf 50029859659787) (lf 50029859659787)) (node (lf 4228309023) (lf 9372063014101892137072) (lf 4228309023) (lf 4228309023)) (node (lf 138003407855771) (lf 1107970178647539720) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105593) (lf 7305649328194964455450) (lf 2105593) (lf 2105593))) (node (node (lf 95119098552453) (lf 8043744272225569259548) (lf 95119098552453) (lf 95119098552453)) (node (lf 127007486189767) (lf 891801246435426318) (lf 127007486189767) (lf 127007486189767)) (node (lf 2105553) (lf 6051225687487578062860) (lf 2105553) (lf 2105553)) (node (lf 3211559) (lf 11006263332) (lf 3211559) (lf 3211559))) (node (node (lf 1417357) (lf 9371765736944066543656) (lf 1417357) (lf 1417357)) (node (lf 5436465167) (lf 1107975679092113444) (lf 5436465167) (lf 5436465167)) (node (lf 13577380161131920359472) (lf 6125012664882062114830) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 3539287) (lf 13288128562) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 13356032135) (lf 3285391) (lf 9076689904751377694788) (lf 13356032135)) (node (lf 7583703085) (lf 7896026214343152943150) (lf 7583703085) (lf 7583703085)) (node (lf 14027448521) (lf 108862456250418) (lf 14027448521) (lf 14027448521)) (node (lf 134706483601589) (lf 747675606824828942) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 936845490254913676) (lf 6862900443329807499280) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16711622839) (lf 9298276008120105762874) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164807) (lf 1157562559563251828) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827243630651) (lf 1125990074983677974) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 51129237069837) (lf 6198817663272125448220) (lf 51129237069837) (lf 51129237069837)) (node (lf 1056825) (lf 107762944606216) (lf 1056825) (lf 1056825)) (node (lf 14832853149) (lf 137447141163016) (lf 14832853149) (lf 14832853149)) (node (lf 3211529) (lf 10335174682) (lf 3211529) (lf 3211529))) (node (node (lf 1035927981531660455) (lf 8043591150937750011934) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 99135754527527676485877768) (lf 115459526115350) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638257831) (lf 9076545758776975998988) (lf 15638257831) (lf 15638257831)) (node (lf 3359031) (lf 9003056033251550101540) (lf 3359031) (lf 3359031)))) (node (node (node (lf 24740957921293) (lf 3375481) (lf 9002956972751445442630) (lf 24740957921293)) (node (lf 1378131176279400482) (lf 9371864822732938641460) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 133605092925651) (lf 945863684692525124) (lf 133605092925651) (lf 133605092925651)) (node (lf 1684415537923154006) (lf 1125977980355887118) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 14295670941) (lf 8855364976076177129488) (lf 14295670941) (lf 14295670941)) (node (lf 12685107355) (lf 9372026965513663807564) (lf 12685107355) (lf 12685107355)) (node (lf 5973286937) (lf 738668406630367240) (lf 5973286937) (lf 5973286937)) (node (lf 1135045111048782010) (lf 891820483057057814) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 52231030431771) (lf 6862945485923151052828) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105505) (lf 88520081457164) (lf 2105505) (lf 2105505)) (node (lf 14967070935) (lf 1126027458379579400) (lf 14967070935) (lf 14967070935)) (node (lf 3277079) (lf 9224263834251578359834) (lf 3277079) (lf 3277079))) (node (node (lf 97318121824421) (lf 7600959365160463040542) (lf 97318121824421) (lf 97318121824421)) (node (lf 7181295693) (lf 141297579343898) (lf 7181295693) (lf 7181295693)) (node (lf 136904835899561) (lf 9002902897670079692812) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260741) (lf 107763280150566) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1171471) (lf 3473789) (lf 135254024044626) (lf 1171471)) (node (lf 1098981675520925860) (lf 9298086854736732602422) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 12544308438262711230532) (lf 13288874054) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 135805189939383) (lf 9002956941965119864846) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1253401) (lf 8043483061248158040088) (lf 1253401) (lf 1253401)) (node (lf 12685107381) (lf 9298140915524447191126) (lf 12685107381) (lf 12685107381)) (node (lf 6376087635) (lf 180232) (lf 6376087635) (lf 6376087635)) (node (lf 14093889002893308837950) (lf 1099005860212703254) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1319065) (lf 7822257242551085383708) (lf 1319065) (lf 1319065)) (node (lf 954875284611965060) (lf 1107974028415385612) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1827037) (lf 9076437672385918910476) (lf 1827037) (lf 1827037)) (node (lf 3473693) (lf 7231871364596804927524) (lf 3473693) (lf 3473693))) (node (node (lf 1417261) (lf 9372026940224896368670) (lf 1417261) (lf 1417261)) (node (lf 6241755205) (lf 141298250432548) (lf 6241755205) (lf 6241755205)) (node (lf 16174915757) (lf 738668406630432782) (lf 16174915757) (lf 16174915757)) (node (lf 3342667) (lf 9076897053841562697766) (lf 3342667) (lf 3342667)))) (node (node (node (lf 113810124955783) (lf 1117002666804314147) (lf 113810124955783) (lf 113810124955783)) (node (lf 104465954168998) (lf 8043681238323460374586) (lf 104465954168998) (lf 104465954168998)) (node (lf 48934106587207) (lf 1098993766457311314) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775554745) (lf 882790193923571734) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10404368998033204142090) (lf 6715425574329711493144) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8523341855) (lf 141302814277665) (lf 8523341855) (lf 8523341855)) (node (lf 1126021967399051418) (lf 882795691481792520) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3195139) (lf 9002749782979330211866) (lf 3195139) (lf 3195139))) (node (node (lf 1026919682362613892) (lf 9371927859933582409756) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 127007083520135) (lf 1157552657113350158) (lf 127007083520135) (lf 127007083520135)) (node (lf 1892581) (lf 84671790792716) (lf 1892581) (lf 1892581)) (node (lf 3424553) (lf 7748515306650433257508) (lf 3424553) (lf 3424553))) (node (node (lf 34637770711055) (lf 7600959370658021179432) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858267791) (lf 91270270042150) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577896691) (lf 7748326143371455447054) (lf 16577896691) (lf 16577896691)) (node (lf 3440993) (lf 1044950569250865202) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 1204357) (lf 3162467) (lf 1099005860212703282) (lf 1204357)) (node (lf 12819226791) (lf 9298140890235679752232) (lf 12819226791) (lf 12819226791)) (node (lf 999913480378695822) (lf 945847192018108454) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16846315731) (lf 9224065669270903930894) (lf 16846315731) (lf 16846315731))) (node (node (lf 927837191354318991) (lf 6198790635077291409424) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825655833) (lf 8043708259921224646714) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003847) (lf 1157562557281550418) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445854497302812229816) (lf 1098962979258581014) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102814874558611) (lf 9371765728147973521432) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292335) (lf 78067540279304) (lf 12819292335) (lf 12819292335)) (node (lf 8389369947) (lf 882796790993436680) (lf 8389369947) (lf 8389369947)) (node (lf 3293443) (lf 7305658335394219212826) (lf 3293443) (lf 3293443))) (node (node (lf 1324083581899038754) (lf 6862945487022662680606) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1035941177416278150) (lf 141297579147286) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16443580645) (lf 738667308058443788) (lf 16443580645) (lf 16443580645)) (node (lf 3359023) (lf 7748524313849688014884) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1188972293469110281) (lf 3482023) (lf 127556503011396) (lf 1188972293469110281)) (node (lf 11879702697) (lf 9150512897748741242926) (lf 11879702697) (lf 11879702697)) (node (lf 14027432081) (lf 141302814277682) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040563618513108) (lf 91268994875406) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12147990675) (lf 6715371526736136437776) (lf 12147990675) (lf 12147990675)) (node (lf 16711622825) (lf 9150512912042392404040) (lf 16711622825) (lf 16711622825)) (node (lf 1108004270019068102) (lf 747674506507681800) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 13946306041455445753914) (lf 11140382742) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 10537361549) (lf 7379409283991684235292) (lf 10537361549) (lf 10537361549)) (node (lf 1564833) (lf 141301337702408) (lf 1564833) (lf 1564833)) (node (lf 14832738461) (lf 1126007667169984520) (lf 14832738461) (lf 14832738461)) (node (lf 3293453) (lf 7748515301152875118618) (lf 3293453) (lf 3293453))) (node (node (lf 26940786663461) (lf 8043600158137004769310) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035271) (lf 2105366) (lf 128107132035271) (lf 128107132035271)) (node (lf 1908841) (lf 1044912086343630860) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 9076897052742051069988) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9887797121270329483274) (lf 3539321) (lf 9076843028238220197958) (lf 9887797121270329483274)) (node (lf 33538661834789) (lf 9372062981116543303732) (lf 33538661834789) (lf 33538661834789)) (node (lf 1089988771796639890) (lf 1098986072023400516) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 136905775538359) (lf 9002893891570336563214) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 954862087250788484) (lf 9298140877041540218896) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1126004373065261210) (lf 9298122896727891165262) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564384921) (lf 945833992576417800) (lf 14564384921) (lf 14564384921)) (node (lf 14020102025499227619388) (lf 1107993268392067094) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 105014032031887) (lf 6862972507520915324956) (lf 105014032031887) (lf 105014032031887)) (node (lf 1459212463857270853) (lf 88520081686540) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038111) (lf 1126034055449444360) (lf 14967038111) (lf 14967038111)) (node (lf 3424537) (lf 9224317877447106904090) (lf 3424537) (lf 3424537))) (node (node (lf 828759099802173604) (lf 8043699237328807100446) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7181393999) (lf 1157552657918656538) (lf 7181393999) (lf 7181393999)) (node (lf 136904835670185) (lf 9076743917160580661260) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260743) (lf 9224263840848648126502) (lf 3260743) (lf 3260743)))) (node (node (node (lf 25840603750411) (lf 3473791) (lf 137454523727976) (lf 25840603750411)) (node (lf 65424767508519) (lf 9150548930943806783542) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 1107994370789785670) (lf 134704470319301) (lf 134704470319301)) (node (lf 9372063017957162926262) (lf 9076842997451894620174) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1269787) (lf 7379409281792660979736) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 9372081014206750490710) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694811) (lf 84665750994952) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105473) (lf 16778215446) (lf 2105473) (lf 2105473))) (node (node (lf 1351717) (lf 9371783744745506291740) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 725164211931660302) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810649) (lf 882782497342144524) (lf 1810649) (lf 1810649)) (node (lf 3490079) (lf 9002758795676143108132) (lf 3490079) (lf 3490079))) (node (node (lf 11879686309) (lf 8855247895680004816936) (lf 11879686309) (lf 11879686309)) (node (lf 14027432077) (lf 1044925284308811812) (lf 14027432077) (lf 14027432077)) (node (lf 138554573095116) (lf 945833992576483342) (lf 138554573095116) (lf 138554573095116)) (node (lf 3277139) (lf 1044942872669356082) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 11074117765) (lf 3309923) (lf 16509747250) (lf 11074117765)) (node (lf 855780697969049742) (lf 9372080988917983051816) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 5436465169) (lf 17248337958) (lf 5436465169) (lf 5436465169)) (node (lf 68727597867061) (lf 7305649321597894688782) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 44533509398537) (lf 6198808649475800924176) (lf 44533509398537) (lf 44533509398537)) (node (lf 8120639541) (lf 9371909862027747311674) (lf 8120639541) (lf 8120639541)) (node (lf 52232641372183) (lf 1157560359734657128) (lf 52232641372183) (lf 52232641372183)) (node (lf 69827377979499) (lf 90163309215766) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 837756402579759250) (lf 9371846792941266337816) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 17114325151) (lf 10804707336) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 1125991174495322120) (lf 6241820701) (lf 6241820701)) (node (lf 3416479) (lf 9002758790178584969242) (lf 3416479) (lf 3416479))) (node (node (lf 96218610196615) (lf 6862963501421172195358) (lf 96218610196615) (lf 96218610196615)) (node (lf 48933166964805) (lf 141298384551958) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876165) (lf 90169349013516) (lf 1876165) (lf 1876165)) (node (lf 3227955) (lf 9076689887159191650340) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1812045835) (lf 3277173) (lf 134153572876356) (lf 1812045835)) (node (lf 11879686289) (lf 9371927869829187059758) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 141303619682354) (lf 1728595) (lf 1728595)) (node (lf 9298262528114529304756) (lf 882783596854001678) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12147990681) (lf 7379517363785671557136) (lf 12147990681) (lf 12147990681)) (node (lf 67624059232307) (lf 9298140907827865796680) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973401673) (lf 1044912086343319560) (lf 5973401673) (lf 5973401673)) (node (lf 140204713140411) (lf 108856349179926) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 8117414157133615939724) (lf 7895918118056491204636) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1548449) (lf 2105352) (lf 1548449) (lf 1548449)) (node (lf 8523604059) (lf 14093533192) (lf 8523604059) (lf 8523604059)) (node (lf 3375377) (lf 9076680874462378754074) (lf 3375377) (lf 3375377))) (node (node (lf 26940786663433) (lf 7822257243650597011486) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769540) (lf 141303753916438) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 66527500509225) (lf 1125976880844259340) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473729) (lf 891803990382493734) (lf 3473729) (lf 3473729)))) (node (node (node (lf 112711552868493) (lf 3277179) (lf 137452242026566) (lf 112711552868493)) (node (lf 11363716799950966136882) (lf 7896107283534492270646) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 48933972369477) (lf 1126007669787672644) (lf 48933972369477) (lf 48933972369477)) (node (lf 136905775440087) (lf 8560181040999756775438) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 47830836387863) (lf 9372080975723843518480) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107771) (lf 9372062995410194464846) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 1107963581577674760) (lf 16711885001) (lf 16711885001)) (node (lf 16980599029) (lf 1098987168514752534) (lf 16980599029) (lf 16980599029))) (node (node (lf 1318945) (lf 6863008536317934354460) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 1157540562351046668) (lf 117111747322053) (lf 117111747322053)) (node (lf 778333) (lf 639588116256112652) (lf 778333) (lf 778333)) (node (lf 3195163) (lf 9224416956638909235226) (lf 3195163) (lf 3195163))) (node (node (lf 1044936280432255142) (lf 9371873817837565493278) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1486246157188972620) (lf 17248239642) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 9150634525732254580904) (lf 134149814779916) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3424585) (lf 9224317884044176670758) (lf 3424585) (lf 3424585)))) (node (node (node (lf 9961593105863934074890) (lf 774698303698001936) (lf 135256305746036) (lf 9961593105863934074890)) (node (lf 65424633258023) (lf 9298140897932261146678) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368581) (lf 1044950573076250706) (lf 14564368581) (lf 14564368581)) (node (lf 66528440393785) (lf 137448483930126) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 50029725442059) (lf 8043492068447412797464) (lf 50029725442059) (lf 50029725442059)) (node (lf 4228341791) (lf 9298276025712291807322) (lf 4228341791) (lf 4228341791)) (node (lf 138003676356819) (lf 1044919782924828680) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056881) (lf 6125057707475405668378) (lf 1056881) (lf 1056881))) (node (node (lf 1315079681179164706) (lf 8043708243428550230044) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 179226167279687) (lf 88520215904270) (lf 179226167279687) (lf 179226167279687)) (node (lf 1777873) (lf 1098955282677153804) (lf 1777873) (lf 1777873)) (node (lf 3309861) (lf 891802890870865956) (lf 3309861) (lf 3309861))) (node (node (lf 1417381) (lf 7896026211044618059816) (lf 1417381) (lf 1417381)) (node (lf 990906280989720716) (lf 17248321572) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 138553767592108) (lf 1107963581577740302) (lf 138553767592108) (lf 138553767592108)) (node (lf 3424597) (lf 1126007667169984562) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 13221798021) (lf 3260777) (lf 7748524331441874059332) (lf 13221798021)) (node (lf 7583703087) (lf 9372026947921477763116) (lf 7583703087) (lf 7583703087)) (node (lf 5436416017) (lf 1157560355305472038) (lf 5436416017) (lf 5436416017)) (node (lf 1675405039931916340) (lf 9002749776382260445198) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 82209907429036952849055752) (lf 6198817656675055681552) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639157) (lf 9371927876426256826426) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748167) (lf 17248993398) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732002875) (lf 1044925280483049494) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 981886983952621714) (lf 9372026936926361485336) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 499769) (lf 91270269943816) (lf 499769) (lf 499769)) (node (lf 14832853205) (lf 127550328553480) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 891797393312727066) (lf 3547567) (lf 3547567))) (node (node (lf 127005875364007) (lf 7379481342685233922078) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874309) (lf 141300398063638) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 7748380185467472363532) (lf 15369543845) (lf 15369543845)) (node (lf 3391797) (lf 9076743930354720194596) (lf 3391797) (lf 3391797)))) (node (node (node (lf 221195) (lf 3277175) (lf 9224471022924181962820) (lf 221195)) (node (lf 16174686353) (lf 8043618184630142189620) (lf 16174686353) (lf 16174686353)) (node (lf 185823505580115) (lf 141304022384690) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827109511223) (lf 9529868302) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 14295670937) (lf 7600959357463881646096) (lf 14295670937) (lf 14295670937)) (node (lf 67623924949019) (lf 9372062992111659581512) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901717) (lf 1125976880843948040) (lf 8120901717) (lf 8120901717)) (node (lf 1144052860663513306) (lf 134148203626518) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 52228882915351) (lf 9297870667660967264284) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105529) (lf 137449758998536) (lf 2105529) (lf 2105529)) (node (lf 6376054815) (lf 15570108424) (lf 6376054815) (lf 6376054815)) (node (lf 3490065) (lf 108861986488346) (lf 3490065) (lf 3490065))) (node (node (lf 57727112241161) (lf 9150422816960100646942) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874766045382) (lf 84665751052314) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 136905372803303) (lf 9076680866765797359628) (lf 136905372803303) (lf 136905372803303)) (node (lf 3178821) (lf 1107976775717503014) (lf 3178821) (lf 3178821)))) (node (node (node (lf 918828891648401540) (lf 3391869) (lf 127557442535506) (lf 918828891648401540)) (node (lf 16443187381) (lf 7896134305132256542774) (lf 16443187381) (lf 16443187381)) (node (lf 64327672045637) (lf 1157540566243360838) (lf 64327672045637) (lf 64327672045637)) (node (lf 140204310323415) (lf 9224263827654508593166) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1252047977422454807) (lf 6862891440528599253016) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094009373) (lf 9372026969911710318676) (lf 4094009373) (lf 4094009373)) (node (lf 6241869907) (lf 3355623432) (lf 6241869907) (lf 6241869907)) (node (lf 69827243728959) (lf 1108000964973576214) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 270353) (lf 7379535384781250838556) (lf 270353) (lf 270353)) (node (lf 117111478853765) (lf 17248124940) (lf 117111478853765) (lf 117111478853765)) (node (lf 1056857) (lf 8559928838321111941132) (lf 1056857) (lf 1056857)) (node (lf 3326235) (lf 9076897047244492931098) (lf 3326235) (lf 3326235))) (node (node (lf 1425580) (lf 9150566932148176764958) (lf 1425580) (lf 1425580)) (node (lf 1486246157188972554) (lf 1157562553523453978) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 16980517093) (lf 9224470992137856385036) (lf 16980517093) (lf 16980517093)) (node (lf 3195211) (lf 134151559610406) (lf 3195211) (lf 3195211)))) (node (node (node (lf 113809185431687) (lf 918820090991108124) (lf 113809185431687) (lf 113809185431687)) (node (lf 93694038668630720082395158) (lf 9298276005921082507318) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443416773) (lf 14093918290) (lf 16443416773) (lf 16443416773)) (node (lf 113643749955258445145505848) (lf 738675003700232214) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 50031738740763) (lf 7895963151853741735960) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341879) (lf 9372081028500401651824) (lf 8523341879) (lf 8523341879)) (node (lf 1126021967399051474) (lf 1125984577425457160) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2105585) (lf 7748371185964799000602) (lf 2105585) (lf 2105585))) (node (node (lf 125906229502117) (lf 8855419025868775440412) (lf 125906229502117) (lf 125906229502117)) (node (lf 113812943986823) (lf 891790800202547214) (lf 113812943986823) (lf 113812943986823)) (node (lf 1712289) (lf 6125012663782550487052) (lf 1712289) (lf 1712289)) (node (lf 3260711) (lf 1098968476816916516) (lf 3260711) (lf 3260711))) (node (node (lf 11611185293) (lf 8043618178033072422952) (lf 11611185293) (lf 11611185293)) (node (lf 6375989319) (lf 1157560355171254308) (lf 6375989319) (lf 6375989319)) (node (lf 16175145169) (lf 693632411296284686) (lf 16175145169) (lf 16175145169)) (node (lf 3318163) (lf 1098987168514752562) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 22541666230281) (lf 3375473) (lf 9224263857341322543172) (lf 22541666230281)) (node (lf 3288670225) (lf 8043618181331607306286) (lf 3288670225) (lf 3288670225)) (node (lf 16174948559) (lf 108860308766770) (lf 16174948559) (lf 16174948559)) (node (lf 139104933028053) (lf 7231871352502177021966) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1269907) (lf 7526983229984559317008) (lf 1269907) (lf 1269907)) (node (lf 12416622761) (lf 9372062984415078187066) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068487) (lf 1157562559697469558) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243499579) (lf 882796790993436694) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 10478020867438799962124) (lf 6346391615862070296604) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 96718788214909369626001440) (lf 141300398063624) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832804045) (lf 891820483057057800) (lf 14832804045) (lf 14832804045)) (node (lf 3293449) (lf 1098962979258777626) (lf 3293449) (lf 3293449))) (node (node (lf 1035923583082487942) (lf 6863008537417445982238) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 99135754527527676485861384) (lf 141301337702422) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577781959) (lf 9224119711366920847372) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 9224416962136467374116) (lf 3359035) (lf 3359035)))) (node (node (node (lf 42333143965709) (lf 3408249) (lf 9076743949046417866822) (lf 42333143965709)) (node (lf 1378133375302656034) (lf 9150512901047276126260) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 133605361361107) (lf 1044942876494856260) (lf 133605361361107) (lf 133605361361107)) (node (lf 1684412239320891446) (lf 7305793436785970806798) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 14295670917) (lf 9150512881256066826256) (lf 14295670917) (lf 14295670917)) (node (lf 16845873339) (lf 9372062994310682837068) (lf 16845873339) (lf 16845873339)) (node (lf 8120901657) (lf 747675606019325960) (lf 8120901657) (lf 8120901657)) (node (lf 1144052310303523002) (lf 945863679390810134) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 34636696838159) (lf 8043537106642709839900) (lf 34636696838159) (lf 34636696838159)) (node (lf 9445588753034933305504) (lf 725164211797442572) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070927) (lf 16375513096) (lf 14967070927) (lf 14967070927)) (node (lf 3293463) (lf 8560235090792355086362) (lf 3293463) (lf 3293463))) (node (node (lf 101716168335525) (lf 7896107270340352737310) (lf 101716168335525) (lf 101716168335525)) (node (lf 5302231051) (lf 1157532866709061658) (lf 5302231051) (lf 5302231051)) (node (lf 128108474212521) (lf 9076689873965052117004) (lf 128108474212521) (lf 128108474212521)) (node (lf 3293509) (lf 8560181054193896308774) (lf 3293509) (lf 3293509)))) (node (node (node (lf 17043571204107) (lf 3506557) (lf 137453047332946) (lf 17043571204107)) (node (lf 1499191) (lf 9150539923744552026166) (lf 1499191) (lf 1499191)) (node (lf 14564368595) (lf 13288611910) (lf 14564368595) (lf 14564368595)) (node (lf 9372063017957968363734) (lf 9076743918260092289038) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 10330573028833030774806) (lf 6198817661073102192664) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 12685107373) (lf 9371927891819419615318) (lf 12685107373) (lf 12685107373)) (node (lf 6376087579) (lf 135247849242632) (lf 6376087579) (lf 6376087579)) (node (lf 140204578889919) (lf 1108013059601661974) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1319057) (lf 8043618171436002656284) (lf 1319057) (lf 1319057)) (node (lf 1026932878649892996) (lf 1157560353560641548) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1827033) (lf 9224011624975863758860) (lf 1827033) (lf 1827033)) (node (lf 3490077) (lf 7305658340891777351716) (lf 3490077) (lf 3490077))) (node (node (lf 26941055082509) (lf 9372062969021915398174) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167947789) (lf 882795697723179044) (lf 5167947789) (lf 5167947789)) (node (lf 16980418765) (lf 747675606019391502) (lf 16980418765) (lf 16980418765)) (node (lf 3457357) (lf 9224471006431507546150) (lf 3457357) (lf 3457357)))) (node (node (node (lf 113811198828687) (lf 1144026463994478627) (lf 113811198828687) (lf 113811198828687)) (node (lf 1107989974287311014) (lf 9150485882748046737466) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 48934106587159) (lf 1157559258746617938) (lf 48934106587159) (lf 48934106587159)) (node (lf 136905775456473) (lf 891797393312530454) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10404369013426366930954) (lf 7896017195049270280216) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12819325111) (lf 141303619682337) (lf 12819325111) (lf 12819325111)) (node (lf 1126020867820241050) (lf 945846087204503560) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3219847) (lf 9076536759274302636058) (lf 3219847) (lf 3219847))) (node (node (lf 1026919682631049348) (lf 9372026939125384740892) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 118211393151111) (lf 17248141326) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990885) (lf 9002704739286475030540) (lf 1990885) (lf 1990885)) (node (lf 3391789) (lf 8560172045895129923620) (lf 3391789) (lf 3391789))) (node (node (lf 11142112670088899641358) (lf 9150485872852442087464) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 122609439662223) (lf 141298384650278) (lf 122609439662223) (lf 122609439662223)) (node (lf 16846332147) (lf 8559982882616152113166) (lf 16846332147) (lf 16846332147)) (node (lf 3473761) (lf 14093533234) (lf 3473761) (lf 3473761)))))))
set_option maxRecDepth 524288 in
private def p34317 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x160c1bc83b0a34f1bc437b8a7504421bcc2f385e923221b9c2ba833d0676210438888230bea106445991a5809e02728d1c60d096e143433c845b10c620fa8cfd19f069946861a2919f8f821dc40b85199a332467630090a4a3371dbc3dfc7f70f7d466637886f70de617a419b91990de21bd453c86f314f6183c6495199a24e28d28cbd0d703a14656421885aa3231bc437b8a750dea29e42d48a550b4e15d42b891910b1e0ee23a6c7170e9946468c886f10dee29d437a8a790b5229542d589f50de629ec37383370bd2179c8938a350c1e0b548ca8341069e298425b850d0d9a216c38887ef08b9464e2ba9192a32346448cac6f10dea29e437b8a750b5229542ba85a7232715c41dc51918dee1bcc2c685e70bd21bc453a86f514f216a452a85ab13ea169c19d8337069e4544318518f84b618a28c6c3b903a2295401289f4a31715ec3db91899092201a8c3c56b067a0cc404f812ea30b1d7c38a885f0d99460e19883290dfe0b1a87bc60721ed460601a83d2a2ff10e43f3c0030fce2074382471b90921c6a8bec0bb022143de37986f10d6e13d437f477b8ef643dc1b7517b84da430a8bcc0a3001545de2e1868aa2eb08b40b981c6928b45d416782cb128945d64a082d912c945ce37684b10a56156a8b0c42322c1451e8a38124a2e3158c203516f8652158c0a5516d820e002a8b5c53f080945a62af8404a2cf16241b15145a28a156a8b2c55b228a11728b1c59702f945861a783b0a2bf158c2b2833ea2bb180c140515b869e147c1f747ab8f560c7a8acc445088e181c27e51578b1e0d828aac09f021d265e8aa806500c6265a8aac9bd00c228828a9c18f041d45460b981d0a29f0ddc005514d813e0302331c6630b02199a8a5c717100945260c6827ca28f156c3ac88590ff52856281914683c30c7c0f087ab142721643bf447f94262854376847ea28f14ac8a3452782b6149c028812ea28f12b4218855b08b245163fd886390b21fb2400c7151002156a38cc71910c61b728a1c86510c51cee425873aa28313947cc513f90b21e5a89ec1cf003a0eda89dc31f0f2e21643d5511d803a447289cc1010fca1d4641a8750a26f16241b0513588ee0972899c5c70d152d0e5a18b41067d44c617f81daa25f2fe45fd833ea25b057488c8571067d1e664218798a257180c2c151298bfe160a893c17305ca0972892c5850b05448e1a783b8a24305640ae88dea23f0074005425384a606fc0be511d8b46068a266c4cd2231446e0ae84d101c944660ae80e4a15307bc0eb4775a1521dd288bc7d90fc944560f781d8a2270b6c889447f890a11fc2ad479f90ca1e7a36ec6e90db9444e3758515063e04943d588590eb144462f9831f104a209c3d7510f88d21122886c8591041213641a884ca21707d4029510983da014a883c8650fe544168698186901320242bd51038eee1cf640e873c813315d419e833b009e0262347c6f30de21a3c34b869d0d422bca862c60521891a3e37986f10d1e2a5c34a8aa08d1f1a6c3478a94a2031fdc3e447018e02000a87fd0af0ee543f685087508e13000c383c7090e0d43ee84a836c8e1b1c343bd50f98ef60dc487bc70d0f9543d6099810100e21d3c394c84b0e51430e0b190c3031542ee0b1826f21761fa25cdc48b1735430686087c494e71bdc37a85ad0b5e29ca879c48721e30dc4877c43921d71f14854c84b0fc51f6641a87d88dff1bcc37890a90d761adc155857f0b0217fc30186070dfd42d61a68a5f8f6e1bec37cc6f900051fa60b190b48dff0604194833704fe058c6158c791926325c13782410f1a1e4c37f870910661fa452f90eb21db122c5d350eb98f2325c37b86f50de615c42b1863f086a19b43068c8914d217241d284a094bf31e464986f50de215c42b58479188a114c21a8a5f0c6a29823b8c70d0ee143a684987e0a1af1bdc37990d6a11b000c8468170a15315ac2b190a909f1439e2d48c88a1cb183c306823f21c7433421b50e18fee1fa2406c80d0af5437e2bd8437101b203486ec81d0fcd436e0e985e8a1b3004c0bf50d783de17a286ac3a50b91434e2bd877510962022868c439048243363f487f70f2542a60c086f30de2181c35c82ab2152160c8628c2b219a433e13790b6a19b058c86181630b2216145f78c89219706b40c450c982c609bc851c57b21460902863c0110015431637a86f1066e0ca413e8660a153181c85450c38eea430637f878d048142fe2be86f70dea15d42b8859b0762174a85ec013001508ee0b1823b2177062c85cd07f0f1942de1368baea16b09bc12050b3901a15ea858c78b215f21243b450ada156428c2bd50ab849208fa854d0ab21511c8e4248722a15715f437b86f30aea15ac19e83370662028485285e903de07d412e812f07de005423480c8a10342043ec50a98afa429e37b86f30bcd429637a86f308d6189a851c80d0f2320743c850a1906a1c0284fc599192d427631c8acea1371c0c1eb47db8fee1f6a84cc70307a9425e00d800a8e071c0c3ec5095a10e1f5a3eac7d5212721243db50918dea1bc424e865ea11f000c846c76910921be2845c57b06e24226404908790961f12842cbcf09ca31e2381c7031017202c2bd50838946197a840c835101541fe4258774a0fb058c0c5507b8b42198283cc165047541de0b2823ca0eb0cec19b818d0391) (ReplayFast.packedGroup 6 0x29e37a86f1007200344c0800b014e46b452386130a59260637886f5123212e4057850d089a1b9c2b585631302030c16d809f014204148a384f915ca14ac5784aff8e261cd250ac563067a0ca40a4452d98ca1bd437880a1020a31fc5d5848915c902be37a86f102a605544c08919016202bc57f84598c26291a03eca0d0dea1bc42ba833d06760fb48e7807d02ae0274466407d8dea1bc48e78571066e01f425c9119123104162b885630142128a03ec6f50de2473c37b8af5141a00541a0850d0dce15d42b18a1522da01f48eb855a80fb28341a08015239e285422684590dea1bc42ba8563013e01f4578810513be14e48e94105813e15c419b81052232030a03ec6f50de215d42b1852d0a622b3c4ef840300fa002a22cc50d0dea1bc4373856b0ac6476457884f909fa10bc34684590d9646543f751d98dea1bc42b1833d065214c40a489dea3af10348e9c401159d45b628686f50de21b9c2b8856b0ac61fec38787ed10ae1164365842f0d1a13dc578843109462b9250ac6f50de2143437385710ac60cc416d82cf05b2260454f8a190a4e0424081916d15e2277c29880770ab628543fd8ae50e1e1fb422c842f094501de37886f50dee2bd42ba8563081a106456788cd00ee100a8e7c015089a163c1b083410a1a1b9c2ba85710c1a12dc22e87ed0fde1c3c388883f10b61b3418b86790b4e0eda87dd0fb07a5283622691d123a61bcc37b85ed14f205dc8538585141a18348e78c4aa3ab319437885710ac6028463f84a31756122455651cf8de61bdc2f681f507be2d6a506c5750ae20ebc37a86f1066e473c55b8c4b188216b43098a0d224e291a8e9ca7902ee113437b86f50de215d42b88af50c1a4744625834315660ebc2c290a6a3a3163c4835167802a459a8e7c6f50de215d42b8834106860ebc55b51cd81c629d409251cb8c8247263c68833909620ca5eec16102ca2f72382c7050005471e19b832904f946be5388399235d463e2b8857507621bdc37a86f30b0e17442e491a30b02463a8e2c6290c4e02fc88640b38166002a8e1c5af141547062d58a0081631bd437980b1015e18aa487c5750ae20ee437b86f50de2245c48c91b1121d46fe0118b2aa37b1bcc37886f515f21bdc57b85750ae20ee455c85a900422caa8ddc6f30de21bd457c86f715ee15d42b883b121b246c455c51b98c722b8a8dbc6f50de61bc457c863915cd46d637a86f30c5202f431351b386760cdc1988329225946c62d48a71188246be1c98c5aa16f1bdc37a85710aea0ec42e886f1156e2464506802514e130ce37b86f50ba21bc457a891714162acc2d780251655305e61990b7182d46b637a86f30152029c31550d98b0e1bdc37a86f3146a172405e90d8a3471bdc37a85750ae20cec19b81c7076216742e4495588ee25528d0c2c703b544d619b83312269467e1a6919b02dd44fe136839a8e7308240cf47178e2e1ce289ec01f16550da61b49089a11215ea886c0ab001543662c08628a10344343bf4c4d84a244fc3a24ac18aea15c419d833722792afe2ca825b21b12af62ba833d0676027255dc58b0dee1bd42ce81c10b952a8e403857a947b00c443fc57b21020f4a0bbca79147a090c37986f70bda0774378887f0dea2afc5608abd0aea15c42b581770c1a2aec8d190a70afa15fc2c2858f08f2467c33685a915460ebc8488c4d23422fda8cfcbe9233e31028d1c6f30dee07bc2f64177947a1bcc37b85ed0de221fc37a8abf157a468c0bb85e6947b1bcc37b85ed0de221fc37a8abf15822af451e8a790c1e07bc8d151ab813e002a8d1c6f30dee17b40ee8bf3214e16142c78c8d189616a42d59191869246368cd816c94f31bdc379858d0bcd29d63ac88590e89174e38988248ba3174c2be85d094e32c8c58f8391165518c641387d08c5718c42bf862a94d70cec530c337039d295637b86f502ee05cc2e94a358dee1bd437985870c4e16042e449558b26241e00a83629167025c3e6c7330e221d1c071443da1261f0a1cdd1910736161459586f10de629ec37a8a79073616148c8858d191a1834530860f146a163c2b880b7120e16442ba833b066e46321cdc6f10dea29e437b86f30ae215ac2b185e7087a0e6c25884b7097612fc5358a6114aa241c1a78479016e18a42fe84a4873710f437b86f30bce464437886f514f229ec37385710ad6158c459860b0c1a183c5308a3508f202dc05e8341069e241c4aa8a5502aa145416d839b0e1e1d6442b81230d96039c27c84e914e10e6e37886f714ea105437a8a79052a055437385710ac61d143e6883f01be0e6c33b84930c66129453548b3a3221bc437a8a790dee29d43798a7b0dce15d419e833b234625540a9851505b64664366831b10ae217c387871510421d7c2fa8125083200e404e88b2a3471bdc37985e70bd2464437886f514f229d437391a30cf221043888823234a22cc8d4c223083217d28d3c2d50d99468e14a828f120e02bc51a519985b6145433c86cd217f20fc4fac85910ad10f637886f514f246644fa8293085e1bdc37985e70bd2464453d86e7234629848d3843d0cf2183c51a90bf234a22cc00f80b7120d46962ba833d0676469285fc6f70dea2cac23490bf0b9510f637386f30de229ec37a8a79232210bc8cc89f50526468c53086f70bce15d42b884b1097629ac52a843d069e)) (q (ReplayFast.packedGroup 6 0x2b8c1bf879d8de21bdc379807315ed1c4e2c690a48ce31bc437a86f715ea46cc48b8295097e055401c86f315ee1b9c2b5856301be0a243a2860b0e1e1d6442b83470d9225fc346812709fa2e1c1fbc4e915d90dfe37b86f10aea0cf419d837f06f62b3404d8ab3119600840318b0c85131bc437a86f715ea46cc48b8295097e055401c86f315ee2eac06f860d0c1e1d1456b8a450e1e02f43ac834712fd088637986f10dee2bdc37a8af50c1a183c56b80b7148902fe432879c814f1b9c42b86cc80fb211403bc8030e9501ce37b86f50aea15c414483b100e616142e880a703de468a039c5710aea0a241d8807d00ee1bdc37a86f10ad60cf419d809115662adc555847901420fdc57e8c8d0c1e28ec05e80b7017e25ac48782950ce2280411080af1176027404d80392226002c039807513860be45114671851202442b8857507621bc437a8ab700fa0fdc646860f14761bdc379833b066e074410e84b78b2217a21fbc56b051201f42b886f100ee15d41d88091155611e405086f5156e1bdc379833b066e12dc0e881cf002616441fb85e70bd2469410e81f7117628ec3078b5b011617d45c043f78b221bd43788ab7096e1bdc379867116650a2637a86f10aea15c419e833b002a163c14483b706be0fb404e83f7156e233459786f50de200848d989188ce716b48df43f78aea158c200807d051215d42b883b70b1e00541b0833b067a0d7c1f6809d0ce61bdc3788c890f6e2acc45d815704460fda338c60f132e28ea1fbc6f10dee2acc20686e7192631842f8860f0ce20fdc4128a3b0e2602f43ff896b0a2a156a3dbc6f70de216a446587b7072a2cba3dbc6f70de23194591860f0042291405b89168ce71bdc3788aa9159a23042d48b2b191a00843078913016e2902144c58f0dee1bd419d8337051217242e8859d21ae071a144c58f00ee1bd43788571051219cc56c45f58032002a144c5a700ee1bdc37886e70aea15c419e833b066e0a243db817707da458404e8ad715a6230c20c82230bea208c388884112e6277c14a891493bf1b9c2b885630cee18cc25449738de215c419b84bf122b446448a47b78b1e0f64853434785b60492144c07700fa0a242d3858f0ae20d1c339d161214d0d1e23d86f70de61bc437385750ad6158c19e833b15ae47441f6809d1186055c20c82230bea2084412870f0e261d643ff834715aa0a3c27b84f90d72039c08489730a2a0b6c091428f8142111a144c5a70b1e1bdc37a86f30de21b9c2b885810b96179c2f49161234a2b5c4618419044617d441088230e1e1c4442b884105120a3c56942898de21b9c2b88563066e1edc25086330caa449c1cd8a430512183c33947b78de21b9c19b844115aa449c2838a430963183c8d3428f8de21b9c19b84b1224e290c307828f0cf10d1e283917280fb01dc37b86f50de61bc437385750ae215ac2b1833d067629e42c6807d002a11dc1f6836115ae2b64313809d076e17f42ff86011186169c25084f702ae106411185f515a62b5441285070e261ffc8b9407d8dea1bc42ba85710762463c048807d156d02468d78a7118760e54620407da31e163403b833b066e465c37885710aea0ec4555846b231e29e41ec860b0dce12dc5008c5b188231c414983470f6e1bec3f084350962121c8cc8c8f12d617f48da40778dea1bcc37885750ae2158c226807d00ee183404883b113be16343158627231e178c2fe8601043a128425b8c5b18822cac6478c710726121c55649df8ae215d41d886f70de20cec19b8b33189631941c98ab323aa42f44ef8a0103a228362c291a293bf1bdc37a81a50b561744646499782e617a223fcc2f18260cdc194847f1755260638a81550e96038a23fc27d227d024604880770c1a01f437885750ae2158c19e833b066e0ca41d8809b08fe029c2f18b33191a2e046258399096e22ec0e7818f22e205344cb45e38dee1bcc2c685e888ff15d419d833d0122026c03e857100ee283422683370bc6446423f44b78dee1bc425b85a9238512de37b86f123822aca23fc5710aea0ec400480050dee1bd4063847f0ba229548d1447f8ae215d41d886f1121e087461991b1117602bc500421d86760cdc8a840af8b5644f2048c009000a01dc306807d141a113437b86f50de215d42b8833d06760cdc198832900ba00641d8912d0186031c048809d015e45d461985d1236222ec50085ab1656007c48740af8ae215d41d886f70de61bc419d8337014e17a40e7858d0b2230cc5998c1317e646c40d58a0081230cec1948331066e44b42b8857507621bc401c8051009a029c48781cf186646c445d84190121029e37b86f3146902460ab84b70c1a1bdc3788295014e0244049802104462aca053c1570a1a1bd437385710ac61cc439987350e1e1c4438987ed10ae1d1c3ff845b0d9a038c06f842f05b20084251847e80ef01f4506850d089a1bdc37a86f115ea02bc8d989190972029c00280090186031c03b89810072014402681271432233410e8a470dea1bc437385750ac60cf48b7840313be2b3c29c80630ab6024c57f87fe948f1bdc3798337003242dc5359175146b16142f449818aea15ac1f7452d8ab611663a388430ff9029e37886f512321bdc57a844d0de615d42b8833d06760ec485b8ab7082a029c04e88cd004229c42c28a350bd2468c5998a5508b1) (ReplayFast.packedGroup 6 0x2744658177011a25fc53c91870de62bdc37a8af50ae20874522860f16662d6c0458b8100e6006c0058015014e0ee20bbc6f70de617b2046c04b0de61bc437b8af70dea2bd42ba833d06760cdc1988329013a44b44658917011a05dc01f8b050042007c5598a0b14f22d6c3078a450bda087610e80a78b7e429a046c6f10dea1bdc57a833b06520cc419b912d122e0a5425f8575067a012c04e88cb0de62bdc16d8515011a183456b822122b62acc01082d4811b02342ba804b0ad60fbc00a86f10dea1bdc57a833b06520cc419b912d122e0a5425f833d013a232c08c86f315ee1b9c599919916b6008400f85a7007a2acc5058a1722b60874065408d8aea012c2b583ef0b1e1bc437a86f715ea0cec1948331066e029c8968917052a12fc19e809d11961bcc57b82db0a2a054c37385710ac6182c4b586cd10ae1c3c3fd883f0cea18cc2528ae3091612445a78b27011a156a16ac1530a4d088602586f70de215d42b58563067a0ca4073814913ba03ac0768a9b15da13f427c86b505aa245c110871308d22d6c62583ef07be05da1bfc71106fd149e0718a750245102600a800a87ef0cdc194827d0b420a021bfc7ef08b50b5637886f70652158c053833d029227743798af70dea2bd437385710ad612fc14a80cf019a2b8c1cd843b094a13ec319865d0caa1a342c182d50c16183c23c8a450b2e44d216ac2db0a2a1b2485f8674814f1bcc37886f715ee0b6c28a81530dce029c387875910ae1b2c09180e70d1a1bdc378856b0ac613f41fb42898b22435a0f2c59706c102a60a98124814f1bc437b81530dea2bd43a291b3122e12fc14a80de80971bcc37886f715ee1bd457a80392366245c0aa84bf052a02a442c80a90de61bc437b8af70dea2bd40538a450c1e0034025800b235a2eaa054c6f30de21bdc57b86f515ea029c522860f121e27748d98917052a12fc01c86e7066e0ca4066839b050218cc33a883f0e1e1d640f2897f024e02a20f2c1550a2a0d1a054c6f10dea1bdc57a91b3122e0a5425f86e70de62bdc0538a450c1e243c4ee80cd07360cdc19482810c6619d441f870f10ae1e5c16a800d00960cc4127800b235a02a45e88ad70a1a1b2434682b70ce107865e3866d17a9029e0f286f70dea0cdc19880a703c22aec2ce891504b90786053800d066e0cc414481e104ba165c29341e18096079437b86f1014e15d40f08571076e168c0d08289121e277437a8af52366245c14a84bf02aa1bcc57b86e7066e0ca43058593050218cc2fe865f0cea189c1b98841069e2b3438881770a7210243fe837e8e2b0034293c1ed02f50a26053919303c108f60aa91cc83c346cc61940a78de21bdc19b80a7224e285c198825d02ce243c4ee91b3122e1bcc57b823d15ae143414481e10a4d08f6006804b2219029e0d282430de21bdc48789dd0dea2bd48d98917052a12fc3798af70dce0cec19b83290c16096c53c83d9132e08f4066839b050218cc2fe8675107e1c3c0e88587236a25fc28a82db014d08f637886f50dee2bd414a84bf02aa220c3798af70dce037c5c98b8b172e1d143a5919f0e1e1c540b7850d0fda21143b4845b0cea1bec21786330f1625cc11e49978de21bdc48789dd2366245c37a86f3066e0ca42c9913512d6189c2fe8281073603344b9c6f10dea1bdc57a85710ac62ebc25291b892d71bd437984670c02189a0f0c6f30de21bdc57b82d9121e27740f286f515ea46cc48b829502aa00e4373818d14620be410881e09233210c3a349158b0e172a489c00d2355243e025800d0016027c50a48cd801a002a42cc97f0a2a0d1c53a80de8eff1eb418f4671858e2a6a0f2c00d00961bc437b91b3122e079400586f70de2158c19e83370652027c4664527819a0e6a0f2c6f10dee46cc48b86f515ea149c0f2877f10b219c23dbc5890b9119c614a84bf02aa1d1406f41e58de21bdc01c86f315ee059c0f68a1705b20792293cb11171e1bdc378833b066e071c5c581ab14150dfe288855a827f002400286f70de21bd42b1833d06760cdc194801b003a05340e781c713ba166c2c5837f0b922b8c8a780cf159a018c5b2404d8012001437b86f10ac60cf4194914f00362b34586814d00c62772025c6f10dea1bdc57a91b3122e0a5425f80390de62bdc19b8331009a0c6416d82d505b225fc5228a17024e02f4293804b02ee232c20988b30042007c5598a0b158245d40b991670b7e00748d1404d8de21bd437b8af52366245c14a84bf00721bcc57b86e7067a19c42aa85150a1a14444bf8ad702ee049c05e8051009a291450b88cb0c1e086c3db916f13ba04fc33c85a71166008400f8ab31582282a459c155116522ee3a388430e6504fe0aa8841108a1c4438a87330f5a1d2c049831f027e037a3dbc6f30de21bdc57b86f515ea02f4522860f122e15c400d801922c222ec55990d900422cca338c6f10dea1bdc57a91b3122e0a5425f86e70ce2006c00c88bb0b4e243c33b86790c66182c3db8288921f1bc437a86f715ea46cc48b8295097e055401c86f315ee158c19e8337065220fc422870f0e2a1d643a5834701be25fc09388cd82922774066827d0735230e56b80bd148922ee2ba857106760cdc0e783b718651ede37b86f10ae2158c19b832909520a0c57180d1073519c637886f72366245c2b1833d065205344ee8671019e))) (q (q (ReplayFast.packedGroup 6 0x166c2e4858906ee1bcc378838900962ae420a8af909760d942d4839d0fa2209c3a48051067a15c42b18337065205344f081510e1e127459980e5166a246c33780e28e6f1bcc3788ab9067a15d42b8833b066e026c46780210e27039448d45378de61bc437a8af9097e0a54028833706522b9c06785371756037c3a188650fe61254319866d236e2e8c53d8abb05051c4630285ba8e1f2c7c0288b330de61bc42b8856b164e1bee23c845315b519c6302909082971bdc37886f30aea0cec19e809b119e052c33887370b121bd437d859d0b9615c42b18337080e1c440c6870f020a0394331838112351c3e3ac87348df71bc4379857506760cf404d870f119d052e3ac86f10de615d419e83770ae2158c19486fb076e2aec00580b102961c4a37dc6fb0de21bcc2ba833b067a026c46786f515f2012c55c85a90ebe2df4595808b16a51d7e37886f30aea0cec19e809b0ebe233a39bc6f10de615d419d833d0136233c2b883b10e6e2ae4048875f95761c3a3acc6f10de615d419d833d0136233c00a80130e6f15c42ba83b10dee1bd43388a0d0ba11bee1bb86f30de20cf42b183290df61cdc4f046fb8de61bc42ba833b067a026c467856308061bec56847379226052a387c5750ac60cec194870e8e271c4c4f0473586ee002a389c6f50de20cdc19480a1020a09f433185268e1f101c107871086ef1bcc378837715720cf42ba85710ac60cec19b83290136233c387801d01ca053448d89e100422c34030820f14651c3e02586f30de21bd457c8377157216a42ba85630e1e2df462d840307f22b42387c6f10de615d419d833d0136233c1bb86f70dea158c19485d1080e454c38843778aea158c387837708051c4637986f115a228cc0328b7e8e1f1bcc3788ad10cba233c19e8563065205344f086fb80c62dfa35ac8290d1f200c39b465d867a15d419d809a8c3b088c20c80928b771bd437885990cbd0e0637986f1066e0ca41c04539919e02bc50743818502187210ecc711746122457340b7858e0762028c5e30dea1bcc378833d0ac60ca42c68051016e189c30085fd0b761bcc37885710ac60cdc19484a1050229ec8d9821c816f01442c686f30de21bd423585390c52160c05b891b07021bd437986f10ae2158c25183f714f6198c0bb43818de61bc400e859f238e0e0430ec17714f514e623580510de61bc419e8563065217f429c85bb8036149c35a45398c3a11dc0288009000a46cc8dd80c080a3163437986f10dea0cf42b183290cba11ac8e285fd0a4e27842dd86f30dea1bc4028858d14f219748e280ad016a14e232ec051015a1bd42c686f30c4e18ac53c86f1014a14e648d8539234a233a059c09f058d029605280b28a73158c30085fd0de61bc419e83290a4e278429c85bb8016027c0a44539802a463c8de41218bfa161c2cc8582823f16ec2c1405180961bc43798a79009e233c20c822300a2260c0068039067a158c19481f70242039c489809f0cba14e43478ad1023e1ad60a689e08d1f15d42b184048a730cf42b88337003603948c784770185047e0ab80630a72024c397873510ca209c3b1875d02860c4408f41218d1e1bcc37886b515e60cf42b183290b4e04840a489e08d6b15ac2b184fd09f217fc38941218096106411181570dce142407681210ebe200c41485f28d1f012c37986f10dea2be419e856b0ac60cec19b83290cba002c05084f902922bcc4f080ed178e19ce2d581d1141d197632e867180961bcc37885750ae20cec19b81d1076e283c3398ab88cbb1bcc37886f515f2012c19e857106760cdc00e81c901ca283c057891a8a4f1bcc37886f515f215c42b18337065212941408ae7073618e40698bae8923082404443478a2a46141a341778de61bc48db817715cd02c604f90bc815b02c42ba856b14f2027c056800a80fb055414a84bf01be01f433c447f90061d7a1c2c5fd0b050b562ba857105270e2c1c2859b0771088637b86f50b36172a10ed1b715ce246c0bbc0d1175d02c6198832901620b1c2ff86f50de616348e2413f8b26160a05cc58d0b0502c62b58331067a04bc37880b9016204fc2bf858103b2077453c83d9142a01345de816503de05da026c04d12fa259c07b893882ef1bdc37a8bd7176605dc5e385cb0b9206941c683a523222efa0bbc68f00961bd437986f10af6201c37d876902da06942d5807315f21a64578404d809a26ec0768a96827f1bd4379858d0c4e15ac2ba8a7908ee0fba05cc6f30de217fc35c40b18b1a15ac2b1919d09f5029e37986f10d7502362d58293222101ce02586f50de22a7c2d589fa809b03c407589da809705dc025804d00e62d6a026c6f10dee02344bf804b014e02c48c3879d00161bc437b89170aea0cec19e804b013a232c09f8a0b1866007c02640a78dea1bcc05c80bb0c5501ce03986f10dee15d419d833d0096027446581770ad62ccc0458b81014e02b600a83ee814f1bc437b804b02ee02344bf91870016006423f40738de21bdc2ba833b067a012c04e88cb02ee15c419b8a79166601cc505801f2232245a039c04b0de21bdc53c817716b61bcc57b80a7156602b403941778de21bdc046897f0de62bdc37a8af50c1a183c46140ad8de21bdc2ba833b067a012c04e88cb011a25fc8c38b330042022c48b8b81015a425a053c6f10dee15d419d833d0096) (ReplayFast.packedGroup 6 0x1fcc403cc0f185609b45d347f38e2632223f7c18b0e0f000c3838778811b2dfc2b8856318c2023425087ed86520cdc13f86f31936303c64b8c2b18f2058c1378487073629a434987d18d224342046cc610ae2158c04681f909521f36194833704fe1cac1cd86f31936303c615840d14d21a4c861475f8af6000c383880e811b0ca419b827f0b0215d42b8856306760cc40eb81db058e028c254872b089610040868109010e2af40f681c7011a3184206cc9709262e9a046c39b0dee1bd437986e714d2295c50e8a6714ca26944a889ef081a0bec10b815105b602323a5c74b0ebe31a23a5c7590e951ede3498a768f3b07e4861479787ee128c331477b94ae18dc56247638dee1bd4570863714c91d7e5cd8c568eb3121c2498b9e8e571cac5c78c1704e22ffa3a5cc8309122eba3a4c14901111d1e23d908a8e870dc439bc0030f8a212c37e46978d2e1a740274735901a10e2389c6f70dea1c4c5398a510b56294a395cc1704de09d45c947138dee1bd44f889f30b5227aa388d0d303111c3e53289ef0b56299a37dca03140a16a44fe46778dee1bd45138a250b522882339cadd0d262b7a338c8110af519be2ba8571076d1896379839b14961a4452645bb8d3e1a6402745398aea158c2d184008a6f2f3c2748c9a8a4f058c88244bb826601c400190a10e5510b6010821b007a22ca1dac5410dc908de216823701350ece1d9856f0769124621185190af1116637785f28703085c2f8421d8c4a148436941ff8de60a8c310868681970b6c36540c58196001c06241258b1e0d8a07dc157007e144c09240e582a60b5c01e8124814b000c87e80fa81231804050846b0891014614a84bf0ab6116406f404f8de21bcc2ba833b067a014404e88cf02ae1bd457c8571066e039448d8295097e02444218747009e2ae401080e2809f1bc4379833d066e15c4072891b0122210c3a385750676014404e88cf0dea2be425f829502ae013c507801f01c5013e37886f30aea0cec19e8051013a233c02783370ae2039448d91bd0b7e15d42b583ef214d024637886f30aea0cec19e8051013a233c02791bd0b4e012c373882323510146028804f0de61bc437a8af90dce0cf42ba85710ac60cdc194800d0122244c00580a101ca0524387891b13c2055414a84bf0a4e18cc0ff8ab907620ee42d38677108a200c3a580df019a033c53d8ae7014a09f20ffc6f30de21bd457c84bf052a0554028805d00961b9c19b83290b52009433b8a0f107a211443288030f0e1d2c06f80cd14f6452413e8a330302085c17c81fe8123013c02886f30de21bdc37a833d0aea15c42b1833b066e006c00c83b101ca2ae448d80910ba2071c2c585c90b3212a41c041058c061ae2027c015020a013c005414b8ef60622027c6f10de60cf419b80510ae2039448d8019009e0ddc2d386f515f2158c194827d14f6052c0688ae7094612a42cc90c4829712fc14a81550dce037c5c98b8f0e9609bc40188450ced041602783770b121bcc37886f70dea0cf42b1833706620ca4050809f020a05244f085270b3216ec33185cb0c0645248d0404f8de61bc437a8af9009615d42b8804f0296013c37986f118b60054248821d0015124602886f30de20cf42ba857106760cdc00c8b2b076e073c0728ab9141e009448d421d8142041410e414b8b520edc55c40af82ae0a5425f87cd0129013e02586f30de21bd457c804f157216a4028801b0a72165c058804b0de61bc437a8af9157216a4028801b066e0cc419480af23060b1c60585a30412160c8ae81a2815f2f1c61380510de61bc455082b719221bfc605807d8412076a027c6f30de21bd457c804b00fa013c2d58a0f00a2006c05883370676073c028801b06ca1bcc378833d0ae2158c194814901ca278448d81510a6e02961b98490809f014400d807d0de61bc40278a0f00a2006c19b8afd0de61bc419e85710ac60ca4058814917461c4c37986f113c2014400d8365066e0ca4066853714f60dcc8a48088809f01f42cb80170de61bc437a8af900960cf42ba833b034a05f40bd80a5123602bc467809d009e431c055836280fb1bcc37886f515f2012c19d833703a2283c2d5853880a31bcc37886f515f2012c19d833702960a2403e805106ee19cc5be43778dee1bd42cd8221874a1eda028c6f30de20cf42ba833b00a2026c46740b58b3e19c2028c2210142014439a844d051201f45b58b730de61bc4442800d016a02ec5868b3b1236260c010801f007a46341a5405180a201f45c082890de61bc437a8af9066e0cc456d861104ba2922110c07d16e601445c086f30de215c42b586fb16f501f619e8571066e039403e41778b0a088203ec14b06ee12ec1d2828900a215c42b58337066205dc23c825d00f905de37986f112361bc4379857506760cf40a583770976026c4678563066e0ca40a689e100c2018c5198ad106e62b9c38880cf02ee2c4453d801f05060634507407d8de21bcc524891b097615d419d833d0136233c2d380510dea2be4373856306522b6c3088b3300fa022c5ad814d001a27840638133013e2f4225dc6f30de20cf42b8833709761c4a29cc051191a2fa437986f1066e0cc412e8c270492292225dc2890de61bc437a8af900960cf42ba833b066e026c0e8853886ef1cdc02586f30de21bd457c8ab90b522cac37a86f70296)) (q (ReplayFast.packedGroup 6 0x1a5e64d8c2b02ca0aac2ea90a286f3060c04686f50de215c42b183790c06420a331c16521a10de62b181830ae2128c6158c7902ca326c37a86f10cc6097c1bc88570b761a5c39a469589c643c21bccc9b185631e442b816521a2428c34d8695009d060e0c186ff181e15d42b18401011a1bd419b83311912326c64b8c2b0166181c2c186fb16fe1d64144858d17de324c12e866d0e1d02ce64b86f30de202cc63c86fb16fe1d6487884d506f2421216ac2d50dea1bc43bd46ff8306303c2ea85750ac6100461581650df62dfc3ac80350e8e103437f470f849228fa37fc85906e2135433946fb811a0cdc1948281031519ce84a83d68317082400c81a28307062c0c186fb1935062e0c1818b21ee326a337c2c503b518ee37f8c9a8ba3083c0eb418398c20604046870f0cde174433981810146060a2e8c68d0ae215ac2b184a109ee174431d418386520cdc13f85630afe1bdc37a85710e5612a46448447030610345278a650b52299a339c181011a19cc387d0c507ed1bee37f8677858a041637986f1020919ce0c590f7193606040c5808d0b060ca419b827f0c021bd43798c89192e324c32e86730cda1edc1cd46739856325c2ea90c88cdf1bfc64d856b0dfe158c27e818123060ca419b866784fe1cac312465da19e30aa0c5c5d103b607e4630816303021cac0c587790fee1f24194833704fe15c42b184a10dea1d2c53386f714ca439c1b7463b8e9619ca2e8c18123060b143f6419782ca065a2d6d0870f190fde04686f50de215c42b18337065209f4251866686f30b1435d43558c1244920cbc24902d5064e3fb872c8323124c1b841838aea15c41aa83ae811b023419b85a303060cec2cd8810811b0de40c18191032616740cb833b066e075c04680a30fe6002a046c5630aea023402e8379080e060c0c886f70dea0cf48b785ad0eb20fdc32e86770cde17421bcc08d0eb2023402e83290ac615d4203833d0df6318484f814d011a0ca419b859904fe017419d820f0306069437a86f1067a15d41bc82d506e21f243fb8779013618ec2e8863710f6062460746fb867629840c1466f8cde018445b85a9117919be4e585a9137918ee4e78061118117464e68061117d0b5637a86f105aa42741cd42d58c6a18ec52d418383060b542d6c59d19110b560c185a30ac615d4046805d080e0b541fb818285ab1d6416a43f78b4616743374183811a017419d8329041e060a1bec66d0c7d0b5637b86fb05aa16bc2d58aa485ab1bdc37a8acb0b5a2a9a0c1c2d50306167c64b418383060b54046805d0aea158c20387590e1e427c6444183981e0b540ed909f07ee30ac63085a502c60aac37a86f10306198c1c6847b06de201c860437994361bd43788a290c6e289a16ac1db05aa303c3198329066e09fc37a86f70ba20e342cd82ab18c230ac137837908f6232c1b743798736158c2ba808d00ba101c37a875914ae18d452d42d583b6243c607863306520cdc13f81970b02460c1bc8c891856028c223826f0e260df416a800a921f18cc2d248cb8f8a212c3c687e891030dc431f87c7106f207441b417182c205c2427c81d109d1c3e37b86f513c6289c2d58a24832f065c387859f192e43b463c47d1867a158c194814c8e1f065c2d1833b0b360cdc0e781970b3e15c42b184a5032e168c194859f0b360cdc64b8c0f191209fc615826f0e1d065e2b185810de61bc42b581970d721e5e35b82c509f1065e3cb85a10e961e5c3e881db032e15c42b185a1094215ac27b85630aea023402e84070dea1bc43398759193e1dee3bd8ac88fa31e5c2d0874b055615c42b187970b4212842ba808d00ba101c3ac86f50de61bc45648881158a2b1c64b8c2b18f2326c31b87d08f2f1e5c46541838ac615d4046805d080e1664644871303061d6437dc6f70dea1bea465c8cb0fdb158c2b884a10fda3182387c6f70dea1c3a461c1f503b11d661fc8c608e93158c2ba805d080e326c63080b30a730fe442c40b38eb23182046cb7f011a006410480b30de2160437986b9058a0cf42b183290a721d22120c165048102ce194808d0b420cdc140808d16fe08240eb80b30032002c2ce833b066e066c3f9c17503a102ce04683310652082405981da8ed315ec8c4876886af05848cf408d8b021bcc37888c3011a167c2cd8581122a2dfc00d8a6b0016243c1bc844705aa0ca419b827f0fe50b561ba835705a90de62cf8329066e09fc2cd83790fe71cac3f9490f8b3e325c2b5856309ee167c194833704fe326c6078c2b18f2058c137890e9273090c314404b8dea1bc40258af10b562822420cc79192e303c2b88563066e0ca414184a510822e9a48ac08d122a246e2b5856309fa245e05184f68c4b18942dd8916922b167c48a49178de60e6c312869314dd2456194833704fe0cc464d8c0f192e30ac0b1826f121e31e405182c7179e0adc312490f87361bd437984e314de29b4349863521a1233e37b86f300962bac3498a90811b0234465c6f10b021bcc461c6b9058a1bfc6074885802e05ea441d0f920f9216637986f1158e2b243488ac28ce71bcc37886730b762a3c3488a8c90af31e42448ba6908309d42458a62907b41fc3dc480d8baa00dc27483d68ce71bcc378867315150236406808c904705948514811851207223cbc6f50de215c42b18796901b1664535866f07ee) (q (ReplayFast.packedGroup 6 0x67a52dc7d907a9296640987b494ab113426a843694a7027c7864a51813e3c3a526c43514930e3423d8388948f166c1c34a45803a006c7114a438e0228043ec87de94831e443824a3f8c0e1124223849709dd28ee847816c946b1dc40b64a338a060d32518c29d0d0d28a6303828e944f0d248cd816c944b0aac8644a2385561fa2510c1f920f928760db81889437028423284489433181c0508469051e11241ae8497074213ba3efc38d0fbd285e2349136942b0a9c3434a05940a1122277c4eb09de15e2507c01106bd283613a82d4941742bc4d24a0988ce111c502c00706c5280e303844a9403297c1a449fd803a244a4fdc3d7222e10da4f9c32506660a024f8d10106dd278e36a864093c317fc2c385829023139440849df84e2243a4eec363089a10da4e7c01d12f9273613a80da8fab1f541a449cb87420e1a4e1c59b074a0e1a4dec01506b926960d5816c92fb166c4be49978036378a4c1c27520f925fe3f1873b01b51d9e3b3831e8f5f20dc3d747a38ece1e8a4bec3a5071125ce844836e92d70f64226836292cf1314343495189aa10e248ac5890b05243e1249076919706ac2934843871a210c1b048c187220dba45fc39506dd22f612f81a5034122de1cc8cea90f719b430b47d38fa615ea432c35f06c60e34226885986de215e875843490971c24424c79320ed210e226843490830a6414047cf8b2e1f3a41ac4270135096612c817e905f1ab42c1482d8e8e1e2a1f5c3eb06c5209e121862c904b0e4c1b747df8fbe0e1a40ec1b902d920561eb881388f60fc41c5481187ae445c3da480f886a201686690768e4b022c3808725008d200e12487ffa0ee42c40b8413f8bfe04fa3fec8090ff720cc31f47f988a610d23fbc27106f91fce3ac86fa8fdb049c02d47df87e20f4a3e9d0e108691f3e00b817e8f9b1b9c3e4d08706dd1f1621a87b7a1d20d3229cc09f0a711ed627284388f670fe41b847b18be2174c39547af8c8210e436a84d50d7d1eb60a99146885b105c216405182aa01421a3c153068d1ea637591988f4f059487247a582a6444a1c0c6ef0701032e37580ca89631bb425847978dea45da3cac29922911e2637a91328cf31bb433c412382a6048a36cc6e90db11b6e37486da8ceb1bb433a46c78dd61b1a0b6c16102d905be0b0816e82d705840b5409782ae025a049c1570125038e0aa80e281bf055406f40e182aa0382364c6eb0d911b3637586cc8d8b1bac36246cb8dd61b2a2f8c6ef0be11e1e3da87a48f0b1ed43c247618f6a1d823bec8030fa51d9e401876680071e9c001477b8f4e1e523abc7a70ead1d063d387408e431e9c39047558fee1d5239fc7f70e7d1c9e3fb87268e3f1fdc38f4763904e1f7a3acc8270f111d4e42187ce8e9f2074417474b903a1d4a392c8350e491d2642588148e3b212c38e4747909220b2396c849102515ee407857a8ab720142ad472b8ffe156a389c7fd0ab51c2e3fd855a8dfb1fe42ad431f8f620c7a37dc7af063d000e38580028dcf1bf4001414182a205020a1c151028502560ab80948dcb0594855423f82ca08fa0c4c163031106160b18184830f058c0c3414582a205121dac6f107690876379821c83cb005c0f2461d82ae1872371c6ef23511b8614f91748daf003c88446d3853e449a129c01304a502760af809c8137057c04d412f82b604ba0a6c159029905260ac81488bf71bdc2fd468b8dea1a2a34ac6f10dc91a2637a86888d0f1bd434346858dea1a1232ec6f10dc518ee37886e08be71bcc369423782be08da0ddc1bb063e1eb4421877c8b970c7c2ad914b0f6514e6093811489771ea418f440d863e1ed43d94407813e045a16ac1632195060e2438694821700cc25d40b38166042c0468605224a060a085c0b303060234085827f8c0e4492085c33706520a042b1810b0ae212a42b18575080e0b52085c6fb0216318210bc1f903b5042e2ba8563080202cc0c1808d02162dfc3ac8c9b0baa085c13f847b08820dc42c187c50b16212c5ee880884ff15d42b1840106520cdc085827f05ab2dfc3ac82d5192d085e194833704fe1cac10b439b8c02160a10bc6f3073629743488a58821715d42b184010306169c2b884a9192e326c194833704fe303c32e839b0dae017437382d50f9a10341f98763042e17cc100881f10ca1e1a059c6f30de215ac2b1810b0166180c3cb8104816702cc63044a1a10e1daa059c4a10166042a250cc6102161a340c1808d0dee1bd437986f1181e058c31d82c50d7215fc2e485cb071a06943a5872b0295042e0858c6087ef058c0a5410b8ad6158c27b84a107ee042c64d85710ac6128c2ba840716fe215c29c410b83062aec04686f50de215d42b8856306620ca4104801900fa067c16384a30cbe15fc8d184010032082437f80850216431c55e43f787ee128234bc4190ab61ffc41388252351128634b856b0ac613dc2b884a1192e1d245bf470f8b0a172234bc6fb0ad6158c27b8c9b18f2138c4204183830631821bcc2ab067b07740ec418386f2060c37a86f1011a181432f847b0de60cf42ba856306521a5c08286b7218a0aac16284d50292100437f8ba7179e00dc5bf875902660dc408087c510961d3a37fc2090032022234bc183011a0de486286050dea1bc4330825f193630ac34b807d16fe05942ea8759006a428c38185bb07ad) (ReplayFast.packedGroup 6 0x16ec2ea8c9b181e43dc0f045bb85122fbc059857506ee158c202804f041216ec0fc81610c2619c4601870d0bc5184e2dd807307320584338870d009e02cc2ba83770ac6101410485bb03f22c642f1c1ad030d16ee05a8c8886ef01cc1c6804f011a23141c340b580e60e3404686f70dea1c3a039c0b500e60ddc05940b58dee1bcc2ba856b00e616142f48adb0bcd01ce644804f011a1bdc37a86f30de215d42b585a700e602cc14480b50b76029c2f188c30c26199c1f785e70afe197c330847b20ea012c6438c5116c2114c1ef834921d210d2333c6130bc6230c03985bb014e0a242d386f70de6163c2f481dd17ba18940258c3717f62d84124803121191896144833b066e0742309c5e3118601cc2dd80a70512169c04685750ad60cec19b861307de163c2c185fd193a074402546138b4e013c04686f70dea1bcc37885e714f215fc64e866120ea012a2f1c0730b76029c1988329058e01cc04686f10dea1bdc379804f03a617a42bf85ed0aea15ac2c783ef0cc20cdc194827d032a244a2ddc0b3016a15ac2b184f70cee13e21a8d0e3047d01ce0398351085e029c0f0804f016623142b5842f0ac613e429bc015235510fe386881a80e701cc64d435180e6326c2d386f506760cdc1988351190610fc63f866d05122f9412e8c2304922c9c0e881b913d110fe02786f30de217fc2f181d30d710d461a88c930c0e1bc437986b905560234385881f0b060f642c78bef188a30ac1a487c106a71dec37243518b1a46720f0c5750ad6158c40f80a707de13e4056c2c51185012e309804a80e710fc2d3804f0aea15c405980ad00e60ee42c78353214d01ce462800a809701cc2dd804a815b10fc2d3804f0dee1bcc2ba8571015a074c2f685e906a20ee2056c68d1236002414480b30b4e013c46191870cce044c056861320ea189464b86370a6e0782309c6f70dea1bcc30985bb0d222a6454e85ab13f1184e37988cf03c216ac503869313ed078637a86f315de1a4c54940ad815a07843094667866e0ca43e882090ccd07863788113009a07845e846138dea1bc457885bb153d10fe21f8c450baa28ac305804f0dee1bd437986f1066e0cc41448a2f0cda21f455a8ab70af61a4c3df8a7f03a617b412e83d91472184c1a24a2f85121bdc3798bf702c215ec3df834907b20f7c2f681f516bd10fe059858f009e1bdc379843f0bd2074c517443f8b1e1a34027808d0dee1bcc2b585630b0617a40e98a8109ee10fc2208361000a0e22515ca830baa29bc0b0880b15461f648498a2b155e312c2c790a707b20fb41ea803116b52abe56583489457013c37b86f309aa28bc27184e903a631fc5e885ed0bd2028c1ec857f0b1e11245158c4a945f16ec37986f1145d2a0e2c6868d009e023437986f10ad6158c2f1858303a6180427b8a810b7628ba540c6f30de229f45588693155d29be1448bf2945f2a0c3488a80945b058438c4a2b889a0d12464c85706e118f6336863c900b10d41248804918f06940b648c586760ca400d801d041d207e02786f70de61bc42f685e703a615fc35c40a7809e1bdc37986f10d6e029c2bf90da900f1e4c12046ab909e1aaa3d3c0330e110266524834a809f013c04686f70de615d42b582890b0616142c7872507de17b40ee8b57188a2fbc64483df013205b43b787bf06920e64597472583ea075a38cd18b06951c2e2c88582813302cc0d28ad301311b764fa870a8d87138c21c46558d86172a306c16310150e06136882282ef00b4392409982ee3222027c0b3011a013c12f8ac5100d013e05986f70dea15ac2b18adf0c6602d430185fd18f2326c27b8c2b1926138c0b28a2b0132013c17d83810d261e9c8688ae90a6a106456b86dc87030bec31986f70de629bc575865508322b741c085350e32207a027c6f50de2013c578860f0c1a438c83b409981662b7c05a8c790c06326c271856b0ac613dc37b86f30afe17a42f386f1013246944644099816615fc37986f70bce17a456f80b518f2180c64d84e3118e30ac2ea85fd192615ac2b184f707b21bd434987a7048223143c980990fb62b641f883ce918f15ac05a85630c0613dc37991a5118d28ae37a86f30de228bc5158a2d0f4f1a4c3d34adf8afe1bcc37b85e915be07d437b86f30afe17a40ee85e7016615d42b583ef05120ddc6448c0f17de2b4c571c16d15c31dac83f818895bf02cc046833706520a045624adb83ea0fba56cc0b300361bdc379857f0bd2179c8d280848e0f1c1c0c44ad78702174c4334ad59232038a4c0c981063d2b4e0dc8b2e95a30e441a48acf887a0db2566cacd165606b458c4acd835606e46054acb8dee1bcc1ec85ed159607d45ad4acb87b20f7c625858f214d2b2614e868885cf04bc17380c6958f145c27e4ac5803a068a561c60709ea028c2244ac18e6e0db255ec01302f516b62d6907695770a5c1404ab9838229740d0817d052e0c1c1404ab397462e8419f4aad93ea1eaa555c48b08692aa622684d508912a9e12f81a0954b09bc0c44aa184ea062254dc47b152f11342234a8f89ea028c5014a8d84e20902545c7050e9603f253dc2e5044a0cfa53bcb4f169a0cfa539c66d0b6929c6137818494db114c30c4a6b84de41da534c66d0c29299e41b877694bb167452e4a65872633ba4e6c48b1399298e243836e94c3107c1c34a5d8382))))) (q (q (q (ReplayFast.packedGroup 6 0x60008c188b7700045d88bf9158a2cda000c0010baa16ea3bfc0df12321dfa51fc311062628fc05449eb8ae615942d085a309512626520824091e705640ae8989019a23ca457c15f02ba27ac480801f115d2c861cc839116412efe14d81a0977b0a7c14b81a084b30e64336834b175616d20f5c1eb04b12286273843891172284066888a91770fe43a144ab852a12fc07088bb0129129e255855f094d063614c8227031a073a33ac2950ce915362a6814c9767139c21b44c9899213041c44baf886a43a41a5421d85d208725d5c7bf10312e9e59d8a610bf52e8e1158a9f16762a625d0c5a122552e7e2448434885710ac04d4b9b824e043a183c1a1060e0a5c0254b9784a60cfa5c9c3b907112e3e1fc8ff496e711340634a3d8406074c51e41e783b2076c0f581e71647081c19f4a3d8382162c0eb81d9164628f4103829716e52d3e0f68b4e971707bc0bd4b878c061c2a5c0c58b16b716648954b4f83ae076451c8b4e96230e441a44abd88a621c243ac87503de2c4443a80b10b222d6c5b28abc96ff0c1c8984b7d861a1522248c53d09212dee1ef834896bf07bc2c885ee969f003c0f68715169e2d7c0bf4b7385ba0cfa5b5c4e3086d2d8600281d903ae05ec0bf8b5705ba2d825afc2dd16bd2d960ec81d716c30c045afc227067d2d6e43a801316af05fc14f817a96a70e641a44b4f83da003c38a829f02fd2cbe0048a03089213042544b1190ea07ac5978b1104b12a6600e8a98969b022c0144b3b885217ea59acd1716673fcc1c98fe6965f164443a4b2b8256016a593c51f0af12c8e0e0859d02f600140d04b1f803a0e2a58cc1eb03b12c460098874961b1c843e04b058836101257ec393069116f615385bd03a115262a4869495f3131c88c4af78cda2a742da4af389c62bca57ac39106950b7e0ed82df03ad1246261849095e70f5c578d11708712bbe30080b895db0fbc2f54ac9853a2b24345864701712bae162840695d307cc573c2bf03b11bc60fa86f095bf168c00e8ade95cb075c17f829910f12b7e0cf829903b60bfc55acab503b52b762a3814c95b307e40384ad38606053255ac1d710f308b416f833e90eb05940b08f7490e744c40cd486f83ce075a436c01910dd02c655a80b102b605740b28163002621d40618bfd0012027c5c88bb910d62dbc4368b1a90d7057c0ac886e8163057c0ac816502c621ac2348ab510ea2ff443980b117722e4458d886d10de2dba436c15f02b204cc045886c90e70594610816317fa15cc2b2815f003200745b78b91183a128c58d8489011621ca435c33502be056c1978339064e05844358875168621de006910a90eb057c0ad81650dae2d1a435c86b03de2ad2438cad3069921be104808090d700e42bb856d07de057c0ad886b10f221bc01f887490d7057c4358043007a21c2435c15f02b621dc020886a95af00340294ad3a1d210da566c48921e12b2e0d581871417282c3b94ac583562adc3b589a4956f05640ae908720fe0dc40c480d101a6237a55ac16502c22f6a558c015018524460af815902ba2444445806311d92abe2f485eb05d214942f94a9f883e08ac2fd4a9da202206254cc5a3070d2a0e2be85ef150317a453fc4250bf529ee06d83710e821f2a383c16304da1c1a53cc09d0452075a53ac29d14621a2c32386512249131626286888f130a9c3c445bf9426078a21fc1b70b6a10fc0c4411f8b7e047a537c00d018128fe53a80de89a7134c3454a3d8b1605e2507c3ed141d28e60eb830103b128d628c851f089104b62b3812d08ca032406182a1223128be394873b00e2204c06d4a2b838a09e40d04a199d62114c756404b809629ea503c04b143127e60258a3e89df012c2774491809612422bcc04b0af10cfe025833e93d3121c1b549bb8bf608ac4d8c1e903ad264e02581d7033e068c0f48299067d263e15581da8de71bcc4ec496581da25924bdc02d0e11246e3bd823e91b70d2c8cd816e919f07740eb48c585fa1b6a45ec4530f891c46388834c910724bc06688da90fb25b44e380eb1509207e05184f502211ff648f899301e2263a3e8c3c30ebd1da616281d8824711fc09147358e9220cc2da88bd0c7d1c460b0918a8e1f058c388414b82c6124c13a814a8e0726144f780cf11e11bde13690768deb1efc1a546f3952a03ac4bd46f1801a015a33bc72900dd18d6050910e8c1f058430786348ccf058431ac76902dd189627284368c2700dc1eb45bb8e060f3a2bac453069515c600e81a08ad742cc2b1c79120ed11060fc81d686ef090c1b4c00d024e027c064433b826207e4044433789161cd2198c03321e90ca64d8899f01a22392144c6911375078631a8368820b00741c440b58c0e160a059c2710ff9029e31986d8811b11ec21c4073801a028488f404f84de220a025c0a703c2163c059808d00e60e3402788c507120ddc2b183f1016a1bdc379856b0512189485385830bd20f641f681d3020a0ca41988be90096110427b4331816615d41bb8563080a013c0f086f70de6163c2f481dd016a08240538acd02c228d4338432986760cdc1988329225e2d840b08a3c820b163c04685830ae2158c30186070949029e0f0858f01660234039838d009e23141c485630dee1bcc37885710baa17a464d81d3014e041435c8441094907862ba80b306ee158c202804f0412) (ReplayFast.packedGroup 6 0x17744a78a85097e104c01f80a90f5a1d6c09b891901bd0b4e18b86f302be22d40ac89b30aca15dc30d8a910bba2a14209803f0da62bfc049805d00c60b4a369c15f116a0c5c379861b15221774542811b0eba03ea30dc5150dd6046c0af88b502ba24240ac89b3022615cc19a814f02b61dfc20c894f0d16324c2d386e3105220ac2e9868f081a326c14389f7105e1e243268a7d009a12f429d872a862f046c0af88b50bb617945488a85007e144c18b875d01510c5e0af88b50832088c2e985f085a71014543411b822605644d980e902be22d40ae8909062e0c6416b811b05a60b6c5088a37152a176c5488bf1003e186c4fb860b0da52fc60af88b5083205744848573012e22cc34784b9097e20a4544894f08b2169c622461b942228dc0af88b502ba242405883350672007c01089f714fa1c240b9876f03a205ac08f861b17e11b7636684130db9420e1118419222141d60ad815f112a257c089821b0446250c2ed897694971594193865c8d8b17644dc463b8226327c617860b02b2056c0ae863b009a31e40ac815b124a0bf4298815f1126235c2b9833512ca26e428386c510aa21748a185d30db218cc34485a70dc625842e18a4b1279327e617860b022615cc19a815f02b2056c0ae80f101ee2234468863b009a1a7c29782f113aa24dc16786c710aa21748a185d30db218cc34485a70dc624cc2e18c9d949624724eac15d02b631e24bbc15902b625dc07589d49173044c2b983350d121d9c0af85c30b823274596801f004a22e264ec15902b624fc075898c9527267c5494c9b803e0a4404b811b08192a4e2b983350d12057c45a815d1212170c4fb8a4b803e2cb24cfc577067219ec2fd463b8aca0c9c31d86491875253e089894f15251bce089815902b61bca4bcd0b90311253e0ac815b12f120be089815902b6292c4cf80ed129d1cd633687348bbf177c4174c998b42160a2a4c6bd0d76180c2a4408783f2021a3c3c78710c12f2e1f8909a822705640ad81131795325e302849d08952bc611185f08f63088c20c87b095ab161c33d85c893b72bc41ea428985121a6434989da85130a244d9412382460c7a462cad50e2518763a680e2827b14ec4624077827a106411185cb063e047434780770c3a04cc06f413d844604f23bfc223097e0a5416d8c97027b04f409b877e992f0b6c28a8419044612fc14a85cb026a0142649c1591366056c17e82f5009a19345254c7f80ee12f463f4c918ae60564148828d131a26743118788990715cc19a815910d2218436c86330d0e182c30f8c828c971594193864b0d29323e0ac815b05d60bc44d38c8d8c9a01324c0c29113011b260ac80eb02be228c1668573066a07fc3448a3111de27642d3860b0d9221742e986e28c9b1594193864d0d2932262b28327190f1a54638865c99071b244ec4c7f8042038a63cc6210c3e03124c0c01f043e2602638c6030d7931be311897098d3057c0ac889d044626d2632c15902b626dc076896292cb05640ad896491af05640ad815d11ae03b447249d7881a20ac2f8497992f203ac4eb48ef81d614544ec476782b2056c0ae88ef01d623720a2c0cd050e1d9c0a24c6182b2056c34f86930de526e60ac815b0d2225964b289b898b731043e5836c885300241c3838b071a11ec5d74423877210a421185ec972710745c94a8b82a605445454c578ea203f24b9c39112e5314628e812e989712bc299855a988b0a8c311868a845f08bc04e44718066000a236c46d08e215e2620c1630005204601b8810883b0e2420e838a987717f405c4c378c061afa619c8a109ce44e2617c5ff0d9e1af2615c7490ed5309e20f85fa98471f741eb4c178416081419f43eb80220faa149c55f0ac20a4a609c171181f0de411f4c0b855607625b0c59116c1300e1d1836097ff0d241de836c8f47166448a43b58bfe1b3c35e86b9061a0ed20a1c2ef05761e8c0a145cd8b360e942c485cc97f7001c02a40018ada1594000842f09f213dc0ad8159058a45525fcc7e30fd641fc5fbc77b17dd2fce87f907c96732ce40168033167d2ce659c802f16cd2fbe83e824117d307e44c74be5855608fa56bc15f02b6077456b4bdd8916198a475c15902ba23ac06889c897af121c2448bac97ab09740624bd1855645525a5c38d034a173a562c605224921de04f8bc28faf2c941ca8c6e8de343fc0b64001800200d40188b3902be056c43b45bb801a0152000c0010aca057c0ac815b0aee16ec200808701061bfc002800900aa05640ad8031006e2cfc562810e8b77000419a815f02b2056c1978339064e006c040886b03f200c401b83cf168a29dc59f80a3167a043c1558b4a879f057c37840018b7600dc5e880010aca15b45e180ad09ed00060af815b006e0564435808307e20f6426a8bd7079e1f5c83f8bd5176a207c0004bd782b2056c2ea8c99103e2f2a5eac15f02b202040fc907d030e057c0ad86d717ae09b45ea4bd7961e06ac5c44bd5963606ac5ed4bd180622d525e7c26d20f916ee00285bb02be056c018803722162cfa5e3c67b0c512b16155815f02b607e40e98053178d16ee004815b02b2043c155801909aa2b1416285bb03ae07e40188bc7967a2d145a5d17b168d16ee00d801907b2057c0ac81dd03de074c04383f1006216ec5a54ac5800a056c0af910a8b770cd419c81c70b76)) (q (ReplayFast.packedGroup 6 0x7fc0a286ad023e0edc0e781d10b461c2a0a2c15b00ee257c0ac893105de057446e8113066a053c193804d186e14ec0a282b483ff056c03b895f02b224c417781131496013429d86da827305740ad857318f21e2207dc0a701f6056c03b895f02b224c4177815f112a15cc19a814f012a1a3c09c82d3129e1a1c14681ff185e253458182c9063d0b4e0ad815f00ee225407d81591262057446e8335064e12ac06682b58502254a09cc15b02be01dc44a80fb012a1cbc8a1868f12be056449882ef02ba237408986330272253c25580cd019e04dc4a989750db2196c0264139814e056c03b895f02b224c4177814f051a0b4c18f82cb0592250c4a685e10272190c15a42d382b601dc4af811302b21bbc3748b0312ee013435685d7056b19242c1428d82ba056c03b88dd050e0a344a9894d0c9a04e2053c0fb02b601dc4af811302b224c407982ef02be225437982b50a9e1444286887d12e203ac644804d0d760b4c18e80950e5e0bd48a180a6863b05740ad88dd02be2254058802112d2280417cc34f189d0bd6075815b00ee257c37982cf0dd6056449882ef02ba23742b98335029e1cc434789f5063e1b1c14a860b0d0e253a169cc890d7605640ad811301d601dc498813317610ad637982b501d71a342b2832702b2056c08986f300ee03ac4af42b582b601dc4af82cf0dd603ec0ac893105de057446e81130ae60cd40a786cb10aa217c4309143081a0a1c14a828d12a6253c4a6864d009a14ec36c88010c6612e4637868681f7056c03b895f02b224c4177815d11ba057c44a8113029e0ce42ac855508261064207887d12ee25bc2ee85d90de6251407d86cb10c210341488295127e253c2e18c2681f7044c2b2815902b60c9c34680eb8d26039632e804c80ef044c0ac80770ece03ac07d82d301ca0c4c15a8c8f129e12fc17a86f311de032c42d891901c6044c03b80eb02b2057c451876701f60b4c0728313056a0bd447786f30196217c63f89c110ba174c176899905d6269c00f898d031a169c2e286e312ed0bd608980770ece03ac07d82d301ca05640ad82f1009a0bb44cc82eb134e057c45182cd05ea25dc17c87fd0bc2159419383178cba1a5432c912a85f3106401e81e30f06284c3478821012e116400f85a7031a263217ac5650aee0ce419385d70bf619745ad869485a7057c0ac811300ee03ac451815b0dde1bac4bb89d90bb2176c4e38059007e2bea07dc15f02b2044c03b80eb114615940ad83270436088c3fe89770bb6321c0af8159022601dc07588a3044625dc0ad821b0ffa17744e385db11de1bcc16682890196217c23f80fa81cb0564089807701d60b343b3814f02b60cbc2b680e50aa2154c25984b9097e12f44e989d1129e27043258c91009a1034641868d18c2187c2f940e582b2044c03b80eb0ece056c0728287052a0a344d3894f133a193402681390de623bc63080cb10be21548a182d30a6a274c32988b90d9225da169c15f02b2044c03b80eb1146053c40084190db225dc31988b8827315cc197856d03fe188461b85f281cb057c0ac811300ee03ac45182cd0ece053c37d87ab063e174c63f80e51302044c03b80eb02b226344e08577067217c44bb811b8b8a17ea072c15f02b2044c03b80eb11460b340ad8413083221f44bb85dd0ffa00f42df40778226057c0ac814f02b615dc19c815d1366242445a811b01ca0b4c18b894f0dda12fc09c8c2f1496013417e8077063a2a4209cc15d12120c5c4a784bf0dda0b4c08d815f116a05644d98113029e056c197856d085a2a443bf8223083201dc54a82fd027204d417c82f50be601342558a1f105e1ab400f802113ee29f408f818c885b05644d981130aca056c2bb8339064e10b417e804d0bf6197434a85158b32144e3019124885b05744848317129e12fc16980e50236057c45a814f0aee0ce418ec31d0b4e17ea18ec6ed0f5219e454a88470bb6103410d8a10862f0b4c072811b02be22d40ae8909022615cc19a814f19260c5c580868b0b4e420c548879713ee007c59843178226324c16980e50236057c45a815d121205644d9814f02b630bc525804d0dd22a4c548822300ee10342a984b910c22a24366861f15290b4e072811b02be22d40ae890902b226cc089814f02b60c741438295051a20bc4a78a370c9a013429d82d30c42188c3798a890a2a12e4366834710be00f401f8801142221f420c85dd15210b4e0ae8909052a253c143882f0ae629d2072c15d121215cc30580e5050e0a544178a75129d03960af88b505a6284410d811b02ba2424089814f062e155c2a984bf01ca253c23f8c93063d0c5e197856d0c160c5c54a85f302be22d41698a11007a086c0ae8909022615cc0ac815b0aee10b453e861b0aaa144c28788b310fa2a2400f834f13ee0ee423c8607023d186e0af88b502ba24241698a11085a29f401e821b0c16046c0ac89b3022615cc0a780e5047a1d6c23f801f123227dc06f8789026a253c376831e862f057c45a82d3142200f410d815d121205644d981130a2a0c5c4a784bf052a1e9409a8a3e862f182c0af88b505a6284410d861b15221bac08d815d1212044c2b98335029e1a2c64987970b8227dc53e829118fe0c7a169c60b0236057c45a815d121205644d981130ae60cd418b86f30dd61454169831b043e088c4fb8a910f2e) (q (ReplayFast.packedGroup 6 0x448c4ab40e582be056c03b811300a203b4449809712c214c405388d7097e1bb40a787b081c301dc08980f5014e235c14a80b1066a0ce40e7818d0e1206044178793019a08fc13b409782b601dc089805101da14c405388d7097e1bb42b28159029e0c9c08d80e1127a03e42ad872b10021c5c3a6876310be08f44a0809712b2176410f80e512c908f608d815f02b6224c46b8295097e0cd419c85db12ca12c44a5817301c600840e885c512ad025e0af815b112615cc2bb821b0082025c1f080210682255c2e283b8843f046c0ad85dd0bb22514365896481f301dc089805101da056c070893d02be224c20b89570b8a03aa070c11300ee03b408d815f02b6224c29880a711ae0a5425f86ed0aca05640a7832701f2104c4ac85d912ca0384072c68d0d220392070c0ed02b6057c449814f11ae14c408d80f9082625642ec89650bba251400f821f01961b2c09a885b1232038208dc15b0a0e14144b285d912b103e600f821f012b046c2ad87170129032e0af815b1126053c2aa841312b217742ec894512ca103443086ca80a3029c089807711ae0a5425f815f02b2056c44e89250a1203e44c3801f019601442098419135626d40ffc5dd0ffa0b5c01e823c8197056407c898702be227405380770226159419380cb082610644d589b50d2a19742ec8c708197235c0ac815f113a007c0ad89250a120a5425f86ed0aca053c197856d064e1874430882b0ab6138406589650be61ab409c89b501d644942cc8694827316ac37140f982b2057c44e811302b615dc19c80f918d2086c3fe85dd1356104c02881390bf503e603b815902b62494284815f113a029c08988d7052a12fc376814f01f2013429780fb135205140ff80510826106420789ab136a26b42ee85d9153e1ff44b2899505ae1b2c17d8aac80a3044c03b815902b601340ff852f124a142405388d7097e1bb42b98565066a053c197856d064e0574400885f019625942f98c370d7e181c0288281094a0ca20ffc32f0ada1a342f989b8828b05640af889d029e169c2e2814481f7008420b88c481f301dc0ac815b124a14240af889d014e044c46b84bf0dda053c07c80fb0b4e04e40a2c697136904e62b283270b721a54289865c81f7159419a8339064e1a5432e8603039e07442d0870a81f3044c26f807681d715dc19c85fa814f01dc0898573066a057c0ac814f02b6057405380ed0a1203c444e88e5136e03e407d87890d161e5c4d485a701d626d425e86ef0dc620a463f8801050e14bc646882e81f703e403b8113014e03b40ac80f1136e15dc19c80fb18d2170c2fd40fb8c16029c089807701e203b40ac89b713aa259416d85090d9a21742e988552286056c6178a4b009a26e429780f902be22742b9833501f60c4c36c86330d12169c2e180eb08b226d207dc60b014e044c03b80f101da05644db89d512ca0b6c28486cd10c2217c0ad8c2f1496013437480f9029e103407d82f7105d03ee0ac815d11ca057c44e8573066a31fc4d485c70d12194456440f980ee044c05380ed02b203c44db815d11ca057c44e815b130e007c07c8c2f1496275402689b9166d03e60898077014e03c40ae815901da23940af889d003e087c4db8573066a056c343868b0b3203ac07c8097007a00fc3fe89ab0bca44944b286430c8e1914301828906522ec207cc15902be227419a85730d1603ac2d3815d11ca007c10f82910e661a3c48c882908b226d42e080fb135103ae20c8417136a17044d440a780ee044c2b9833502be056c075863b0d16029c07c88d71126051409c8419082e25842e089568273057c0ad8893127a007c10f8139012905160af815b112624f400f8159124a04cc587413982be056c449893d003e087c14883350ae61a2c2d387330d1e2464414845912c217044ab80fb897a038a07cc0770226057c0ac815b02ba03dc4468c9d11a1029e089807701d60cd42b9863b0d16169c053878901f202c40af8159029e056c46b8893124a25844ab80f50a621bbc20c86e3097a0084414877d10020e7c2828503216903e619a857300ee18ec34585a7022602c40af8159029e056c0ae80f901ee22344688933124e1bbc20c86e3097a008441485d30efa0e7c00187c101f61cac2828a3281f701dc089815902b614bc295804d0c9624ba075c15902b6319407b8934814f01dc2b9833502b6029c4b1863b0f2d029e03b81130ae60cd40ac815b01ee24d464f879680ef044c2b9833502be056c03b895f112a029c10f8223127e25dc075894f0f2e170c4cf868881d701dc053811302b6257c0af8895044625dc07d821f127e08544a4831b02b224c40ae88dd064e12fc07580e1019a1e544a940eb80ee029c83a86f302b6057c44a821b1286044c4af822312ee17744b6851106321d144fa80eb0d95046e099813b0a5a038207dc15b02be225410f893f02ba23742bb83390042046c4b440a782b2056c03b80a700ba24c40af889500c625bc079c5650aee1012053c15b00ee257c0898159126203cc05880a70d1a292c026869d0ebd029e0ad807712be044c0ac893101e6057446e815f112a02c407d801f127e1c243b780a705960b244a1816d129a1b840b9807d16d1029e0ae815b00ee2374053815f112a03ec00f893f004225a409c894f052a1bb44af815912620bbc2b98335029e15dc19c84bb2286) (ReplayFast.packedGroup 6 0x2844664375835a0e441ba81f90e490dd629381870ef244043df8bfe869f00dc3e6434782de18442da4329835a0c7e124816e863b1b94861878d04da41fc2f18de8863709b41444319988219c218bc0370e110c5670e8df506270924272835086230f041e2828c861f07e42f142fd9c5a38942ea82fb87221c6217cc4e30baa437a17bc1ad0722236a17ac67104da0bc6386882305df2fa483e42eba15e1e4460942db84be199216bca39058d0b4e1ec834c83e307c457342cb856e139c33142b589f60132154c2b709ce0d4214ac0c1099a0322146c7e7086d0a260b2856a81670594059428782ca45fa13bc035117508f60b090ac8437006c59740bf843602fa117c40b1895088e0b28470825b0034096421f802a281a10ac1610e1107fe16d83468127088c04941e1840e21ca0e6c22f14f1072e56f911c8393080c43741bd8b2628220c6c41915e1053e2cc8ad4828b006439c41398b26005423b8360823f073419981ca823707bc5b04113801a1fb2082c599145503ee2c8871480a30c1402840f98b462c7a078c30f0a9903b62d1810481cb0aa426940e18b1e283a065ca63090e215a058c399069502be0d081a3037e06f459140a78b46160a049c41901261ad457840978a02157427f409589260dba047c51b0be501de17186b10be5014635985410cb901362b2815902b60c9c0898095009a321c0ac815b02260254026807700a203dc0788097011e14ac49780a714961ab42c185e103b1029e2b283270cae1a5204bc68d1495023e0ac815b0226025402680a700ee0144078815d01ee234425f815f111a1bb42b2814f064e025c18882eb124602bc04789370d96217c400840f1256152432e408f814e1bb4089807700a203c407b815902ba056c46884bf012e0c4404a804d05d6248c057808f0f0a0c540af888d0aca0c9c0588929017e1ff42f08316817f01040f140b18bca0762057c15902b6141c282893712521594193865d0d2a19642ef409782b2056c0898095009a029c03b805101e2057407b88d1052a12fc0af888d0dda15cc2b2814f0aee0c9c04b80af0ffa0b2c04785070a0a140c49b8929125a176449990830b4e16a4493865d0d2a0d3c2ef859f075d023e4308159029e056c2ad86cb011e24da057c15b02be0564446814f015e156c20984191252177449940af82b2056c0584097814e044c03b805101e205640ae815b01ee234414a815f111a1bb40a780af0ffa025c058c5070a0a24dc2f28928812f044c0ad815900ee014407b814f014e1bb4078815f111a05744688295015e1ff404a804d097e159419a8339064e025c49b808f0e56174c2ed85e11266088c34b81390b96169c48e82c90cba1a5449086ad02e6160c2d081c8815f0b2c10d840c812f029c089807700a203c40ac815d02b603dc4688295097e057c44686ed029e0b3c365840d10be088c10d880112661ff420985dd12510256053811300ee0144078815902ba056c07b88d1052a12fc0af888d0dda053c34f852f05e2025449b8507059e1b2c42f8861100210342098419043624a449985dd0ff9025602882f100ee14bc34f80a7022603c40ac815d02b603dc468829502be2234376814f012a141449485d90bca24cc3fe82230596103443486da812b044c03b805101e203dc04782f10a5e1a7c053815902ba056c46884bf0dda0cd40a783270dfa450c36c86330c6e0a04491408f82b6057c0ac888d0826106449485d91265014605386ed00ee044c0af8159029e056c46b84bf052a0144617808f01da142444e8a4b009a14bc07d807702b2056c08980510b1a30bc04780ed14960134297815f113a142430580a711ae12fc37680b1029e26a404a8413100213a427283bb0782211464289ad0cea18040f0858306ea31aa04ac0770226023c076815902b601446178a4b009a14bc0af889d01de142430580a711ae0a5425f86ed135602540ff815902be22740a789b50832231204ac159135626a40af889d097e1bb405885730aee007c4c387091402051404b83b9107e0d3c431845d135d023e0288c2f022601dc46b80b102be05640ad8893124a03d404a802112ae023c282850309b6256450082f912b9023e03b811302b2056c49280b102be224c46b809501ea1c24010801f00a230bc525804d05fa14c430580a7052a12fc376814f011e025c422884710021034209841912b225842ee85d91289025e40c8295097e1bb40a786790f6216ca047c15b02be224c089807711ae02540108957003e24f40ac892500a230bc525804d05fa14c405384bf0dda053c111821b042a023c4b08941128e1bf440085c50bb602fc42f89650962038204ac15902b6044c0288c2f1496013403b89250a62057c449860b014e235c14a84bf0dda053c04b80af12c2025418c821b128217742ed89590dba259204ac15b029e235c0af889302b2249429880af12c20bf404a841301961b144ac40af8446106404a409782260144617807709b613640488c8480a3057c0ad807702260144076889301ea235c197856d01ca141c282850309b225944ae85f3012e007c07c893c812f044c03b805101da056c0af8893012e258405388d7015e017403180f312b503e60ad895902be224c058802101f2255c500811f069e181c61e40af82be056c4498419044602ba07cc15f02b6224c2b985770042)))) (q (q (ReplayFast.packedGroup 6 0x37406a46bb8ef241f2178c16305e219c235ac2ab10451a4612486908b8709242e145d38492174a359d18b16211ab6136869783561a4e570816e8c870e4c32146918ede1e4c609468f8cd616d2342c0090c9119e62c68585205119d60d6876f0ef219760b684b10bc5196e2be80090a9d196661f8587188d194e0d686528533068c14c819e8c8b1f843f590af0c89195e88189cc8ca709b40c4465184f2068a326c26f07ed192e24490ef01251926435857d0412062c0a28ae500f9191e3b886458ef6304a321cacf15f918ee0cf81a305320742311c58f204918861048724868f06e41a342eb849242cc1758aa28c3f08240eb461d8b1e3e0230dc5851a6d17c61cc81b9144d17963bd885289ff122427f435d87b20d722f0c39306d9177e229828d89ca00dc146455989120dc21aec38d06b914b652f80b089b71f9c3da43e794b61eea187c4e509c21fac219409389120dba047c33f22be15cc251405180a2023c187809286f714fc563430f803a0c3a18ac47b01f10c3e2be8bbd11860b7412e42fd871a11ec0764093811e0144121857f0b0a0bf40508093089a111c23d849d092e1a1418a837b061e1614731437b8b0a38a47128e2b0cda0034712800b023e32fc1bd81b9073227fa18ace091c2e384c70c8ddd09b606dc65e409380a2090c049831502c216141ba88db06ae05bc8578aa3078a17842c28e350e0e37a218ac585048638a471285550f16230c155823f1c390bf6028858504860c5429682fd07ce06b40b7876d0f2215642ab823e862b01442c2824301260c540b0858504860dd446d835702de1dbc85790e115460f042ef85e18732332a2efc585086e396218ac1611c52388c71285551546175418a8e2c812716147048e13197a06dc1cc80b10f721c743a48029012616ca1f3ce5908a639921bac1ad035633221a9c12701850bf671484531c4507c6029883500b5023e028808f03e102f61508af8811f023c728409b873202f2047c2fd0b0a15fc0fa87251472080c70a8161011e1da404d40bd8372236a04dce630bba3802047c00d11860b740fa808f058e02f4089805307ce026a19ec15b02be014a18ec11901fd0c4e3c986e485fb090c189844d0a5a16fc2c282fd1cb20e4400681610bb637f404f81270186331c06e81b902de00ac38f876e85fb114c73542f7a15e0aac19e817083e3014417e82f7089a0c740fa8725147207c412e8333041d0c762bf808f8142111c224853d03ea230c16e808f063a13f4084825d001a0a84061431d946a14742f6823700b10c3e0d6816f061e1daa17bce5100a2090c70a858506ea0d4c17b831c86a738941c888c306960aac3e083531c39174e13685c285fb014412182fd0a5a16fc0b0858506ea114c7118e59035a0e440b7876b0ede42bc84387bf17fe2a8a1bac3751c51170e83b87ff0f1a0774286d07f1442075a17ec0510486161417e8e0f1c4239347278161035a0d5c0b7876f215e438455183c1086d0bf62c282431c2a0bf471182f71cb10bf62c2824305fa0bdc732831d9c6a230c18e872485fb058471482fd062b07d4461876905560c52039d0cd08690146286807300a200741d7844d06d2170a269c27113be47241be40518b0a11342bf85d309a603942ef828f00a211222efc44d06d2161429685bf1cd605842298dfd1cb217761c885db806e13842ecc75f0f961f045ff45d78f960dba2e9c44d06d202842e1c52d10ea15647358453049237f42ab80370b85171e00e88cc8b7f394c2298e4c8ab338cc2298e38898f0c34330432d85fe0cfa0c7c1a31082067a039c50d0ab201cc0c7432186420cb4195828103a206820cac57f0afa06521d9c66d0165065624b84c9088d063e2ac850d014238542c283410e4a23340c783b31ca2398c2df8ccb072206e44f24051898e14f4254857f0afa230c39288cd00a2065433045c3948208fa2e0c5c11336033447f45c181a60344470414d861605322d7c15d0b5d16fe71b85b9849239aa2d7c15b018116ae114809a8b53125c1d480ec8ac705bc2b1876c8ad70e4c584455d8daa19822acc50d0626396c735801d1c2a15f42c28e37049215643e0855b8ee21dec2a64559803a15f41a6834b07b20e34076838708f615643f084348ab315f4857874702de05c430c81a503ba1b040cf8a9f0bd9137e124854c8627396c70a83131ca6137c6f643139ca2161426f81611bd20e441a587bf062615ea2abc2ab1185155685790930e8e05bc1a585af0c2d154e41686188aa313941ea454f8ede1e4c2a6c16f034a2a9c83b453b82c214be27086708a5b385c2298e108a23058433887710356269425885268a1b38547138e6b03ea1c9451c8585041e38dc731822b044e08a412481ad13ce024c45242f582c60bd2284c4870fa5137e24484de8a0f41f4282c1f90cdd0c3e392907f061d140624584ff89c21fac3da431d855607e418e44e1806e000a189c5d51be2230c0fa87690556376c1898de089bf058425c87d289b709d40c48a6706f913661248a6a89a7003406344cd919e05c21bac58506ea399225ecacf069510f61a5843d06dd12e60b0843506221eda259c1ab134a061c258c1dd088112ae28b857888ff058438887d121bd1166857878b0dc90b6e16d9076885b1cec06c441989ca00dc84c44138fba0f52207c3c3086d0f8612486f6875f) (ReplayFast.packedGroup 6 0x1fc222dc58d0b0a41121fec3ff07fa15e21e0c0790b1a416a046c7bf0fb61f7c1a44079811a01e432d8591078218948708f650e2e3dd21e0c0790f59041e04f8eee811b16442c68fa100f3116c22983c1081e196c4108675078200c42c68591011a116c229840f0f26161432d803710420f843f380930afa001c6d386fb1e36230c0fa87250852041c03c80529043114c410872f106a3eca410c0930d223eba1e0c45b08a605841e0445b8b1a196c410803714a2116c1bc8829813e3c7a410c65b0b1a3f5c0b087090cea1c5c3b347fd8556230c6c247ad8b2211fe04f8efa811b0234229803510ea0f0642990b4811b16442c6808d0cb63d9c0b180350e121c5c7bb408d806a058400187eb011a114c21b90b5078211fa37dcff307c23efa046c09f006a0584384877900061fac32d85850b1a1eb4272808d006a0584382874b0b1a161432d87090ef2027c3d684e50266040415580930df615f4004883e8f5b3d2c787865310591bee7e190450ca63fda32dc5910302027c32d87ad006e00d437d47ad8ffa114c3d688750fd91ff62c685910cb63e823d6c65b0b22024c7c5465b813e16342c8865b006e00d401886851041196e3d6865b02c2024c0018709051a1cbc3b78793108e1ff23d6c09f0b1a1eb4414865b02c21fb2414c65b02c2027c049828d1051196e04f858d08a6196c3d6c037006a1a14701465b88a6163432d86851cd5196e42a8451089e114c0b0809f0b1a15f400480030e021fac3a8865b185a3c7c27281330f59196e0b087090b2211342c6882b10aa114c04f865b0e021d44373857d0012072c0fc8f5109ca04cc0808239145d2156229858d10a91b1e363824090ab024c825440f8f7e4384207834c90a7000c1888670908f15f400484de87cf0f9c1a6484582c21d7a41fc38b07e2085c08547ad8f6a040407e847b090a0b341c4838d0fa20f7c1ed87ac81331f4c3df8098906b0924323482f81ba031206bc243023210c406280dd01ad20b62c68f1e90570574197815b066a2f52414c58d1e7120860288d4a90031de40c447fd813e3c5a3f6c0030e5d1f9e0288d4e8fa300cc50047cd8202034c12047bb8e9604023dcc1f9145d1ede3df86908f3b027c77a477383ae1d16155879c8e73438441c472f8afa002436ec7eb0f8229341a545dd89161f4a2a8c70d0ca503d607a843889733e242c38f8c86f306b413686530ee61ddc857879102da0d3e1bc8240812716440494193806e1542049c34f0126064c747434f869e024c0c987b6869f024c0c9858d0b1e16147bb8f6d0e5e3dca049c193012619cc04981930e72064c2c685851d6e3acc36e87bd21ba18943d4409381260d3c0c980a10b1e3f921a7c09302c2064c1a785850bba1d120cbc58f032d024e04981930b1e3fa2049c4b902c2024a25cc48902c2064c3b3858f0f72114c25c85588f7316147f347b781423dc23d8c03707f211c461147a9813e39ea364c1ad147519ce0508eb08c3b0fe433987b28ab312243af857b220243842ac83c9879210e21a7c0a10d91064e0c9834f0b2218723cbc09f1ced064e2c7834f03263b0a38cc1650e311e262c68ec48ebb02847514623813e39e22e9c09f1cf9065e2c68f2c83271e241a781930b1e1e5c31186d301423ee20c9c58f0d0a1e241a7809f0c46065c2e981930eba00dc0508e411b620fe40998ad90e49188e05086228f2f163c2c280a120411bb637786ed0b611e26244834f0f121e5c3d487ab806e139414347a98b1e027c78247898f1212240cb910121c21e1c3d986850f4b027c7004789869e1e243cb8fbd0b263f5a3cbc48904da0bd43be87cb0fd615643cac3c7087119e62c786788f131a141a781650f2a00d43c447959cd6164c7224789891222ea3c3c4890f691e0e050809f1e111d7604f80a11e4d065e124857d00121dbc3c981970dc91cde1fc810a8c9716442c685851f39176e22987d28bb316342c28fd2891f02843ae4481813e3a0a22dc09f0eb50f763c382ba869f05942ed864b0722028404f85910b1a0d3c2ec8037006a1d7477b86d30ea90d3e7a18ed5006e13841a78a010f82123c24083dd07b6116c1a5464b8142027c37981650b2216147c9864b1e7d1bce2c6858520b1192e01b87188bb7059439b83910126176c22986dd0f721ef43df908721ba15ec21b83c706d9176e04f85db0de5176600185d881270e44244864b01260f344b9473782ca1cdc229809f0f060a343c2c5851d051e0e229816509122e7c3e290e1062215ea39bc09f0eb600dc272828709121b8e2c286e281271cdc049445b88b631f463d91448c4b114c312477f89120594136877d0e2a1fac39f8709087203d406d471f8b221c7a3bec70d17ed1d9e2c68585200d1d8e2c685851b951d7604f8e808293152c0a445d382c2174c38cc7090d21174e017802d0ba61c62311c58d0c451d6e2c2858d1e951d56050809f1bfa1a14784474581423ff239cc58f1d591bc60d686f10bc51cce2298eb68e63114c5cf472f87221224229885701251c7e2c78d888e333c143428df88e2f09b438ac7790f262fba37dceef0d0a37ca0cbd0770556097c0ec81a103ba06940cb46f7a16208fa379c58d1d0d1b8e2c68edc8dbb114c57a46d9805e1c22369c3e12172194a366c09f1ded1b2604f8f188d8f04043aa87928d8b124c1388a7a8d7f)) (q (ReplayFast.packedGroup 6 0x1b6c2d18307102a01e42c185ff11750cc646b9129119d0c1e27d809708fe0c1c15b833104e2122c165433189ce168c0048bf51096072c70c81f9006604cc198881318650c1e04b84fb08fe05941838fab04e2122c425869f1c35155e2ab8a8c860f025c27d847f0b4601e41a085830bfe212c41a81cb03f20c1c13885a300123e8470a80330266189451787e2860f212c03c85a30b0617fc0048fa71c32114c183493d90be24f42d1816500122484057493d8b4624f440a80790b0617fc771493d89f63a62407c2710916203a497c27109161ed4099897e913b114c49789de8f1f00d43c748158012114c40a86dc872f05943838755216a280414381b1036a0ac41568397090a2272496c6cf0c5d248e04b8079068200243ab892d0aca15cc0ff8922925b1d5c0f7832706721742493c1eb172d248e2528b9290e72eb43ab485188a641ba27dc85100f2160c1a080070eae07bc04f84fa90a3166c04c44fb8ada15dc2b2833d03b20fbc27d80eb8d6217ba04cc0790eae03ac04c472f9d521a3e0f78abe815f15ec87080ae813301e41a080070eae07bc04c41ff8012001c55c40b7864e0cbc05b40af8f6a139401b892c813315b42bb833d15d9025e04c80af00f2167c2c186030d1e039c04b85fd10e6416c01b81ff02ca1c241898f948d1f175439744fb8eae21cc2b684fa85d704cc08040af80f2167c89582eb013207fc01b80ae83ff0adc82f40af8b3e30ec04c82eb015e01e489581650e121e4c7ca86e520c231f427480090e121c0452188510ea2248a057c0790b3e44ac073809703fe02bc3478927126700dc3aa4927855601343ab468f980e1d5a057c0e700f2167c8958097015e00dc34740af85560134057468f82ca01e400387090f26249c11f40af8012001c0e481eb015d0bae04c80790b3e059461d809f17863d0c3ab82eb0d99026603c859f0d1e160c2fe8603013224cc49bc453126b059414649338baa41c2347c68f013121ce3ab8327000e1d5c0f58872925f1dec36e475582ca1d5246dc0d100551a3e2cf80370d1d1f360b287010e0a0a1c3a887910f9902be057825311b51a3e272868e923b17546c1409980f2167c2c18603013224662ea86da8133167c03c85830bfa027c0b280091ea2114c04c4867806a380a40ac24910cd10a648e84288f1f138c347c1650012000c14387dd102918b6121868f0c5907fe0ff89190b3e01e4004912b1db230ec76a8249125e0adc37287930f161e3c857884d02e207742ea84e9006e023435483d90d8217ba497c48f03ff24bc03c859f0b0617f430181fe9263441c24a492f80f2167c2c185fd0c062464430883f09c6114c1248645086d24b623d8bcb0715246603c89191d2a2e743abc0070ead24662cf8079123224b42c185fd03fd1d5e0f581ef02f62d5c5b241ff82ca24bc15b85d509ce19c4405892b0eae1f644268ba903261aa401b81fe925f177c775492d9232167c03c85830bfa0594430883f0baa138c495c45321bd0ad6193856d065e0b1c15a4927848624960f7817e92471aa40ffc3df03fe03fa490c5d51dcd247627183f113f5246603c89098b3e44aa47fc1dd03f21bc232ec1ad0cb923be258816c8fdb09c43f648e584da09c47e648e19f920de482b48dd84920a2246dc27b067d1cbe050872e8fbf02843ef47418142027c7a240f581ea273234fc033026622543824531891609bc0b090c90ce215ec85982890ebe1d0438690e1106e091c4e689830872190429880670d3e050a46bc09f1ead23461d486810b91233e04f8f5a918b41f411c81709177027c7a848a189ce0adc3ddc03302661eec38248678ef61dc4004854c8db7027c7aa4137813e3d2209ac48b139a260c13a88a10c8204d4099813703121b6c10988670eb20802434c74d10d122e65fc8434916b027c74448b3813e3d4a452c09f1e39228e04f8f20913b114422785ca904f19ac41348958e7a036a449c09f1e0521f62458073151921ce163804c90df17f4431c67b0c59218604f8e8a90bf027c742485d813e3c8a32fc67b0cbd216e38682ee813302642bd430784461b720e0ca5d038205f4183817a90af027c6764855860a1a52429cb4f03da0cf2425c009108f21ac10481ca898b18bc31382a30989138643a84e08fdb3a241368f108f2f1b04399c2430c5d1cbe04f8f46878309b43f74079812601e41e0872f1d5e027c73f857f0afa1c2c2c68e931d9e1a4634890e10c491cbe0508ec8897312e42ca858b20890f0603c83c10f520f0403c86730b1a1ccc397816105191cbe03c83c10b223a3a240c40f0af50f0603c87ed091e1e5c2c2858d090220fc22982490e5e1dc41e0816f035a188a41fc09f1d0d1e5e3f680790b221e5a3f6c165006e20fc3f68079105920fe03c858d1dc520d60ae856d065e056c19a857308f22f523f6c4530fd920b60508ed290430aac12047f18e121c5a03cc0a100f11ee6136884a8e8b1c943a288c28eab09b44c446859c66028c6fb423b8732280203cc591047601e47ca423b814201e411d8ffe87831dc43bd884684770f04124823b014201e41e087550f723f243428e5a8eab0f04124823b078201e43aa87e7806a1c623efc09f1e811ee60198718847709b440181dd03b2075c15581f904750f0605083c08f5b16342c28e648df700240d0819f04be1ee232dc0a90ec2) (q (ReplayFast.packedGroup 6 0x1df636680b7085201e489585a11f811b6e36680b7085201e436d877d0dd71bac01b87de8dd71b3421486910dd51df603c8429016e1b6c89485ff0cc61df23efc45308521e94828477d9f8a167482346eb82ca3f0c828848b04e221f434f82ab00fa394a36dcb5b225616847df46cd885200dc7fa816382c61fc20e6cc4d01c502de05b81cd0db50c0e1c881ad07ed01ce24380730fd107fe0ff86cd060621ca34dc4c10cc9083613d820d034505560a8815501a9191637486eb0d4902de03c81cd0c8a02dc23f4645839a22940e6885f0fbe1df424481cd10ea19142ac88b304e21a6a322c77d039a01e4414864511751a6e34d87e30fd620cc3bd86410d3a09023efc1cd10f6294a05bc09f016d1df60e686a18852027c79b469b891610e4350869b23960902181c48704de22e20e6c8610efa248442b80e710ea00242bd86710f4e1dc46f8820900fa1f7c16f82c70606233c37f8081007210840e647df80121f7a430c8610efa21dc24488570902039c43a89730af6402c3d3859d0e8238f237ac3910dea19d23bec77d10c2228c42b80e700f202dc74e48cf80f23a745d88b4f1ae51df643088570e62228c75d88a310ae3aac451885710ea1df43e587eb0fba1f04146803709ca2ffc3da88c786860d9c1e8477d8e1a1df2451c87509fd21de24487aa8efb1dc43be86470cba09bc1248ee11dda0484775473190ea14ba322c73104921912430c8570852413a42ec0e710ea1dec2388e571ff61d0403e85a105562a3482a485b9dca048433a8eda90af21d42ea852e838316740e0484b8bfa19ec31347978f22213c3cb823e83ff16740ff47978f2e1aa241fced10f763952414c5fd19311d0610482df0e811f7e03e820905be075c16381dd118e07823e8c18b028a2dfc42047c58b4230ea3d4c87505191e3e461872503ea0c0459582c68ee709c45ee474180fa062c17f82c68df70e343e840b78eae07bc05b46cd971a1d5c7464613980a1d5c7af45dd8e1a1972298c28d1e7510a621784288a0341fc857865c81eb03d438444db8baa3d52214c5010a6210a404b859f10ea00dc807848b09b514c604b8eb48a03025c45242058d9e0812214c53110ea10a404b80091d6a1774280901509c2175419845dd812e14c443a85df00f244a480645318852025c3d480790bba114c414912910ba175429845dd812e10a445187a9091621d43e283110a621ea2214c42900f244ac04b848110ea002405744818baa4042214c097085107ce0f982bd03b110a603c8875187644ac42e882908a6175424084288a6321d403c88a3066e1774271845310ba44a4414433189ca1fac3ee8a590c2508160eb820515050bbe0ee80f78ee6076204bc0f705de025c2d1859b11c203dc04b859b01323e5204bc2ef02ca0cc4467809686f3230c39282ab03f242ea04bc3790662025c07b87410a6206ac42b437980f203dc1bc833111ae0bba1bcc8770eae1b32198c2ef06620de43ef86fb01ee025c7e6807902ca00dc2ea87051f9e1e4489489df1f951bee177833101ee05943c782710df51f7e1bc833100f2025c07b82ef0fbe2394144882304920adc7e591291f9d1f7e1bc833100f203dc177816510961e3c13882890ce2208c1248223056e39748948e608df7212c0048c750df6396a3c7c0f7012e41721bcc07901ee0de460387571ec10de61778079012e03dc198837904e20594004884b124638445f186fb806604cc0e581f9145e1b9a1bccf9719021d5a198c0f70fbd0bbe07b882c820f0bbc3f440f7820e025c0b280f70662166c1bc86fb09161c5c17a90e1107d1bee37d885e8a6314c43f482ab03b2076c0ee81f90e7f05b487f8a708df73b6c3c781ad1dc614c43f482ab056e1ff477345318f1a1e2c83f90af11de29c21bcc097020e03dc198859b0a620de48324531812e3b9207ac48b01e90cc607b810706621bec24585310f4a1c5c07ac73f21c203d2298c331020e03dc37d848b0a621c5c8708165107f1c241e684388df720fc0b28079001204d437d8ee322523b9a41fc0790df620fc894886109f709bc0b285d52192216c338433181ee041c04b84fb0662235e0b288cf806e1fc244ec2b70ea90cc6083809701ee13ec03c86fb066221ee2ea82f489f7059403c8009116a1bec77491291dda04d62ea80ae81ef041c27d80971d321c5c39f90e11f46122c4e6843908fe03dc3f4878d20fe20cc09a48158e2a43843da430787e20f42083c30709f6025c40a81070b023d947ec82710916294c1658fdb10f6198c7eb487b8916114c03989de8cc7122c13886cf0ffa0aac54686630f1a135441989e30d6d1ff61da81da820f0c1c40a809709f6041c7ec82710916002444e87fd14a60b2c7ed47fd80f2160c2ff8fd6820f01e40838f6904e2122c16585831ed617fc7b38453086a1fac3bd8a8d0ffa0f7c3e24815860e3a9a3c7c453049221ec32388308df7002422982490c8e1b72183c5a3127a059418388150f1e212c37d827109160b2c34f8e6f02ca09c4245869f109601e42d185830bfe39aa3d2c48b04e2059438282870e7a1e4406d80f715191bee2d18815012e059437d82b709ce1eec4258e6c8df7212c2d180790f4a00cc09987050e121b9c37d874b0ede06940b681dd03b20aac27281008f4b39c48948e748f1f168c467884b0f4a1a3448c878e919f) (ReplayFast.packedGroup 6 0x1d4439d81b1026603f406a8119105d06c60b286e720fe1ee427386530e0e0f040da81b104a208043ac879a89cf41b43fe9068897305942cf84b9051a114c61d8fd689731944155803703b607e41e04397987641aa0bfc17f006e1e94826417f8c92088c3f5817f0c4a168461d904a85231b3c35b417f82ca192401986e720fe1cec11187eb0266035c328828d0c4a0ab4227817f072e12e413687b901aa28743838291039912e62ae8f5e872f3e24347904482ff19241cb860302ca035c019828d089a088c3f586250dce41fc0bf84b91f7e116c36787330f7112e63298fc0872f035c01984e70ca20aac0b284e5151612e47e38c6d072e230c1ef8dc08c9319243ef86508c93192432882ab006e076c0ec81f9078207bc7af43c182ca0f02324c6490ca20aac01b816503b207743648fc08ca3139401b87cc8c93035c46b8fbe89733efc25c90488c27287441e80b08bcb163489445df873206e45a6420d8b420064104886b0ca208322dfc1ad15c515763478fc2814b059401987050f221cf42268133014914c66058240801f003c42943078fc61e1a16dc0190c91085e0ee81ed855607520e0c24301ba031a06bc87701ad05f62c581c081af0b6c0be40a58f76029406b823e82fb05f40f6859d042e007427f83070b0e44a429884e720e514c609a8e7489cf05944504307813205f40f6821709fe00742ce84e70066088c3ee86dd08a6233427287ab1baa11ec1ef830701f113fe00e884689cf05942ef8e70842f0b6c10b42a980321674366421783da16740be821720a2161c272912901ce059482a8741056e20fa10bc17d01ce0594229853083db0aa40be81ed042d0b2e39d87e3087107b62cd8587225207b42458271059603d47ed41ed8b0e166c894816503da3f8427382b70f7638ac00d813483db161c2cd912903da24cc15b868f1f5507b60f68d4909730adc49942fd83561e343c5907f215e061425889a4842f05f415482fd091609c416580f504e2122c2c3860b1f8e17fc27f86cf089a16fa07ac27102ca03d43bc8793042e41f217ec2a90b0e05f47e280e705fa113401b87b90eaa090c15b861320a90aa649b82a885fb059429842a982fa0aa416d8fdd1f4e00dc2c5855d0f710aa615482db89161eaa154cfdd03da351212dc983042f2fa4546417d8a2a05f20f6c0370ef905fe0b285df006e3f0c13687550556085c0b280370fdd05f6154817f02f907ae4668dd682ff05fc2cc801d026a24dc0f58099217a3ea20bfc59902fe07ae2c3882882ff007409a86a9006e059404c88cd1bae0f7c3d582fd140104d60b2813482fb0b6c2728037126e05f42c385fd126a113443185e504861ee412d8f6a82fb00dc0738099126a12e42268fdf1f521ee42c58013048607ac06380c902fa05fc15281ed2232159c09742db806e16640b286910fc2161c2fe867b05b624d23f0c03709723f7c6a3877d83561c1a25cc4e5006e1f82154c2a909ca00dc2d3893709721f942fe8935089a218c2f2825b1f2117962ea8587056e1792154c599006e13943be86910fca19ec2fe858702ca0aa416dc44d10c6090c3d5870908f61e4c16d42a98b0e0aa421b885d0fd51f9682987e1856e1f323bec0370d221df42c385fd09ca00dc49a844d10c6090c3dc8fc7056e17542f247b982ca1ee23bed053113a3f0a354c01d08a609242ad86dc841b0514104820d15691a9e83b87ff0f260774169c7bf05a617ba2aec24300262492154c67b0bfa0adc273859917660aa43f287eb048621343bd825304821b0412f855d0d4d17962fe88631096090c360823f0bca1aa236dc01b1199094e2fe8bc681330264129885e8cc71b3c2f7452f890e2eba214c6cf0851026604c82531d6910a60fa85ee862f1b3c54141ff8c42363a05bc2ab00f902663318429062e14bc319809902ce094c05b80790efa3b8c22981fe8a5f10a418b848702ca1ed429787e30fc2421c84986db04a63b6c1c88b11077a27a236dc429062e121c33187b50fc6421c3d98253016e01e42d3877d1dc61a4436d477da25216747534663862e09bc214848710290c5e18b877d01310c5e18b8253016e01e433143178fe2094c74c816504a60c5c42d47f184a63a643488ee28efb01e405b8b5b04a63b92065c39101951bae22988588db72ba40048e8d1bba3a5c435820900fa167416189928d9b21ac104807d028a075c16181c510f1198e7728ba11d4d10a621482531d99184e2ff892c84a7184c12988a48c27184c33186a189121a841e583cd15991a860b28743078e0a1a331c1650ab2184a207c57b081e1d7a309c2530d4113fe7e28fc3091609c443e85ff0d9e10d415587e30d7220cc4f1425390ea13fc21482531fe916fe3178627048619ac83b85a5a39218fa129c6cd02ca10bc2d286db016e10a403c80070efa114c3098253091609c434f85bf0bfe198a2dfcf8d18c616fc0e486eb00f91df60b280070c26094c245827110fa1a7c15581db00fa080c1038b75124e383a129cc671f1e094c0e481e70dd70b0c49346db816e10a403c912b0b42184a2d2c7f10efa1b6c2d3842900f202dc37591290b4a17fc331844d00f202dc2148c670bfe1ff457486cf058618bc12b833f10af080c4d847f18efa1b6c2d3842900f202dc37591290b4a0594826848b04e221f434f87df855601f472846eb8dd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x62210dc15f02b221b45d68b8d043641f40fc81db14462e4210dc15f02b221b4403403b82be05644368b2d2202086c448837106de0fc40418009100e0cd40af815902b60ce40ae888b1106008401188ed11ee071c38486d7000200ec074894d167d2246403849311de3052403cbad171a09bc5c8421ba202057c0ac886d066a0c9c141821b02be0574458890500420dba10dd10102be05644368335064e0a0c2b2815b1136207c448880706da0fc4041821b11a70004384489b97ae249c5ce4891970a124c5e9480782b2056c0ae880711aa238c0748708900f057c0ac815b00421c2444880e911350bf60af815910da307417e804d05560b145e08b9912663012200c709100d0bf659682fd0eee1e445cc815f02b221b46028c1d04da0cd40ad907704861004002800905290bf60008b9902be05644368c05183a09b450e8c5905fa319c486825a85fb2e641368b8111a60bf45f048d397322e040908be107c2318a35dc7090d7510062b2815f02b215dc2008082911f057c0ad815d111e0084469496d805225a638d86f892cb25740c34963813230824b0c4e512ad257683f86e690bb257442e8c0892bf1f1c41b837c928f30144a38b1692bb06ac0db8be692b7437443b4959a10e20224abc9370871254e2b983350aee0ce41db81cf115d2126384884890c30cd4197858313c221824a7c6070b3a4492430c58b10c11f263e4878c929b05640ad81109297056c0ae846915610d661ac84489293167448a4947872a30224a2c1ab128721d40b74941921a1b9249fd12b056924f6143870909aa1e4c410804c91fb0e9489b48ad82be057447e88ad003e158a49bc0030fd524d62b9856d08f2056c0ae80c3002620d2486c7090f250ad62b282b48baf000c2eb49018ae615dc1d848e782b2057449a890111ce034c4864935926a293c06789a0926b034406689be924f12242498c8092231f6438044038aca15dc20181591232244452b80cd139121464938851187124ae1368275186110fe336843e924f214461f8395163924961be8923906e21da48cc3f918b923be1368c3091d70db400187ca91cb056447589a291c3057c0ad8bfa91a30fe41b644f78aca05640ad856d0222043c16284f6919f0cd41978339064e29dc0bb8b7890eb1c243b747e590ea1f9245dc87512f51bee43a86fa8a1321d428445db90ea176a207c875081d1b6643a86d8863321d418c40af90ea02ba17cc87505f108ee43a823a917321d4495433790ea0cda34fc8750d3d1ec643a87b08d9321d4364455990ea1562359c8750d6522ce43a908c8e6f21d439b47a790ea1e9a238c87508e114b643a852c883321d420c430f90ea0c3a452c87512e50c4643a83108ebf21d43af427790ea09da450c87521bd227643a909a8fa721d43e9487f90ea426243dc875148521e643a887e8dcf21d437346f990ea1be2380c8750e011c1643a87048ce321d4338487790ea42ca439c8751545202e43a880a8af721d42bd480990ea2022001c8750005042e43a810a8e8721d43a1470990ea1c223ddc8750f7521ae1c9885a90c715dc2b68ada90c309742d7485d837206dc5ec417790ea05da42dc8751401214e43a90b490a32c84594839318b111be23784730af1212e3a38a6c8d6f0e542da8a9d06dd10f61c8843c87cf0f7c1f342278342089c0d145218a421ada423c2330139210617485f2907f0a1411c824e907b20bc82084e91e6520be27284e31e7920561b3839c900316440bd47ff8afa179a3fec42507dd1fc627280fc8fdf09f410682808fcb25ec400432d88c61d020b0c16107222b441b6908718b60f144044297852e0cb2097c6cf185e1ae42a0851709f1030606080c70a4604ba326c4870c991f862cd858285d700cc17547df8fbe3c042718ef68fbf13a48a047cd9f4a13a477d47b9802e458a3cdc79b1f9e13a4784479b89c6139478945678a3213f2253c56709f90b2e24582cb01b5052625384a509860e1a042c081029202120cdc019033514a6294812e8eaf18040048447000a164c24847418c021122317d0770f1a421c04a44cf8bfe18bc31384cf05461a2217dc16105f51cce3008467088d1bee1ca8ac08983145c260853d0af1124624883608d9b00c41ef83d48d47138c2ea86a289230d8c24884488d230d841af84c1164d1a3e1c88bfe8ca30e9c53085c883d708940f54649824e07c230ec1ef01ed15761c981ab07ed014601c805089cf00d430e421b8c0e086a214c58d085112e62cd88d0825b028409642538b0e094a158c58710950a362c88756837b18040de41eb822e0c2c10741d583560bf412082ab03b607640fc81dd141606120bfc59f187505d626a811682cb03640e0907681ab21dc06a41358316051403e820d05fe210206bc26d01ed03560bf80d5026a035c128803702ca1e94428828c826b03542d1801d006e04d406b87a520e5035e06a81eb0b46180c04c80d70ca20aac0ba81651876230c38582b1051a1eac229847b03aa373a158c5a31cd61aa470a41eb81aa00742d181650132035c32882ab02ea04d461d8e6f051a1eac229847b03d6075607683df0df505d600e85a30412051400581d5045a05d431d42518bfe06c62c680a681ab00dc25c80d50f4a3f6206ac651055a0ac415b82ab09ca00dc06b816504da03d43dc828d0e021b9c121844d08a6) (ReplayFast.packedGroup 6 0x84429844d105500861d8802f0002007c20083df00421b643c9815b02ba004c02180c3089a214a021c01300be090c05081d917ca086a010c6f90e46056c0ae81dd008e214c22680c50486216c459804302ee00840118b6902e623d2021c82b02ba056c00980c301420264592404182be05640ad8041125200f444f404182be05640ad804300822232200c5ff007215cc19a83df079e07742c686cf0bce1004050846b016a111c31385b70c9e1a22200c01f174a039c2b2856d09f20134155840101aa13943dd8b6e8803233c59243cf8b1a198a1d8c15f02b616ec5aa43738b762cfa189c4e90f750bf624489568507122c4ab403f82be05640ad8991123e00fc44c40618266315c380400182b2056c1418bd118860a0c19a815902b60cbc19c832700c20004018811111c2028c079c09914ed018603080f3079e10045a340f382be056c2dd8ba5066a0cbc2b68339064e2d1c1368271168a2d742d08c3b0be62d64079870906262d0a030c2831886018412f83df08f101860af81590506310c1ef837305fa2e940ad815d08f20ec43848793047e090c03080d1019a227c49489c5007a27ac4c881d3034600148a6406182be0564436815b02ba23644748889007a23e40e9911d11f601844808b750ad6242a1b9c373076324441d844798e021f6420083b1986a17541ea815902b613542718111014630821b9cba50eaa30642ea887f02b2056c26a84e30222028c60342fd8aca05640ad856d009a245c08742958baa2bca141c565065e15b4193825d858e13f4026421b92c6306a0f2c84314c503ce0af815b0aee15b436b83ef16bd02ae3b88670811f02844a5405f8ae6056c2b6815d00be0312041c47b04ed018e27288a080bf11e405085ae807700ec2cd89e10ae60cd40318687010600ec2cd805f0712002400280ed003e0cd40ad8339064e16242e782950dc21742041c03b0b36017c1c48009000a020c3038860810700ec2cd89e100be0e24004893480c700ec2cd89e1003e180c5c0808f122a20d202fc03b0b36161402c403b80762a6400f80f280b315cc2b2912b010500ee00f833502be0564193803b00b209f40318b1b161e2c5c5848b29162a09b40d68985114e017c3834063866a0c9c02c803b065e0ce40558063171a2acc5c486750e120004019804d058a2e12047c59f0aca15dc24e84050705018e01d885d066a0c9c13e808f11e6018c6128bfd073224ac60d81c78c06167c0bd4063866a0c9c13e885d00c630241388c150732180c2cf8c0102f7163c2c1408f82be0574047406382be056413681c7130a229c03189ec8157217400f833502be0c9c0ae8b6d16c609f45b7826d011f22bc453802111e1016601d8059000a021e0f7880080b300ec00f8013001601640f280ab0f7101660af815b0dae00ec02c817b043609741418087011e3002141c08f1639021e0db808684bb023c5b8421b811e30fa043c03b010d05ee0af815b0dae2d24047c0791715021e0af815902ba022c44b8887019a1f9202cc15f066a0cbc19c8327161e2e345598b3d16c601640db808b1151016619a832f06720c9c5878ab307322e5201dc3350672073a00fc15f02b221b4596801f003602040fc803b174a166c02c8c290a2609b483e87790eee1e4464a8a8d0556234c0264083816a129202ccbfd171a166c0af815b00b22f6436b8b810b162d1460a80b5006209c4603848b1279016619a832704fa166c4f08c11171a0564197815d02ce092412e88ad0b8209c460a86030f462d6c24e8c0100f224d201dc15f02b221b4606815f02b221b4596801f00360204041808710ba0cd419c81cf03f200ec0bd81c702be056c6128bdb0de2077419e8059011e00441ec80370476306a0e3c33502be0564193815d04da09f44788985114e033c01089ef06e622ba0bdc335065e0ce41938ab317122b5c378403b866a0cbc19c832700762acc59e8b89006203a63848674807721740fc80e900762d42074c1f9066a05640ad832702f62d0437881dd04fa2d1c3b4826d0e0e2cfc4c280e9127505ee0fc803a81df00c4384408f8ed22ee2043c577067217ec19a81cf02be056c36b85770ada07bc2c885eb02f6005c1f7403b8062259200fcba5003e180c17e8b2d02be056443683350672086c1c980ef0f4630045c081c717be06ac1c9815f02b221b430187a318020cd41978339064e021c3c6803b011e30f424483b08077166430187a307260e5405a8b810cb200ec1f08bde81df2cb417e821b072a007c301815f02b221b42b98565066a056c19c81cf128e2144141888f0fae128c40f8bc5010e1b9c00080e901de2632043c15f02b241fc55b818707e2021a3ebc3b109121f5c234828e8763057c0ae88ab004223da141c851066a0ce40e7885d002e165c5c5421b803e180c10d82fd165a057c0ac886d066a0c9c14183b104fa239a1d8c603043615cc2b2833502b2056c193847b0946207c13e83350672073c0af815b12a623cc42e86d7076209b40db8c2487632ed45a2802f0bad0a0e28a801e843715cc2bb83b70f460ec201dc395072630943d18c1a803f2cb417e815f02b221b42b98565095200ec3bc87930436007c4958bfd04e2305200fc21b02be0564436801f0556076c0fc907d1819007e19a83270506007c1208c30803f057c0ae8493151a22c44828bfd003e)) (q (ReplayFast.packedGroup 6 0x17aa029c12700a512e62cd83a50b12172425c867f0996198a1afc71b215e424c01580dd0b810cfe1d2833e82b31b3c2c9835f079e05642f343b18b260ec203dc68b058a19bc005811700f622461858adc911f33f47bf81b71eb915ce44785731a15223e0d581ad1a6d185612488730e8e18520bec01702f9128e2b0856f09452236018887e911717fc2c6892c852317fc148474188ce1d020adc57f02b522262c48000910f049c53748838c02220a442c6071107164c00048818c062d6c2c1859f076d218e03c857f07df0e4436c88c0867f16241c4838707de162419f407f8a9601fc0a64861803a20062c4880087af181c000421b8b26119c300835b04360d821b5c39317fe0dac1eb847b09aa0d2c2268444851f0d842bf828e8fe3054c0a887f086e717541b9485d8baa0fe41b9485188a60be22d6c48711020dc446486110b59211e29e84fc8c9f193c185810e896f0e4425b462f84e218ba421c11b051a002a11bc2370bd512461fc803509220d8a165c271059520fe0038005106b167c24e882b8896111c1c5841d0a7e145c2648194852f0b7414b48298a7e106c0ca433f8a860cfa0b2c73d0f22059234dc4cb0d35197e2cc865e903f24dc21a480787222342400c97d13860e943d2c5430f491f5e2ea84e910fd019603281868ae3168c2b847b98ed223fc33747a5802a0d7c1b0841b06791d5e3ab839114c91d5e45b8f348e870e6421f470382222b4c08a46e1873206e40b78c2b0b6910fe137843e8db311ec54b834a8d172b0c27a82c50176045215ec1d903ae0b0415e868a8daf06b40b746aba0b609247ca469195360df2345c20302b9056e0ad844a8d1311a4561442b88d62b0a173c2e7018502f605e80c280cb01940144229845210aa340c5930c022812331c58911fa43542e68005054e259c4be42e385c6057232cc03110a51716161815c875b1804235828e839f08d42e28b3a81a70eb489b40d18d020652067c0d1019e23dc06988f0819f033406789ee81a3262c46f80d11309047e345811f039e08b455f464f85ba0c040ae45d189c621fa2e0c009000a05bc1a5824316e516ee4ac8a628b5f09d424980d88677119c19d458b8842211a2bcc6ab10ed15de7eb82491f6515ce7e881b91ec915b66828d0d049233e22b5cd011a32092469f45659d723a6c1248ee88a570b2441f44f79a22344c1c88d1689df2ccc1ca83991fc513060d68d16896f25641b644ab9012421c18c83bf06d912461ec887888f306ac4b2446f9e86138c7ac437f8a5610c4256837f0e250006050801508d20002236c53f0525100e2d180f9083a14fc0ca440184da0ff683e910301b507962438093000e1e343c9908721c207921f7c41b07560d7a1bdc44706f6112a1d8c60108ce00021b9c4e311390d161c88344852b00d41fc8294800300042234359836e0962000c00109210cfe0008690867b0004237433b80021d5a19cc00109810a5e000829682fb00040be428d80020a3219ac00107f90cbe000846c83cf00040f3411b8002046a193c001182d0c3e0008a3c84fb000455a41cb8002072a025c0010095087e000821e84bb00044fc41d3800213ba0cac0010af10576000833e82b700042be838b0a7e10742238195095505661188b3a81e7175427189da814b273419d898280bf424c439400180be0002047c38d06c101662c98828809b0fe48c0403f80061f2c1b5403b8b2e221200fc49d151d00062b2832f0ada0c9c12e8001003e004401f401f8002023c13e804d089a00ec0798ba5003e319c6298bc109160c3a00fc0f3174a249c3738705210e437421a87b3003e2de2026cba501e615cc2b2803b0952056c02c804d0556007c59c80a5124e1b9c0ae90870f6502965d2803b01e6319c60e8c5317822dd4052887c80b3181c221403b80020054000832f064e056c02682c700b20e9401d4059865e0c9c0ad804d058e0004079833505020ce40ac8597010e073c2d1801d223a029c02c838b03a62a7c35884b682bb03cc5d28b6f17062d9c3d28b7882b30c9c0798335050200042b98565067207440ae85a302b1057600083350672074419380f3050215cc2b2857102b305740ac808f0949056619e815882b7056c000433d867a2e920aec85d16522c540d68b1682b32e940ac815d0e050cf619e80d301a2448219ecba502b2057447b80cd13150ad62cd891484fb007c59c41738b1e2e82079c0f30b1e0002079c335064e05cc13e8ba50ae6159419e82b5003e44ac2cf84a301e62db45b38b7516f21dfc5b7433d811e000210dc00706b105ce00085a1011e24fa0afc49d01f103ce48c85650aee10145d2815d11ca100c06980f282b715942b6808f09f103ce0678902807f0fb401f405f8002023c04f84f68083028404b40018ada15dc000804107dd01561ec8852808f11ec3a1404180020034431833c80030004621403f82be056c02a403d89121d0a010c7bb17d2042a000c15f02b6008401e8373007a000419a815902b60cbc19c8327007e207c47080f2807f05640ad803e807b00040ac815b007a027c01fc81f09ed00f60108001003e2d9c1ef8031007a07740bb8b12807b2e94000801f16ce000c3e083df007e00f4067827717820d241c6803a807f010401f403d82b6057446c815f02ba23e401e8888808707741e7402180020ec4017840107be) (q (ReplayFast.packedGroup 6 0x1d3c3b58833215e15fc03c8617085e111c33c80790afe111c1cc838d195611ec12f911d093a2a645be8cb5055615fc138863d14d221cc34e86c10d7235ca30bc5851b920ecc34583990d76183e1d9824902de1db43a7876f0f7e0d3430b86190c1e0f1438446bb88a632b2345c24902de1dbc3df8349049205bc857876f10e60f1410a46798cf209b41388d951b2e12746ce46799ad635946b4826f093a1a2a21fc3b30b0a37241c8843f069611342ba824900f215fc33c856303721aec23d844719591aee3e4890e8cf30ecc2c28dc9072210fc1a5844d162215d4124825f0cf205bc3b590870e9216d4335866d0d7601e42bf857d0cca111c6e346bb88f6230233cc39100f215fc0dc8cad088e11ec45283c50bad10fe3db83b38b0a37242be857f0e161c7c1d98ca486db0f2c1b643b38b1a15f42bf870b1b2201e41cc843f22021efc5a980b10aea11346c6844708f622fc6c5849d1ac6364c38483c5076510fe2be857f0e1616346c8843f1b0a0e6403c88390d761b8c6c5857b0de611ec223844d016212f433c87c08de70e6445f85d70f86424c1e28b528dc701e400e815b02a6358c23d87f71b251aee1cc858d0afa15fc3858d911b1a15d422987bd2126437421b86f9079a21ca33cc3cb000510fe1cc81b7087e364c33c8779031209b46b14679873201e42bf91010f7e02c42ba844d1b1a218c223849d1b1514c62be854e82a701e40a9449198162a3222ac01b22f1060e1fc8182871f0054234849082a712740ad415188aa0e3c1a540fd82a2054c07e445b8d7619e41fe87ad0a62116c01a864b87f217661c988ea8a6314c400e85d90d761b8c1fe87ad006a22f2298c079057a23343b142bd8cf20f7c29882bd07fa1eb401a801d0d76176437188bb0ede22da15ec3fd0f5a192c15e85d911761dbc3bc873c857b19e41ef82bd0a631bcc22d42bd8cf2233c1ef88a90c9619e4464876f02da07740b783fd0f5a00d42be88d30ae21d9c298823911b21d6c15e8769038a21ec46fc5d520cd23661fe87ad0cf21b8c01a857d02161eec1e3887a91a7097c3b385318c9623243b7816d03ba23243c985308de70ff43d680350cf20fe413b88530006234c3ee86f311ab10c41e848d3806a01e42bf82771536214a467c57d034a23243c981a104be19e41ef83fd0f5a192c3b3907702d205dc35d48c987fa1eb4458c0350e110ff61fe82db0bb10ff635d83fd08b6006c45848bd90ea22de32589a503ba076415587550ecd22c603c800b001a1d8c01888af0c950ff61fe867907261f2c3e08bff0ce122be37c86e7215e41fc25948ad8ede1de425947a590ea269239ec4b30d7716342c28d388c93003432443fd8e1a1dc432582db09661762180c48b11790b8e18082e2810b0c94042406b88b21322034c5950735019e03383fd01b629ec39e806b0e09019e03387cb06e201b403486ba80cf1c34620806720f914a600e85a3070e1e941c440c7802a15fc23b8907018a031c315809f07da14a2455c26f0e29041e1378106914f184431f43a38746125c1c4423392d200aa042c2330109226e2ea875e912f0a945df40798b1e01e2437c1a3053218ec19282808b4b19b424582710b4a277a365c24904de0a22198c331056e246a03cc0a100f1024e0498e7c896309bc43740938da6065a03cc8970d96226c456809300f2227c4538249013e12c4795409387e222ac2be800901260e2c23d8079115e027c79548af8d96226c01a84e5050e225a456c0791d85024e03c8093203522ae03c9022915307e40e546cb91521b2c44b48a980f2229e2c88f808d971b2c03c8ec300f2229c16d8fbc914f1b4c44fc58d205d226e03c8e44896300cc45984b10215226632782150edd17763b885dc912f01e47f4488784de06b4437c979121d205613786968d97161403c90268d33138c40a4517a2360d8205ec0bd01911326124864e87bb1a641ee86ca8807145c2648402907f005450b423b80620f7c11d47ed87220d1454d836e8c9f06e40b74541864a193a030c03300c104be09781e889eb1fb42a0407b89ea01ea2b9c1670ae51f5e01b87d6823f0a9c08f45d18baa174210ec21d0f9d1fc601b87f088070074201427b813e09ea340c09f110d014e00680528cbf17f432f456788ce1a0217fc2ff157514fe29f85669053161c43746278c0a20fa2cbc51910510ba633d85fd0b0e189c174886e89472e8c0e7421d802e165c092821d0bdd0cfe00480070b360cfa19cc4a306712156843885506dd222e78d826d1e15215683f873b01b200940c4481592b610e237ecee31ea240bc06a905a8d7b09bc1388ea68a07140c665443d88a610f2345cd7104da36b233fc6cf0c51151625788148a8339e41378e8883a7074c50145038356389a212c9310df90c3618683010d710dfe2a2885485cb1af42a086b88547140c1bf41e9911610942ff858d0d9e189c15181e8846308c42fd41e985ca07a40ae82c30d72076c186804a845f103411740d181a217ea212c58d0d9e17a42ff8627084a16dc8924425879e163436785e9084a26ea331c88f1a4206b468344a793e215ea232c53d094e12a213dc4ed08ca111213cc27b04f2057205ec0bd088d154e12485530dc917262c8800e8b830f7c55e44cb80621d7a0fbc01d012e002a0e7c01d0b46067a07dc59701f60fb407081f7039e) (ReplayFast.packedGroup 6 0x181c1c885e50b063d5c21ec60f04921dbc36b4347868e10b61ac844d08a6103e0f48f5686b3103c1888853079a21c21a3c27f1e890c0e0498f0d068e10b430b83031e523c9478a81ad00e612c4796430386b2121c33685c3087a09bc35083031d0510f678d843d1e3d170e2438671114a1dec2e1466d83d201cc22686f51e350d662178f351e2e06b42588f390bfe07a409782ab06b1185e7798ef91dea121c375442d868e3bec2168f25090e3c5413780731e5a136412485ad0f26185c144442d8b0a10b433684871e3a09bc35386a11d0e114c40246a78bb63d42336cf391e2e114c353442d885e17fc0f4812f05560d640398f1c86b3113478b887d1cfd010e1ec804280e710bc2ff81e9025e11341558072868f054c1ac8153068e17942168f331e7e3d0c78c81ad0722092436f442d816a10b426381ad0722183c3bc8819154a29cc78f44c79e963c6c13782490e8a21240188d7a885b3cd479c88871e2d0d3e79a8f3906523c5a1a3cef91dea179477e83471ced054e13f8f40812710b4049834f02a63c2c7778f03098e179478744c78b4a39e20a9c15306b33ca477981ad1e2a12c42f28f2c82a7054c33681ad0bca0d64137856304923a1c3838745098d0d6678f845306b2339a336c5e51e363d2c2298249101e3a0a2e1cf1b09b23d2a0a9cef902a6179477e415382a639da049c42d01260d3e77f8f111e9a3c8474486d30bca3d5a049c42d069e3ca47798f051e4e3c5404980b4869f10b41a74491835a1c3a1a7c72d0bca0d3c7858f0f0cda3c0c12486e119c90d3e2f2872d09220d3c13785c2869f3c6c78c81ad016a39ec13a834f0732339a248cf4b035a3a1c13a82d515c61ddc0ee879109223c7a396ceef1dee3be430385830b1a3bf4778874319c510b67a98f2b13c210b477d8f0d0b0a3d442298f1d0d4f09bc12484d90d4e1e2c360884a8b9f22c470144c7806235fa075c1f501d6230a216c71f1e810cbe0d5826f0e1d0ba60d5870e845711dc0f441c3889a07a2082c243085a2e7a068c67b0bfa16242d0801d139e03443288105093e070c263832f05d1073e00883ed10c9034600e89c3139e150c1d285a30b26073c2e685cf0456107c068832f07d20d6a263c5a104f20574263911c8c5b19c44398a2d0ee21cb4226862d02dd0c561f883148d5b092435643f789120fda3dec487072a2bdc45f4555890e1552349c48b04ea2a8434987790eee438441b88a715551ede22187e282a7122c13a81528aeb15d45d58a728c5f19ac221442d889a20a2012c24904e2124c4ef862f0ac61e34012842c8d2f092434b47ad87260d2a36fca73185605ba2cbc6050f45021e00980868887421c83f836f1696062220dc95910490e6e2c3839a837b0cec22181bd0746165c1c54387893a126c24b859308ce131420d8194836318040d84335866a0e1a331c49d075919861d2883e85bb1814331429f8b0e1f820a7c59904fe161430186cf0cf6053c09782530b9e17e414b82dd053e198436f815c8dd70e4445288590dd617542268efd03d23c021ddc58d1dfa3c042ea83bb1dee1f7c45c43bb8baa12dc2bd87bf1012421c03c857f0fda0efc44d43458af61efc43b90dd08a610dc1a283bb096d1e563ca857a8edb204c4ab476b8baa138c4464335892e0cd23b3c3f91c091d8e22687a886e3122c00490870e7641fc1b883f1014908760f7821c8b5742bc38684b280b7004402d451f856e08fa201c0a10805056e03c815a870715841c1428f802a11a414745198a32147c2224427884e16aa28dc4690a35110e23386010885159e002897c8a37028422244c58b26180426285250a36159a230c60100010fae23083ea88370e841b0835b000a106c4e5475b803a102218ec31d01911d3e003807906c1086e1d2821a8e7b0e9409c47398b36278238fc59b04fd1bf630384eb14351bce00b88428dc707bc3e746d98b1e0f5a35bc6050001100e2d184470806112a331c5a1192e1274201844689cf1224273412b82560b5a1dcc663111e1adc0dc8fba82cb11340b243838abe14f41dc83828d77017c1a446b78356223a34ec1ab02dd0a9614f82a501891a4624387b28d171bf48064679806e00d46a54403803a100a1a3c2750926257c46042598e5a42bc1cc81b9068e09621a7c66d069e16d231ec5d50ce1186632784a1894222fa30bd0e10f2914be229852e8c1f01e42bf91010f7e1b641b7455583721ada066c0cd1b510d3e03c857f1032205c3df88370d220d2a0a9c7f90e720df2066c58f1b6a16340a980cd069e15546cd82db006a356a1d9c391087d03360a9858d0b0a37241d9834f0aaa366c00186f90f961c6c066801d1ade36f465988c1072206e446d40cd8dce1ca437c871b00061f0438485851b92054c1a7858d0aaa366c12f857d034606840fc81a50af632cc1cc8b5300560b6c1de8d5b00e203346b7455584da35ba1a7c5851b92054c2c6834f1b360ecc177c2ef0b7d10fe1fc803511d50d3e0a9858d19660b6c6ad8035076616146e482150ede1e4c1a7881c82a70ecc2c28dc9049210fc30781b9035a185c487878d0f1620cc2aa844d08a6329c65680790afe111c23d837d195600740a98cb48c2f10fc2c28dc90766183c0d681a50372097c65385711955183e30b844d0c1d185e2c28dc9076610fc34582490ac605bc3b687910dca)))) (q (q (ReplayFast.packedGroup 6 0x1b34404907f0bfa182c2f1870f0422097c0f186690f021b543cc852b0af113d62ea84e30af61f6c36688770c160d6478d8d7b089a116c27a88c28b9b138c2ea8099101215ec83f87db0d9a173445886170ca635e436d8df68c2f358436d8dda8b9b35ec00688b1212e37fa280cf231e9e06b4745826d0e0e185c3874355885e3c043ef858d1de2175445088770af611343ed87970d9a0aac4618d74843310bc78087df04323bf2158c0b104e6024c1aa8ef31e62175478a82b11e5a0924280828885630ac47984355816209cc04985cd0b5618e427185d506a918e627185d5013215ec3ed86cd113600d445c8e030db635fa2e6cf55056317542bd880b21c2213417c86c3089a11ec158865f0d821b5435145bb84da0ba21a8c24908a60d421aac5bb11720d522ddc8b91e7116ae19a8f588a7f24dc5b543bb806a2172139c0b1012609cc7798f310baa0eec79481ad1e2a1c3c280c26d1cf90eee5628f2684e702c4049850104e63bdc7a38f3f0baa0eec1f98f3287773cfc0bf8f431e3221cc12490af0dad09ce05880930c0a30ec2c1807906f60eec13985d50a7d09ce7ac8f231e7a09cc7a7453f84c6202443b8873210e1e44849886308b61e141f08f1a87773bd41dd8ef88a032b147a0438390ee1e441f08e8086f712743028c9706f6111c1c18ac6816302c479544bd9012140443944a78722129c1de84bc894f0bec131443d866a3d2a058c43d0161014601a803100a219e221ec359089a114c0f48f5086ab1564743434f889a114c0f48efc8163024c0a980b11dee3cfc61d8f431e321b4c74040b19e56024c0a98efb016202d461d8f491ea23cdc78e8273872210f2131c0ab069d02c604981531df602d405881971e5239f43698f148163180c24e8079088e113461d82630cea1efc0588cf084c73c6c7a58e830d5a33ba0e0c3a50baa21dc17c90dd089a09cc00288fc8127024c78640eb894e21fc23d84d50a35024e04980eb03823d6c77f85d51e420d541318f4c86ab3c8429f83548827113445043559e8a3d6c27185d506aa104c23b916688270f641f68d8100623104209453f9eb6175430a8f57049233d412dc1ab0ccd070607580931df6070412d842f0c1205ea12dc25b0e7a14fc2dd84870b5516ee2ea86988b5733ac2ea8139071a0ba42dd826f1e2d14fe79e8cf71e4606ac32684b9871a04e2216c3d922cd0cbe3e185ab0f95070677d80eb01260704197842d0baa3c8c7ac8f4f08cf1b4c745442d901241fc21682d50ce21dec78d890f1e950cbe04980eb1df6070433688830125070619781c11e8e3d0c78c833b8baa1b2a0e0ccf10356028400a883f08d20e3419d863d0e421dc401581c102dd0cee0d58f2309623d62197c6151e8e3c642ea832f19d9086e1d285890676119c10d89c30a7e0d6a110c5cd044212e450a44c588ce1ccc3a084c5108d1856300888887d70fb41f581f5118601dc2f740eb81263bec30a80eb1e9a04fc7ab81ad0b1e05ec32a8f210c6f09244a144c7849200c442440eb812605ec77d86150d2604fc26381ad01d618e431b40eb8b1e03aa349c6151df6024c349817b0c0e3cfc7a188871e311a4e09f80928c2b3bec04986150b1227848928f571e42092432a894519e919560188d8101d70fb4075461581263bec30a89e119e2162432a81ab1e3a12c479c8637090e073a32ac3a501c218dc67881ab0c731a4c2588e7a8c6f3c7c6798d7f035600c44ae8aa48c2b0e1c67689e11e863c64246c24910290e1e2c483d6849f181c0bd41bd870e06f2049c0931e5503be4ef8e7c8127024c077824f091a3cec7ad85d50ab23a2227ac2ab0f2d12367ad84e30baa02642bd87db0d9a360400688b1212e3812127c09301de10bc04c824f1e261e6c2ea83791e0e15ec3ed86cd1aee003484b8df5006a0a0c73c43798baa1232127c379012603bc127825a84e718541c4426787be00c4046424f89ea10bc2ea84e30af61f6c366863d0e1a21cc85791250c12182c1278ca319ce2894461424f83560ba434e89a5154a149c133827305a2093c1088bbb176e44ea30ac47b0d8513d626d8f2304de0ba467b4379812603bc2178eef0fbe0de2246c4870d310de678085d50af61f6c3668d7506f23bc210cc5d5117103be04980ef1dfe08647a243f3872212ac35942199eb6175478882191e9a0b667908263901241fc3298e8884333d6c78885d5224a18043388f571e421dec1f08e8881df024c0778f131e1218f43bd8eef1e0608643008f0f13be39e210cc5830b1a13d44878f0e809b0f7c02641bb8492175443990af02e205bc10c8877109e098c13583f303760b6415786150c6e1a921f9c26b04c609242ea8873215e05c40b782190af61efc0a89101104a1eb42f0848d0c72115c1f986550c29183e510872481df024c077860e8cdb3cfc7a381ad0c7a1c345508e808c1f183c12dc25b0baa3d3c79181ad04de3a2c38386178e8a00c448e425b901241fc21686710ef61244741825b1e35183e78085d51de209bc3a284cb1ae903be0498f4109b63bec338877b0ee2202483f857b0b0a160c300842d20fa07e43928f1d0b8609240778d7e8b8741e410b817086d70fe41b5442d84de09d473d434787be22345548710866b114c1ac430380360cd41c4409381260c0c79d8eff1e223cbc1a38f4d0b8610b47a245c39e42) (ReplayFast.packedGroup 6 0x3802232c3dd076601342c480251e023bd46f985d5071d0f760498145031607145bf828087670134430809284d7136c1358e7f07663cca1c1ceff1dea39dc77c8efd09262492167ce071bb611946fe4085803a02120f1c1e304d7136c10ccf551e823a1410c8e0083c73cec41e8f331bf600d41418e7e804b00940f1804c815737fc0558cba804b101477d804d0126128478e8025027e3d447a48f411ea604d41248e011e6e0fe434890f30b5a1f0c3e384d704d61d1c3c88a69047e0b3c1ee40259e3a04fc15484a70492009401a83831ea500967028ddb1bf6009465d44a79eae3d0c79c8e03090e09da250c24f0099101602681e30126013409f84ff04423bec2028f1d0b1e02d47a98e851e8216947a4441f90ce2112202c13f1ea1088600e8221139e270c20f8543080911be2448698887b164c23b8139120e0e341ec90fa886b0284262440f890e255a1d9c82f066d0d5e24586c28437086c0de40b181623bfa1a7c9df0492334c3278e82868b128440e40b1803a0332026cf2b009a024c09a80b1006a38020ddc0030f961be4849839117fe1d7a058c4db0ebd01360498345009a144c1068e0107663d22026c093009a0d140dd8efb026a3cdc217817f087a02c43548f5908de175418a40b19e4602c478f41bb9df606ec79b4345809a0d5c1a78f2b01260d142078f5b0baa138c09a8e050ece00d444e440f86f23d521a2c093086a3c841a286a11d110d161a28f4d0ebe00d41548e04868b0bec1a2844d081d10d6243843504ee139c09a8dff0722032c29784a689cf0aa46fb86a11bb5129e22681e91c0510d624385090bb6156422681e91d0d0d3e1ab804d01263bcc77f834f06f23c021a7c34f090e032c21a8ef90fc60aa484386911be50d5e77d83571e6d119e1ef888c86af0d5c7954315913a0c544ab437b849208542a74357809a06ec049846709fe026400e837b013217441ef835688cf13fc26d81a11c0d1196271833686e70dcc18a86c2887b00d443386a91bed0dee01a803108c906ee026809303761aa478e41bb812609447a8405187be07740bb404d812601340288f2706f63cfc0dd8f33072210fc1068dfc83770144049804d1e3206ec77b43a7849203321bdc5131e8e08346fe82d7806a226a0ddc01d02fe13fc7a18dfd032f0924458854e80a3024c0cb80511e62175416b857b116237e400c8085841202140a24051832e024c02682d71df606ec1b286051876160c1068050837702841bd8f36832f024c02681bb05ae3ca478a8ef317420b6c6fc8035074e09240cb43a79de6226467443858e1214c216bcac5009906ee5628093174201e416e82db1df630ec79b805180a206ec1c8884511d60ef442d41bb85b637fc3ab843e82a7028416e404d9e8201347a940cd90ee19c43c887710a9901367958093009a054c77d80cd09b6028443b87910af644047a4843d026a1d5c516844d070a180416b83a7037511964668d4a887b3c5c1c886b311a20f7c6fb86211af10e162248465088d0336026815309b602840498efb0af63c7443b879109fe03343008e8505af277c2e740cd803a160c1a380cd03ea230c19082d682a7013404981531dfe3cbc7a68f210c0e17947ab858304920e1479d8391087e0b6c702438580f20074298843d0e11068601a884482a7024c2f286070b060b6c1c28efa81df09241584085810a18ea026cf4102a63bec0268f2f1e6244943008f2d1e2a18f43bd80ee809b06840a98efb012601347ad85d5224a18047908f570492024c2bd86710ee205bc0d28145116238121aac035042901368928601009a0d520ddcf171e7239fc6fd824904e200d4424404d8baa169c0c08f370af618f43ed87710ef63c745e48bcd1ea209240dd90790b860aac10488c31c0201346be43559e46136c43b879106a90e9e6698ddb07f217820d0cf4101263bec1d381a0887b0074018843c83430e6c7ab8f21049213fc70280350342097c424443d919a36020d0c39b1eae3c8412484ff1c0a00d400e81a1034a250a209c601053d0e9e77d809309fe449430083859ea23c747008249006a0e0e78e82b11d090d5e4668d7c86ab3d644ef8e8a86071fec40442f9916215ea158c271109109ce0ca83a70605098e27185d50ba20f6400a8413024907062c786b68163114c29f40939e1a0704131809301623bec13984bd016109ce2ea8f2308ce3d62058cef91e963d3c78d82490baa0a244458e82812702c40f1809284c702c404985930709086627184e683c7180c0bd40ab815613220e0c2190162024c0f18efb0242070413985d510ee1e4413182f9089a3d4411e83e10556230c27185d522ce0f644468d6084e707041318f5909b6092411e82ab1186360c0ec803103ba22ca131cf231e2e17542ac8e7a8383098c139826d03823d6434b8cf684e70704791426383823a2a10cc0b10126078c10c85971e8e3c642ea812107063d0a10cc5890d6e3bda0f1c589225502c605882730562078c10c8ef31e523c5479686d31cf9086610c8355087a0d5c2ea88730ce2098c8498c41096e0efc5884357835a3c8c7ac8f3d08a60924253835686ab17342d541e381620ac40f18ef31e623ca478a85d5101241fc3298e7c83c7024c2fe827301620ac41aa85010baa138c4398877215e437427a81ad0dae05b4361847b05a206b42ea857b0fb6)) (q (ReplayFast.packedGroup 6 0x40409d8ff5050e08fc3f487a9095a091c28784950fea1d84054406d811e396c047806d006e039c81d81c70156371c6d2826f10921c24124879303123712055c1c71ffe417416c8d2e811f01b401b808f0b1e039c38487050f2643746dd81c7079e062438290dd0e1220643c987a90f6a1134055824b09b209246e688991969092e6d38dad002a06b41ce40ab8e121de40558daa831317fc09782ab1b521fa46e8408f80da00dc0478189038e08ac1258e6b1cc638dc4438e6c849724dc1e741899ca2023e036803711761c143bc879321ba0e3c0e384e5079e077c04782870f5202ac26c8249128625140d68d3a81571c143a580ab035a06244a182430472005418e40aba0d202ac69c408f8e0a43741e7874b0fe21be438d88bb10321de42c783fb0f52113404781ad0bc6250c0fe81fb0496093430885b50b62105437789d6811f345c0d5808b002a023c01443fb8cea401a1e7c7a90f6a113423d856711f90e3e01b88bb0f260e3c0ef904b1fea0f841248943035a3b2a1cec41f06c10e3e45d87930ef2163c5ad87a9089a07a41828ff509b209244a28d2c860b3fdc82880ab1a550bae2ff812e80db01b4811806d1b6a01b4722806d006e22ec3bc879309ca077c182838f05d60f841248ec1035a250a175c7050e963f9c75685e305d61b240fc8216871f40a47f586531d890c160ef858516b60b468178fe9049213644a28d24850b06b431b40fd8bbe2c345a9406d80da0b446e18037050a0f6407e87a905e7113422981e91ab503f607e870521ba18946e742d187be0a141688e33006e1c244298793089a07a472e83e11bcd0b461ef828511760e3c3c9844d03d2416c7ff83e11da50a1601b823109ca2af4429844d03d239aa118c4e5157a039c1c7844d045f07a434540fd81ce11940f4858d045e1b3c23a83cf0bce03f427c422f88ca17941488c2f0d9e0f3c2cf87ff060a1a5407ec561046101b601b87090e0a000c3b7874b0fba140407e806d1b72393462a83df10a6216c1e8844d096a102c1fd81e9207a115c3898753045e09247f8422f928a1b5c1ce406d806e1c1486e806d0c4a36f40efc76303d101b601b87050e9603f400187dd21ba1c243bc876f07be196442d83d1089e114420587950a6614ac4a1816d030e0b440ef806d03122ddc1798285045d01b607e87e505e60a1403685cb020208e460f452b8a66102c0d681ab0a8a18c462f872a8a0300dc384879309ca36e41ef88531fe2070c81e83e11d9113d630187a2873f0e7c3a9876485e309bc17844e795d2057419389b089b73b540908ed688633f9c1b68e2e863b1134218831c89af1134263c1e91a711316137884885b306ac16c44a7835617841c9806489430f044c1900088cb27842c0857d03d21b3c226838f07b20f3c3ff81dd0b6e24e4459445981d21c244568cc8887b09244a2443588b205c220fc38d14e50f762cc904c876707742f543958e1222aa1c7c03310a50db601980e885b309bc3f242cf871e3d4a14cc0851e810866404907f0ca6217a0e7c085004a09ac77d81cf1e82078c78685a11ea633c424385810afa06e42aa87bd0c3219ac7a882430cfd078e78685a31e6d073e1358efb039e078c67883950bba19d43e5836d0e11073e78e8f3704d6009477d81ad0b3e3d4c2588f51039e08ac79541cf804a09ac77d859f1ea609bc0d684b11ea207a4226861319e102c600c84088127160486e87ae810b009404285a11e1a0b3c012808509b6167c13585810afa3bec404907f01260fcc05840939e2e194c73f40859ea60094167826b1df60b6414c809309b60284042409389b6168c78181cf0125021643985810afa021467583990372096410c42d9859e09ac77d84db05b206b4404907f154a3c721a7c1ab15410b3e0128efb04d60b3c1a78298871f1684786434f81420d3c79b8085070706ec1e583c515a10d3e2d18f0c839f073c67242cf84d63bec0268f1d1ea21b4c74242998b0215f4058426b80e63d22049c5810afa168c04942198c5a3ce20e7c873215e16042be84c9073206e43168f0e8163000479540858b0215ec17d9101089a111c23d88bf19e101ce012859d1e1a00940428efb00e6136c0f140738b323d4c2cd8f370afa3d0478e848704de02c47958073039e3d442638d7c83c7144467840b18aba33c2055c1ab15490216012859d010a3c32049c0011e09021677d8025010a16042be80010b323d4c26d8581101241fc0508f2b1e3a0d1c137860f1af90216012859d1e1a009404285991ea5021677d8f1d009a3d44124881519e1013623581e8804b024c042804d026a3bec0128f1d09b615ec1aa80ab0161013601281e30126013443084db026a086479b41e3809a162435b8084816330ec7014085804a024c05880851ea61f441354085804a02c40f18093010a3bec7a984db03420b3a10dc8b5081102c6049804d004a3c740f181350162086c14c8f3b1e9a38143b38cf5006a1bea14cc4db086a0a6210dcf011dfe3bd46f98e770baa00d41fc8271087a0e0a058c1e31e3a00940268093010a086c77d84db069e107c12480b0869f086c26d8299883e21cc43b90af0f220d3a0f1c02507660f740f183dd004a0a647ad82d71c090a6623283dd0766013478e8025071d0a0614c913105010e3e2c4861509b621dc3c8838f1cfe277c79c438f871e) (q (ReplayFast.packedGroup 6 0x7ae0228039039e07f43b487b903ba07ac01a87a5195d07ae33781f903d622c43bc8bcf1acd07ae01a876903ba19bc0fc806703d60f046b5822587f200d41ac8003087e09dc3ee834311a907ae01a88b10e3222cc3d287790f26090c08381eb0e7232ca0f5cdbd03d636fa0a6cb5b0e7234c46998249029907f601680450072073c00187eb058a1ee40d4871903fa083c814842b03d230bc52a9020841f0f7c26b885283fb00b438c82bd11761de43c9810703f72d6c6a041eb8d9e094a032c26d00c906a63b481dd0f4905360b8826f17e50496162866f0a722e6c279814c808b00e40e780451c6d043e162866f03d61da2071c03d1d6901ee36785ff058a19bc17286b900f61a52055cc2f06fe0a42022c181058a19bc3b480ad03ba0894107830b021e046401a8da91a3222b40458727008901ee2ff86cf0619019e03d8a8e80cb1224033403980720284032803901c600dc22c80ab087e0e341fc80370e121dbc62087dd013213943d483d1089a0f640924161a08641940a8c0791211038e03280e3006e1162071c03900ca038c055836d0f52113404c88b10f261de403c80072086409c3a78c03020e0e84440906481c701940558065006e1c043a888b110321de434684e50fe2038c03087bb059a05440d685e305aa07f40fd826505721e7c37684ba82a3019480240e391621de43b7865d1d65036e32b8aa080cb00e4050803900ca036c72d88a3006e1394207807916b637ba06dc3f901b6038c4168237027701e45ad905c81c7036c1fc80790ce604cc1258b5b2001036e1fc84e5027643cc047c07916b63b92032c03900ca023c01b807901b606ac384877901c60cfc7178aa516b63922071c0370e121de403c8e31154a2d6c72a40db811e331419f8cc280cb00e4047803701c608543c98065067e1ce42cd803700f244ac1684065806e1b9c38e80030fba08543bc81ab011e01e40038ff52036036c27287a9089a1d3c1b1838d07b201941e840e38072023c694833f1a45036e3c9877900f22d6c083903e811f02640478e4d012e38ca047c0991162023c04b88ad1a29023e01b8ff10e32119481e40398072058414280db01c600dc0a886071c8a00042c9808e81c7036c14281610072038c0a8c0370c0e0e4c00185d70f8204f623d8a970f59038e30388891c89036e142816100720b643038889006e3914373873b00061f0438488390ef237ac026868d1cd6054413f85991cda2a8413a84930b5e06a432080db01c621a409e428582c200e414282d9806e013404742858072058416c871f1c6200dc4a2824905090b660b08039198a00dc38f837519721c1c660428f849237b2142c04d1ca5087e234821f07ca09720e9c58f00010586019803900061b9c3e5871d20fe0d4414281d302c2129c1fc87b311a21bec23d838d075a0a3c4a282492051058600187cb0f66234423d838d051e34dc0b08d2283a700cc373907f0e3a000c3e586071112074c25387b308f60eb44a28249205d074e303803300061f743e583f90f6611ec223844b075a117c26a81d307a20f642d3861b0ad617dc1d988b2850b0d44019803906b60e3c16c86e720fe06ac55287090ede1c143c8839d0ca613241e7849d05090f3e026906e873b419424e8edb075a0f84831438f80661b9c83f8d370ca633721adc351006600e42d3835b073a166c1c7439d8dce41fc0d58aa50b4e0f741c7c0b5128a092422d435b8e3e34a21a8c03300061f2c01c835106ca0d6c3d988d108f60e3414784ef06ca13da1adc0330dce41fc38e80030f96181c4448d19094e3fa21a8c03906a20db480243518e3e3fd21a6c60705690ca6386877b020d0b6601986e720fe0b64329904285b30db47654285875a3b8a126cfe907be36a20b0c3f902c1092e249827514f508fe5ad8e5e846f04cc3624231845640f20a7c2ab047904ee1fc8acc80db0f644ee403980da396c09d803900da02ac01b843f071a3ffc073814f04531c6482d4189871a234209dc06d006e1c143c880e720ba3ffc137890f20b617fc7ff826f0fd2243c155812f20b5023e7318e37050a39aa036c06d006e1ea422681e91c6e1c6473540578452015a036c03900661e9c238876f0fba023c1fc843f09ca01b41c683d107b20c442268343024b07a44de8fe9204e0ca4817408f807200cc23887dd0f9609dc1fc8691087e13940368483071a0f441ec8311082211341a1850b02760494073814f011e1c647f4413b8b120d6a092c58506b640c2036c4e50f6100e601c803700da393409280e91cb1049601b87391cba38cc21e8cc68153345438c8d3080db00e403680a901570db482b40a98302161405580371fe2088c38c87c1207a10a40f483d907da11341a69016807300e403680a9006e03a401b8e350e321ea40e18e64815306042c281f501521f8427281251c7e00441f6823700ad049671888c305560d44729842903d20f642268870811f1c143a587f109ca3fac62482870f5212b48b2403980da023c036803900661c1486e874b0e121e4c27287f111860db415580ff02021eec09d81df0f521ed428784ad024a1c643f49029191610941ed8230824b10c43129006807300e40c0858501571f84054c58503ea230c3928a390d62083c2fc85e8811f00441f68763024900e601987050e961c243c9803909ca230c15587bb01fe) (ReplayFast.packedGroup 6 0x1140c38043035206ac09e8249012608ac76e413d830e05ac3848037039e19bc3b481f903ba04f20d4c039030e010c0498cda807304ec01c80450086102400d904282d71dbc3c98c0f02d501160c38043008a06a409d80931d8106a609d80450072061c021818120321b6c6d983b91a4200c421e870920521de4552817f2055011609d8043035201141ac81cf089a114c337876903f2077456584c6835300e402181eb0db637240c3804300623b6c06a8719039e06a410741eb8086410a0c3c13b0086401209dc0e90f7200dc0e7408f883225ac3d4404589ca00dc02281eb12ad012e38b90e10f0e04ba021c043025e012c0218187006e1b9c384907f0f26041c050813a8097010c0c3804b025e00dc3bf84e5081e023a025c043025e012c0c3803903be08ba025c187008604bc04c8037009507ee3f98200830f061c02180a11ffd061e02180391d6a07ec097807916b6061a0fdc04303f60cfc7fa41fb81323fa20c3d00f029b0dc418340a589161ed440887e307e21cec83f80a4825f027c0e74043808619bc3b4806703f20774097814d030e2b2c0498cdc830f2b2c697414d8072010c3b481dd0cde07e40a681a7159634a20a6c043025e1da40ee866f03f2019c0c3903b0b0a2b2c0a64187830e010c3b481dd0cde07e45658d3f066a348a0c3c039030e010a097c0430ed2077433781f9025d061e337820b0d9e139c03d825704a504f60c390ff02d504be5658d188153166c24d827281271a842ac407187960f14321404380860e1c0218093039e16245ad80370e121de43c980710e32041c699877d09b501c668a9001069e3ac2021c1cf008600dc38488ad1a45010e02180a9039e00e401b860700e2169c38487790f26346438c810707fa07ea038c8ad00e21efc09e40438126408c0e780370072024c02182291ffd010e09781e904861134459804310a501560f486cf089a01542f340a983fa1c7c0fe81cf01261ce40548037115d02a601b80a883fb073c01b88af1a51050600187dd07be1b3455488528127024c0e7814103fa139401b823f081e16245ad871920dd08fe01c822f806e16243d5870908f61de4117871916b60c12117c01b12f907f60ef81ce8283024c0a081ce83d700dc62087c10fba1f2c2728319118e2ffa0a0c0370e121e4c3bc876f0f5211340f481eb205e050437241eb8f5210bc229868a82830aac0ec81db03ba07e4462412f8b0e17fc367812f0c520b0c34184e6824f092421a41238db632d2049c1cf007200dc27280930246050409341238036048a093cfe309ea049a049c4e5006e10bc1a08093008a1134229822e834f006c4004141881e3fa42c48b5b11463ae2093ceaf05063fe2091c409006e22bc6884093812600dc38487a90ede1de422984b31a35024e27285ff053e07a4226887107b20f7c2148da280e30cbc412404590e23104188889d0fd61f042198367069500e601c81cf013e0112032c48904ed012e03c8b5b0e121c643bc8793020e407439c9034809306b4136870e808b00e40e7804b008a1ee4731404580e2012c02480450072073c049858900ca019c11f40658d1a01940188067015a3552049c039012616245ad8e6c8127162434680650246121c13790c9101221dc18182ab012618ba091c3cd079643ca038c071009600e40e78123024e1ee40258049038e399a093c7b91c9d048e0228071009600e40e7863304de0b14337876903f207744018123076a3992091c1ad0e7d01c602485890096011401c81cf00e2049c1a6859b198e44a40d58e5d0962048a093c0671c9901c602280490096162401c81cf00e2049c2cd814104da1da4895912903ba200c73841418b3616248958dee824f13d472a40718d1a0194018850504de41f486187790eee0aac870879109b229ac12181fd050a354a032c26f0e1213143bc8793048e2a9483e87e9034e0bb415d82010eb21e82025c1270072073c025806504ee11ec54787b920ad019609380490682011401c81cf00ca00d41fc843f116209dc257877909061b9c394866f0f7207e4038404b8072073c0228049024e05042c4804b006a22c413b877908f62a3c5ad866f03f2128476b41418b4e0d04032803507f210fc45882770dce1de423e84830e521414038c47920fa01c403782690282105c1cf404b91621de40254127824e00d402480450072073c458877900961ee40d481eb038e34ea0f5c66f03f20f047654127809201142c480350072073c45887790096049c2cd8719035244ac8948d44824f00d42c4871916b641441ee9128809709bc283404983d600e40e7804900961ee4721404b8072073c0938359089a012c1ac84530cde1da43dc81f903ba355c5658031041d049e337876900ce07e40ee86f11cb101260f58e45008a00e40e78049015a19bc03381f91aaa00c41e08de6824744ac72f40498072073c1ac844d0092012e006812706d20d4c150866f0ed215040254049808a00e40e7826506b21144337876903ba0a44123824504fe07e40ee8acb0632310438486f912ca1f2c3e087790e46069c5ff907d068609a46508b0b160e048c024429186b222cc13fc03105e509960568265066a0a14018827e850b1ce46ad427f83521ce466642659aa600c43b481dd0f4a3312125c44d06b107ae0f58039015a073a0fec36914aa14e20bac13102e9))))) (q (q (q (ReplayFast.packedGroup 6 0x15440a940f191be0bc473340cf95de0152034c00100d203a401a81ad0e0e24843af406980d20154300860b00ef116c2c14055800201542cf859b019e1204338870d00ee02ac067c0550b3e166c00080cf01e2054c70a870d0ee200040d6816f04922a9473840f19cce384c73288df0d95033e2cf8069019e03a617c80e58baa3e92067c0350ebe1754839888720e101a62cd88df05f101560008181085e04ec034849d0c0a01540748e351c7a382c6f085d5035a19c4270870f0d0a097c22386650cd21a6c072811f01e2033a074c0ab00ab01a409d800101d2000402a8153021638520a9c1410ce1042e0d687710e1a05bc329828e80ab00046f48e6904da175402a40e98c0a160c01a88b101d215ec2ea81631d3903a64588793006a03a422d83e1087a336a034c13b000201a424086710e1a0be403bce3b1c6a382c5068de080d301a4085892105f101a603b80690baa39a473986d31c3504ee09e813b12420be46f5413b8276120417c8e3682770004085813b02831754737413b80d20002085c03502c501de6f78ded1bba0cec6f8406984da1d7c33880310e1a1dec3a281071ab9015600086710e1e1c341ba8cbd143a384a00fc0a10281000600081530002015400f85a302f5007e000805500ee094400f8e37003e3ad4034847b006a00742d188b10dce20e4806900f0e6a0df41c6825f1532447403383f103f2042c0e7401f803e01a423d8deb1cd638542698e6c803f168c03380b5039e00740ad847b003e00d400e85a303d63a6200fc01d0b4622c434f8271003d01de0b09005000201543038161014e116c03381cf006e168c00e837b1f3501a6303840280ab00040a9800102c2015471b85a300d206c4737801d0b46175403b8e19074e39c203bc5d5003a168c03b8ddd074e37b203bc271051216e470a406980d201da02ac0ab0002168c0b0805500d2015403bc1c9003a168c2c881ef0b062e9c2f485eb0a4a01dc58c85f280ab06c402a40ab89020be202ac8b10f261dbc01a801d0b461d7c2ea907109be3e9200fcfa3036e41ba000c0011c4d003e2cf8b8680030004302859f0e16007a000c01f0156003c0bd857d0c0e00047de400f841602ac303801f001e04ec385400f840216541a080350d9e01540f48b5f08c6003c3fe42018c0e00d4458883902f615f47eb8fd9001e0a346cc83df10a61134223847b0d7a0df20bdc6070e1502ae01a81a90ebd007e7138f651f660804055801f039e12740b0817b075a22c43b78fd70992342a0bdc0370b3e1c642f28fd28157389c7b28201015605ec4428fbc82f708040558607041e3eb409d817a8157389c7b2822904020eb40f4843b015508a61058035041e3edc7da86f904b23412107c8b10f263a9c7ec89df1fad082e0b08fd0840f0ac4752420385ae377a100c1a90af622c471341fd87be05da0b0c161037b004c42141618b4e1c7c0b04125813e04920c3c57f07d505ae2ce851282bf027c1a9414f8a7a11b20a0c605106904f62cc8ac4825b027c5cd411588760ce201cc167007102f605080bc8183030408a8eab1ed606a4096853b04d504b622a86271fc209c414482491fbe0eb409e80a8822b030408a826b028218042c382b709d200dc2ea859b003604b41f8838b0152118c3cb870482833d9415b85d5047a3f5a096c037113904562cd801b01460454300813d105602a624b80a8822b04547b24129849221cc17b823c822b17547eb812d092e02a427680a30252053c08a412d8b36006c1c58389083a0ffc1d4827b032903060b08141030e40142d181bd003a03047cf8e69032e41aa060c01d0b460e8c0fe826b02d60fc40af80f91396126c4378321032a080c103815d177a225c0508015025a03020fec01d039b028c204414182c2061c8029067028209ac76d82b70626398a0a0d067003a168c0e685d50c02028c00e8e63006a409c0a089131b9107367cd8e631162418c0dbc2490a9d05ae01b816a830f3f440b0c161030d06a62ea8fda830f389c2cd8035030e226c7b541879f66449430080350e323f5a0b0c86102c209ac0c38e15030e00742cd8fa50352073415b83131d31061e01b81b7030e181430081fd1c7a39d46f880ef1ce507f601b8e37056e250473541b7803a166c0c38601036e07f480888b10ede1e4c2a6824920e107f601b801d039a0adc18981eb86f63b8a0e6c5d5006e3ad4189887b05560f7c4618da8836f00dc0d48fef036b0dec81b41a99fd20adc1898ec282d71754274889c82c3166c89280a305ba16a400e859b0afe18040b586510146002c0b0849b09e20a4c2a5917d0889061e2cd912482c3028c0ca84ed02c105ae3438a31038a15c209ec0a3027905860948702827b13b4196413b8b463eca07ac1e91f41036607a813d02c2027c0e7803902a23a64272803904da061c0b5848b0ee606d40db87b5055a1f8c3f5873b10661dec06c837d0c7e04ec535418780723e8a0b0c13d01ea00e474c809f039e00e43bf8f8a827b00e47ca413b897e073207ac0391ee9010e12b911a8073010c01c8067813e019a021c13b00863b6c0218187039e00dc0c085730e0d00e602180390276415a025c3df162100e609e818701ea012c01c40f5807204bc09e81870072010c09d80f502c105ae2458aa10eea1ed209ec04302763b6a022c8a112d621fa01cc13b0072) (ReplayFast.packedGroup 6 0x22c44cb83571c95037e05f803904d600041b2818d012e08a40918027119a376401880690ebd009e1ac844f03561754271887305d215ec43b85270e3642bc134826d04c24384427869d134a1b0c1238239042215e43228535092a1fd43a6840d01be055c01341238002025c01c8d490baa138c2bd87db11621b340918cce845309bc0ea8039072a00dc01884fb19ee244c65b418d817e00e411490390baa1d7c01b8031031a3caa13dc9131aa1099e01c8d270baa0be46614229817e09bc01c801f05d2348a05fc051017e166c13580010452025c133800500360d6413d858722520a042bd85d51fc238b41398eaa850343844588e2d1c560d5c6ef427b88a63f7471482731d51099e1148051017e09ec0d48001012e166c135857b119a099c6cf84e31b3a0cdc6b2427b8452014405f826b0e720d642298fd684e700d40b2422980a23ef2102c03502a71db444e408d9226329a028c0bf0b3609ac0008205012e014404685d5026a171c0a0803502a601cc03482291241054e11187ab0f8211ec076838d16f6374a046c26b02b600742cd80af0af601cc45889fd02a602340188d58811b15ec870837301190146135815b0002025c39c8273050a171c140827b00e61da40288dce85030aa4735427b8e72088c3d587c108f603b41c68b7b1b9d09ce39c82a90d1a00742bd88b1119a02340188d5a840b02fc2cd8205026a0a02102c57b116213fc722418d922636da05fc27304d6000413d828f012e081400d818d1c4a00d405f418d8036063471342058002025c1358fd103720e647ec818d0aea23347138fd71b3200c41ef85d10be23f6c0ee82050bc90a3e1398fbc84ff00dc384427b9a1609ce135827f02b6000404b84ff04e609ec2ea85a3050e0634737828b84a239aa143c07711be17fc831418d806a063213dc01d0af61efc87088b102c211ec21c86c3119a023401883c316a6355a046c57b003a168c04683df04f509ce135827f02b609cc142c5d51a7e09446a1427384d609fc0ad801d0002025c27f857b21c2058423d86c3119a09cc01a8031194109ce2bd801d0b4602341ef827284ff13fc1358d2304fe0a06722801d0b4600d41bd801f04a240ba13fc01d0b460d94057857b0ce208bc87088b10ee2390c40e816103ba11ec3b486c31c9509ee6ad82511abd063610a889900061be43b78819048e1f0438d8028817f1be400281b11faa0594752402983720e6440e8b53005216cc05f9081031909ce6598251196d09ae122820e830b09b40c2425982721822100c12120b906163bc818503f20802110c5890b360aa45d08739044109160008259048a00e4078851084b300041b28259006a00dc0188a45045e09ac4898d9684d7000427f8913036d096600082591f9109961ef80fc84b300742d1825884bb00c4422425980020dec82d85e504a703c43af4245800234ba11fc5d50af508f601a80311a9d0596138848b0e0a059440f422f83c60092105c32703b503ce01884e307be082c52480f28453122c138817b050e02cc15584d50262101a109c4e30629083e0008f94836f00d40188d5482c70c5c894415b8b461aa207bc57b07be0232078c5d520bd033e2cf80ae818300dc13880f08153350c2469070803f175481940018002006c00f80a88167225438240a98002006c10780a9201e02a47ba80f7016602a4060866102b5030605980f7000202a400d80c10b3600e4240857b10e619c4857870d096634441338ca8818302cc01c80a90902030475980cf1d75056e01c8481099600e46d78da7019f177431e40c184ea1c3c17484c0816702a400084ff1f6502a6000801b041e02cc05480cf0e3e104c0608e9b124215940db40c1815202cc067871f00d20302067cee504da1d141368163006237341778d928183000400d83af04da1d7c0188d9305d232d2059c0a90002054c7ec40a9818202a4059871f019d03de000801b075d02a605980c1015209c430e40a984e202a42cd8aef065219c407280f703ba2b8c0d588031a7d02a62cd80010036181c2c1832900f2056c41d847b015219042b484eb0daa148412e40c1842602cc38f82290b4e0302114c59b0002006c10fc2090502062a067c92105e102ce059826f019e0ca407b81dd03de19c407285bf11bd085e0188d88816700040a98ea70002033c13884ff035202cc35a91148167000427f827110460aac46186710ef615ec05987090062366c4ef8d84816718042c683ad08d611ec1388289104e02ca109c0010036083a0a9c5a30fa104ee0508408819f04ec137861d0276033c01c826f00ce03dc0f788d71df504ee00084ff02763a9c00084ff00ce3f4478680371a1608ec3848d990f26155a09dc00109fe3ef400a813b02a5083e05090bc84170f7c3ea86cc82c300742d1816101f108063b7879302da085c12041eb83720e641af8872836f191c33841b183720e641af417b921a2a320b0c41d22d22e4a0a9c60701421bf434484690c6a28a405e82e7092e314419591188277028410f411f8e8a374a078c133056e13a4363405580be0d2a000c1bd0002015401c8e150002015401c8e9900723dd44588779007209b438f8f9b143a3402067c0391d3102ae10982ed05920a2c0fd40698baa41ca02ac0550cc601a471b80ab00d301a4067859b01e23852085c0311a9903c60008deb01e2)) (q (ReplayFast.packedGroup 6 0x87c0a3859d00fa03b40eb82df0556040c0ee815d018a113407a904d10fa3b3207ac0af01ea04060498920818b0a940cd82ff0536031207ac8730fa61424857848919be207476f409d84121bfc43684210139020600c81a3031e0c240404089854e0a740cd408180320224040858b033d035e10480190b3a01f416f80d681bf3d544518ee681af0b1c191832503a2078204ec0190102162c04e89f3033502ce24580b302ea0a0a067c01d0b46128c11a8ba6816f138c10240af809e02847ba804f00ba019c77d8037015e385411187cb016e3e04067813d129e3e8c1ca8f64819f201c7cd40b7809e01743038889015e3854027805d00ce3bec1fc80371f361bec68040af9eea013c02e80671df600dc30380af1f0202dc7b28c41072a1f2c3e08fa3027a0fbc7cd40b79f02013c02e80671df600dc15481bb1f3502be7ba804f00ba019c77d80370c0e3404373870520fe1e440578f65020e3e8c3d18f9b143a09b474c40af81ae013a02ec0cf1eca01747ba80af006202da057c0e51eea3e041f98f9b009e04f405740cf819e03a470a40cf83fe00c407a40af872a3e8a02ec05d1c2a0fe401a804f1a023a6437386fb210e3e6c0c88589019d01767ba8fa501ca017477d87cd006e0adc44e870507e21d2c08081310dfe037a02ecd0100ba3dd47d280e517d62fb402780af1eca3a64136810b0062363c144846906ed042e1e087550e0e0abc15981af036607ea057c0af009d041601a810a81db01f4160820903ae0ccc11687ef0335035e00c813a816f363c0fa80d71d31013e0278f95016e038606d8358809f013c7d18f951eea3e9427180e11eca02dc07288b91f4216341f98f9b0b3219ec74c848904da1edc36140e1809e3e8c070820d1c2a0fe401a80b711d60e440b58f9a81c3013c7d18f951f4a083470a829509123a62027cf7501da3d940708f95090e1eac77d866f06520e540fc87eb0792013a076c0e11f2a121c05b82771c2a0aa47cd80db019503867ca83791f490366221878d0fc6041483b40b781c201e47ca8f751d32122405b8e1507f20a547d280ed1f462e845ad80d881db08dc23f40b79d323e540708079016e3d940888fa301da03942378fa48223053423f40b79f2a3a6424480e100f23e0405b8ba101ca1a647d240b79d323dd47d1827103ca02dc12040d99f3603647b240ed81b203b2070cf811f2a3a6407080651c29038674c84891eea017468080b11eca09b442a878d0fc6090483b87870d8610e41648efb1f4a13740a1866f03f2100202bc01107da03840fa80570e49022e016808a81eb03943af40ed96b63e6a063c39300ab2024843836f1536015205dc449089602ec22f80c681bf0c647b240db889a114c07a40cf8d6e3e8a066c0d91f35031e08a84a90a8e044205fc037010902be00c81cc8117022c33b86e6814f11a48e8408da2560e5a024c01d0092009c135836501be007406740498092023400e801b0ebe00d470f81eb1c4902361b2808d0ebe00dc117803112263662046c08d06ca1d7c01b822f006200d401380491226167c066880910e6091c38e8749215e424c014820d1aad02361b2875f006e08bc0188035004e167c13d8209028a062c31d825f045a07b441140498ebe00d4024801d003632fa024c3650ebe00dc1178031011a0d943af8037045e00c401a8027122608346504027804e01241d2806b0072000412c82b4809301ac01c804900d2175413781d50072350a024c06b014e02bc00d875f006a399c0248dee815f029c03580270ebe00dc05785371e9902be248826d0435029e035803904d609bc17c80a700361d7c24883751cd237a401b803109c6036c3b98f491aae04c4155812c814f01ac13782e900d6009c3af80370a6e102410c8cee80d701ac7ec806b014e00742d1802709fe01a405781971cd902be09f906e814f0074057406b80d6006c00e8e2700d60074004800504d600d40b28ea680d7009c40080a700d6009c0d4826b06ca00548d5822f006e02fa053c5a300d6029c05785d5026a39ba057c02704d60d942d180af01bd029e0918035116220643c9876f0b4601ac013800105f215342c78243014e182446f858f0a520e3423b81b90b6a08cc33580dd0c561b44063406b804e0d9410880ed00d6009c40082490246226410340ed804e0d94108806b004e09ac1b2822b0a6e08bc27282831d5101ae01388010b4601ac0c6819709fe398a035c5a3024609ac0dc818d049201ac2ad856305561fac40d883104be29cc5348571044e0e3436081d101da2a64191847b12a215220c6c02706ca0634108c03701bd063601385a3027e09ac1b28537045e13941418ee282af022c294838d12d9048e013826b0246001400e801b197e335401a818d1a12055c2d28d0f1a1a17542718593008906361d288fd027211342b6880e82af16941158d0c8247055c09181858baa350a0abc0270246342c1358221050a34dc2d28cdc8247009c3af803706ca037e29b822e817f1394057857d0089009e1358365017e037c00280090036055c0c28123035600e40138e751dda00d4383418584d609bc1ac844d03aa09bc01c81850baa43243af82890e1e0adc01a803104860dd4039836919410616670827319a1055e06f801b017e09ac0ab8d251c923b1c0d588b10309055e00d803904ce06ac552877921c2) (q (ReplayFast.packedGroup 6 0xc3b787930dba1534226824310520144838402d805201fc00e85a300020084044802d00a3138c2ea8204805b00742d18051006a04840da402984d601fc01080b502b600b4024801d0b46060403580351162000c37c876f0f2620643e0871b0a9a091c014845b011902d681980498302012203fc01d100201fa024c5d5009101fe010801d0b4606040358035009217541bd805920e100b60c08185009100860108ff500fe008401680b4817338cc04c8e2e816b00047f480991ffd02ce68a80991a2101fe0108ff5004200b471b80011ffe02cc0b580b91e3a0b14337801d0b4602d407c841d00fe45ac57540b98066007405d800308f61f7407c83f1119a139412683d08167007400080b31fca042c7fe8d1504ca23346d240b38166058423d80bb1e3a02b442b803501ea21d405c40bb8066258205cc161093e12640678ba10c062ba413c8571034a16f40b6907b03ba076435785ed08462c1454c40b3803a168c0598f1d0cde0b140b080b58002224408b814f029212942b7916a816700cc0b0847b12c100b60108f751c6e0074110802d0a6e3c72016c0330b1e015c68c8da9200a06e40ab4021804201e401680b31c1e2e847c780a10f3a3a4c4978f86816701e4003800103ee02d40a18e0d1742027c74880b31de502d670a80791742000408580090a6e3bec74c80b389ca04cc1658fa2805b008401680a10166066c81d402d804202cc72880bb005a02e42ce89e1016902ee02b8dba8173215c05c8079000e05640b183d903ba02ea05cc02d016b1c6482540b380f22e84013402180423e2c70a875b0002042c00e88cd01661da40ee8d011f0207f46c740b39df61ea4058c0db1f0101f602c807a80ef16741cd402180ee1d6c010807700fa02cc0588035068202d405c8125039e1ea43d584e5095a3b3403087bb0a1e0b3408140b9802a35a46de816500b236fa05ac0571b7102ce3f380b180ae354a010c0770eb601dc03e80b1006202e438c80b50042073c3378199027e412a010c0310e021d441a087a90f561fc405984ad09ca0084030848507ea047462f9164817300c403b807d017202d429b81cf006202c405984e5002a01843d48119089a030c064824305420e1428b40b99a5209241bd889901d902d61158e52816708ac76740b19c9a00b438c823080ef01f403b80b1003a23341358db5003a23340ad82511b9d02c681d901b016203540e781251b7502c66b48de5024a00d473f871901621ea203bc18100ee01ac5d080b3016a00c438c889e816b09ac2d186a901aa10143b481dd05160f7c00e85a3006205dc142887a81670604035801d1742168c01880b306f61e22059cdeb04d6168c35483df19ba3b8c0d080fd0e720a1a03bc07d00ee168480d80b51d9901de01880771d9a02d480b901d091609c40bd87ab055602cc0e740b587be02d47268e5501aa0c040e7807b1ca502d605c81cf0ed2077406b4077816a406c30180310172073c3b481dd01ae331438c823b00ed035e1ef80bb82ee34a205cc0d5207502d66f28ebd07be02d40e7876903ba05dc66c40b587be3b2427285c110e202c60e18ece813b019c0e7407d816201f4000809d009a412c077904c816302d405885a10c0e000405c8e51000222c43b7879309be412a05ac5a1049d02c62d0807d0c0e000405a901b00021be438c80b908b606c4695409d80023b3203ec001006a00dc0338dfa808f011c399404b841a00660408001013a3fd4057809d003208240eb81dd055201f4392804b0ede346440e900480971efc025407d80fa006204ec019013a020410481d703ba076c15580011f1606340cb409d803202bc03e808100ce021410481db0556075c0ee8127006e1c940c680b10ad6373c0a2902e80fb0b6c1eb8080809740146d4804b1fd1006604080a101ae02042fa800100321f442c0807d119a02ec086809c826b0e4c5bd405d80ba3e2a058c6f70412133202fc05f16a5020627f8080811309ac7f240818112013c040818d1ffe08240eb81dd00fa0aac093905a8113020410481350b02075c0ee807d05860aac10682db09ce02240c580b10132051c7f68f83024e05d481a4147831608240eb81dd00fa0aac1068147031e02bc0cf900e8163062c10487250102075c0ee807d055619bc106818d0162063c05781cf033e404c7f68dad09ca17020cfc12720dd063e7fc8f8f024e41420c5c0810316063a0cdc0992035063e10481d703ba01f4155818d031d065e093904a831f3e2c82581271fe90636104807d0586139c04481350b020b6c0ba418b8102121c104866f039e139401b895682eb095c33f415d924619020a6c079000e064c272806c828f08ac040414587be21aa0a1cf71012e3df2091c3ed12a901460c080511fdd045601b8044822301e4003808e820f138c02241038cb61172040c08101af035c09a40ed8b3a410a062c0150089020610481cb0032244c29b82090102013c07881350b42167403e80ed03ae0b7c04e82ab0582040c0ee815d10ee21cc0628791215e11340b681a50336097c1208ff1020e3f92085c26b1ee1013e0278f86810313fc04040f59eda33ec6c3823b1ee5032e2d180f28103083400c8913041203d429b8081013a16740a3807d01da0b7c081815d018a11347fa900f1fd2032c8024107945a0bec59a40f5841a00644898209013a) (ReplayFast.packedGroup 6 0x26025800880330064004405b82ce002202cc0810011001670a80231f2a00240028f64808f163c0234005800a015e0578f8a80ab0bc47c740498fb61c52019c33f0199001607480330e720014024405182fe01ea024cf811a023e6c01a80db0a59001639c8593027211dc09f859f00fd000e271800302a61fac3ee800500da0f52019c0af1f1600cc024803500061fac02881cf1f0218947d040518012027c08784d5016210da024c0350066071c7d183951ee900ce01982d71f523e1422983591f09011e1f48473120d00ce0198fa4807f175427180c4806700d4131402d8b1e00441f688c303ea0d8c02d85ef0a460b842f94029867a034c0ca4023815e00047c540218baa11ba00ec4e50505002600e80af004238dc00e8021001234641fc80350bb23fa2004c021003a008c01a83f90012029c1ec848110f100260118009003a020c547402380423ffc00e83f9006a038c010c0230042002400e8029005a10ac6658e450726050430080a300a900b60168ccb1cb605042bd87bf2202024c3af8de3072617841df8348805b391472d824b03d100a6010859308c200740108023011200a43af802d00ae06da016c0931bd500a62ea803f01263982011c02100120074011802d0856028c01a86e7210e1be484983f90c0209dc21f847b0896135444e85d5003e1a3c03b8028805b0fe401a80a3008d008e00e8035001200840118253006a1b9c84383f90d221d7c2ea806900b2025a011c0350dce1ca4458876f07f21da433781dd03f205b4037802d087e008c697402d806a0fe437387290cde07e4037843f044a008c03e8d22804300b40108009006639aa01fc5d51be100ce09485d51cde039c04e402d8fce002401080e7013a22c411f90708043008472d80211bd6024c00e4021804200743f38035009100863f3805700120074010803303e6215c01a83f90dce1bec843905b0d2201948378279007e07e4016403f8b42076c0ce82c11dba071413e40339a620eec6a340219a7e008433781f907f200b60458d6e804319bc0fc83f90116024c6e24009803a021401080091c6d0086004801d007e008423887cb07f234642f08fe8804300b41b28b8f006611c468c86fb0fba0084028402d806611c43e587dd07f2008401686fb00ba400c80586910b3a30ec80a405d8bfe2524802403f803a002401f84710fba008468c901107f200cc37d894f2009014680890050c0e252201fc009003a00fc7ff84710fd640343da848914321ea201fc0330012007423887cb0fba00b401f83f900421bec8018ffd0b122e8480081911d6100fe00e800908e200b43ee8033007e05cc27282fd00423aea01fc03308e21f2c34887dd07f213943d486fb07a211342169008805b34544518cd6801300740428009005a001402e803f1cd60eb404880510a7a147402684fc80bb0024046801c807f00dc38c4009803a0214035802d000a007401987050e9600fc00483ad0122014423d84d50232018407f82ab03b201dc0ee8cdd068a3b6a004c0330e32088c3e087dd0f96002402e403f803a01ac05b860b04461f74019803f0172008482f40b98042037a05bc0330e321a2a035c01d010a0074035888304461f743e58033016e1c640109070816f220c234860714521c644a4847b1a7e22fc831406b803a00b405b822b0f8a01ac82e905f01823b4a035c033000a01aa05bc033000a1c64019806b20b502366f588a31cb500b600e802d010b06040e78025010a0b3c7a08e0103063d52016c037003a00b404680b9016e005415b868d0e0a000c3a5879121ba1f7428f82430282396c3d487ab029a0c72046c4710fba0082016c02d1cde00b400e808d01730ebc09d8ccb0df2424c72281351ab1023604680b7999639141c9886b0e6202d61de88ea811b08ac72d8e6b0f5609241c28487174239b2016c01d08e21f2c3ee87c1005a0234050813b1a860dac819408d811a0fe404bcd430bb240ca046c4710f96005404681890271023638487930ede0234124854d0b3a350c2649066811b01ac830402d805a0072044c5ff027211dc2c98059129201fe36784ce80d70fe423887dd0f52139422683d106ba10fa016c4710f821f743e58719005a028409d804d00bb40bc1b58d3e805b1c64016803f809211c43e087cb03be34bc6398c7720460fe41c9886b0f5a00fc5ff83db05462272024d02f0c9634fa016c02d02720e3421f402da0b6228c77140299a7a0e4c816402187f2203200ec029004201740148001005a3dc40108f7909c61754705801d0b460812016c021005a0124014802104d604140728212809300a40108fa4805300a40248e508087003423b813906d2010c0af404985ae0122028c60108d602f2024c0210052413a016c00d10ae07d44618649025607c2014c029003a0004016804901720144014802d004238f400080491c5e1754719801d019501464668d4e8093015c0168029004238f42ea80011c66138c11e8314805b00a40008fff005a00a4010801d0b46120405b402d80424044014c02100520124016805104d6007400080970b46175407988cd1ab100b673785d5030201ac1358e4501a200b2024c0491cdd0146135815b0b4606047398c3b00d500b600e85a310c2391c12484e306623cac13d8031062900a600e85a300420604014802d04d601ac01a8335042a)))) (q (q (ReplayFast.packedGroup 6 0x3c233401d801e0bd200cc00f0ab1005e3af800f8042005c00c801f001e00240e48591023607bc0268769037e076401d8179052e2ef42b88046801f007c01080510042005c7e080191f923a9c00f85c903de003c6cc87691fb200c400e8f0c803f008402181a88033005c2ea8001209e000400b8021009e3f0200bc04b002e006400481ef0ed2187c02681bf215200ec0fc8ec31e561cdc72240178032015c078801f00120724146811b03de005c2c7821d0dc605f453f8aae80af24843508480803300840d4802100b6015c01080610062006475340618042366202dc5c900a1015e01081a900423ef401086d91f91013e02780088043015c01080390901015e010805a8097015c038804a80af015c025405b837a3dd202bc393016a21aa021c009039207bc2c881d703b20c3c02b82e3037e05e412a804280af16440f78a8116bd01560018f648097012c0c2404f809a06fc043404d8392079c15f85c4809706f4027804b009a0012025c04b00a301347b2404f80723402026c0390005011e7fa81e3203640ec06a8ecc807f202483f8823051202ac83e4015807e06f401c868d001600547c380471f1a22e427281cf015a132c6c54047807206f47c3800515d2163402382eb0416013403d404783d211340de8039058a018c77d403f837a011c01f812e808f06f401c800500161b6c02382170ebd011e0de8039000a1b6c13583350ebe00dc01881cf00a2364201fc1bd0072001400d826b0082054402a80a500163a42010c021001606f401c8f8100ae0384135403d807200b60de80ae804300842ea904f005a01a4137803d0baa00c408f403d805a0e54034402d8baa0404078813d11be002c1c19032804317540de826b001640cc7d2802702fe0cd48384019807a0f1c17e4015837a3dec01c901e8023005437980191d56005475080011d4600443974019802a3a7c75080011d4617240f78d650ed20f7c73c84e5157a2afc754401580063a32008c021002235942c7801880233a84008802d05ae377c84b8015006e188a016c0111d4201e484b82028043214474f401989c6175400c804f1d3d006601880158d1a3aac2ea801500323a840108ea308d20d84483838d07b203aa010c03f1d5500662ea80150002041c75140038032000c106805a80073ecc00c80210002167c0bf8fc90aee342c0238fbd038e163c7ed81a9005a36640188002808f05fc7eb80011f92114c04d8fd10b0a14540308fdb008e3662030c8c303ea0aac2a986e50d820b4c3c9404d8cfa01f2010c0211f82018400c8603009a074c7de404d809a01867e480931d4d013600c813d00ce3f447868391006e216c38c83d907be3f5c2148d98804300647e08fdb1d4e01347de81c100423f22026c1a90032013409e85591f9101367e88845096e0efc359401982ce00647d9802702ce006403081a91f823f6475386bd009a1a847e4404d82ce013404e8577006e2122030c02702ce00647ec8167003201847e0857b220219c43bd8ea713be025425c8fd680c3059c00c8fbd1d4e3f04249841b1a1501560de800b1f05013e22980768093002c7b6404789c6170200bc01707610116096868102621afa021caaf0bf629fc2b4884116bd00ce1ef876a805700c407b40298132123a005c0290db200a401c86f3000a0054015801b0066002a015c02900721bcc02b40298de600ac2348001002a00a402181d300d6029c1f1915707b20edc261851b09aa02bc072888d1b15010e014802b08d202840008015008e029c1f19157076e157c26184d10a364564061810903b2076c0ee81f90de2237c4658d36805300ac00085890d6e00a405780e500aa3dba014c02b0b121adc44180430056000441f838d0052202423d908706de0122021c4810baa02a4034402988d2459c1ec883f0756028428c851b0052135427880bf10fd00ae3798045009e00ac0788139071a34bc7ff8ed303560194136903b0922052c1009056805704e41c68061005617544aa83d90af61f5c3b590e10d8601242448e85008635b2024cff51a5216ec766402b89c617544aa83d902720e3423b8593002a00ac84b8049022a217a030d0111a863b9c13681ab00da0fdc827402b8baa21cc3eb85d10ed61c6c01a8ccb00de3564700802b01ba0182036c17f004d013e02780f11ffe3b4c355831a809f011404084e30baa0054027806d009221dc3c890dd0d86122482583e11fe9012600a81a7212e01e4024826d0922044409b406d9d6a3374771824904b5013e027808300fe0eec036407f89c6175403f40839c6e39ac3568cca80ff20242bd88a120fe113447e807f0ca60d5471b404f9d6a33746f5804f1dc5020683890111a861ab4773407f9a6e06ac0408e651c6a01fc3384081806a418c21e900480ff1dc418f406d9fea34a48258e51009f00d421e4049802a006c8d581151e3900a600a8028808b01fc027801500da01fc27185d5008a255409183d9015e3a4c6c58f6f006209b402483d4808b163c01684e30baa020401080451b1502066b180458062011203fc015000a006c29b87df041e3bec00280e5212e01e408a406d80da02bc7c8406d8b1e3e640028015003614dc072806d0fbe045203ec5ff02e901de01883e680df016c281406d839e3d52035c601030d009e0b3802680cb059c1224061801a057a02ec0591ec1) (ReplayFast.packedGroup 5 0x4f40ed88211fe5009e0018047215e008c00b8021000209b4013816d035a00a2013c003004e00840ee81690882015a013c003008e42bc0118017004200040b781ad004e09b4014c13d1fe5009e02390af004205c40ee80030a1a012a011c023002e181401081bd085e018c2708299004e00bc01580151951009e0018023004200240058d108047007400140178042000c00b900f04ea021468c40178046005c01a800304da009c249804b00b6024439d86e902aa00fa013c00304da10bc0de8017006e0a640188021009601dc042807f0e76090c15580451969008e21781bd002e00dc14c80310002008c01380151b7d009e001826d085e06f401b829900620084000804b00ee0214034873b04860aac0228caa8047008400180011ff209d40428d12804306f401140198136000a008c00b0005002601d8003837a002401e8ea700323f04001801b0051000e00880210006014411740119f82009c00840039f82000c29b8010807b00f47e440219f821bcc01040298052389a01ec0010081001e0039096805f001c046402b800e021a013c0070811003e01e800e8043059c0084013800e1b6a008c0070042425c0098fbd0042001c84b8cf9001a361400d83df0022166c015401180be3d8a003c0071086027402a802f004e0044136907d03f2263c02e8026805f41fc0254027804e0124017842f000e210c02c8060804f0124017842f004e014a030c02f00f2001c0478892809306f40178099009200bc217800b007602ca017c0a1005d017603f8010805f3ffc017801d002100be0178027008306f4030402f9ffe009c020806500ea01743c1802f1f7101d60de800b1ef901960328ffe804f0a3402c4025837a009477d859f004d00a64588042802306f40088075005200dc2e9402980ea00dc01440758012004403a807d1d3d01d604c800900fa1d72008c0750016004404ec28d001101d614680af0016000a029cfb101323eb2017c0fb005e365a00ac1f5013e014c0898725084e01d4466400f801e005204dc00f097900fe007803e812f003c12e4095801e132a02fc00f00bd00ae007802a8127003c178408f801e023a048c00f02b9023600780c68117003c0a94089801e1242043c00f068d021600782e88107003c3664081801e12aa03fc00f070101f6007831880f7003c0c94077801e0a22038c00f0c1901be007887680db003c405406b801e0f4a034c00f2191019e00788dc80c7003c338402f805e005a030c003015e3d7a02dc00f0e1d015e007852680a3003c29d404f801e1cc2026c00f0d75012e0078808808f003c4394043801e15ea01dc00f0a2100860de8004803f)) (q (ReplayFast.packedGroup 4 0x3db40078f8509c6085c1418e90801b001c001800b001a004c00b8f14803f002468840178002000c0058015000e368401c8fef1fca00c427182831d59004e0018093001b000c00580071e5e000c0058015000e02546db40078002004c0018007002e34540198ca9002a013c67340078002000c0de8013003e00140578021000e33fc0068ca5001e00cc681401f803e0034001801f0072010c3ed81bd002a008c0268027037a01ec01280730ead009e00082990fae34d2011c01f002a000c01c83d90f1d007e04b8cb08027002400080270046008400181bd000a00a40078335002600ac0bf801f1b1d00ae6c880331f51007e0008003001e009c0de8031003e0e542718faa8053008c01081bd000a004c04a8d86804f002400080230042000c0de80050036004c6c6803107be01341c683991f26291c1f8806b0fb201c2011c3930006020402640218006002c0108023002a3cda011c02100a2010c0de801504fe3bd2010c021012a368c01180010006007476440238046000c013806d0fb2138c041803b1955008e00180270072008a013c001000606f4013800f1f21009e0de80331b15008e04a8dc08043347c0de80091ef5005e0de8cfb00723472000c0210002002466e4001800601bc3c8804b20fe008c00b80210002009c044907d03f2) (q (ReplayFast.packedGroup 2 0x161c00a826d0912036200ac0110027001c7614009800a0024002800700220064690400f82fe0032005c011000a001c00f40058006002c0de800d000e3bcc0008003037a001c7be8f6d000a005401680210036167c10b800f0116138c7c2400d800e000c0de800b001a3bcc00a8001000606f40038f7d1f06) (ReplayFast.packedGroup 1 0x4f0002000c0088007000a3f9400e8ebe800b004400980090016000c0088005000e09b4033902e8013002c001800d001e008400485990cf6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34317 : (runProg 6 (evenMask 217) (s34317,get4 s34317 0) p34317).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6523 := (m.poolC false [24, 57] [63] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [63] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6663 := (m.poolC false [51, 57] [63] 0 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h37 h50 h51 h55 h57 h68 h69 h74 h75 h85 h89 h97 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u101 := (R u37 Z1871 37)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have good : Claims4 f s34317 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3762,(R Z7716 u89 89),(R u1 Z13 1)⟩,⟨(R (R Z1172 u21 21) u55 55),Z5381,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R (R Z2024 u101 101) u119 119),Z6410,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨(R u113 Z2927 113),(R (R Z7078 u55 55) u119 119),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z347 u69 69),Z4625,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5715,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2198,Z6646,Z2198,Z2198⟩,⟨Z3092,(R Z7300 u75 75),Z3092,Z3092⟩⟩,⟨⟨(R Z644 u9 9),Z4992,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1600 96),Z5943,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R Z2347 u101 101),(R (R (R Z6802 u55 55) u68 68) u119 119),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3321,Z7410,Z3321,Z3321⟩⟩,⟨⟨Z936,Z5191,Z936,Z936⟩,⟨Z1811,Z6160,Z1811,Z1811⟩,⟨(R u113 Z2512 113),Z6944,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3530,(R (R Z7527 u55 55) u119 119),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z159,Z3827,Z7748,Z159⟩,⟨(R u32 Z1219 32),Z5543,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2065 112),(R Z6506 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2985,Z7098,Z2985,Z2985⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4778,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u96 Z1451 96),Z5752,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2236,(R Z6713 u68 68),Z2236,Z2236⟩,⟨Z3125,(R Z7323 u75 75),Z3125,Z3125⟩⟩,⟨⟨(R Z693 u10 10),Z5060,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1643 96),(R Z5994 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2386 112),(R Z6842 u68 68),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3359,(R Z7442 u89 89),Z3359,Z3359⟩⟩,⟨⟨(R Z986 u81 81),Z5248,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1845,(R Z6270 u75 75),Z1845,Z1845⟩,⟨(R u113 Z2616 113),(R Z6982 u89 89),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3594,(R (R Z7561 u55 55) u119 119),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z263,Z3860,Z7781,Z263⟩,⟨(R (R Z1280 u9 9) u57 57),Z5631,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨Z2121,Z6548,Z2121,Z2121⟩,⟨(R (R Z3025 u51 51) u57 57),Z7130,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z506 74),Z4882,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u85 Z1506 85),Z5816,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u112 Z2269 112),(R (R Z6737 u68 68) u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3158,(R Z7356 u75 75),Z3158,Z3158⟩⟩,⟨⟨Z747,Z5091,Z747,Z747⟩,⟨Z1712,Z6046,Z1712,Z1712⟩,⟨(R u112 Z2430 112),(R (R (R Z6879 u55 55) u68 68) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3430,(R (R Z7470 u55 55) u119 119),Z3430,Z3430⟩⟩,⟨⟨Z1019,Z5272,Z1019,Z1019⟩,⟨(R u37 Z1879 37),Z6314,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2671,Z7008,Z2671,Z2671⟩,⟨Z3641,(R (R Z7601 u55 55) u119 119),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z308,Z3879,Z7831,Z308⟩,⟨Z1362,Z5692,Z1362,Z1362⟩,⟨Z2167,(R (R Z6588 u55 55) u119 119),Z2167,Z2167⟩,⟨Z3047,Z7157,Z3047,Z3047⟩⟩,⟨⟨Z590,Z4924,Z590,Z590⟩,⟨(R u96 Z1548 96),Z5857,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2311,(R (R Z6778 u68 68) u75 75),Z2311,Z2311⟩,⟨Z3260,(R Z7387 u75 75),Z3260,Z3260⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5144,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1762 u97 97),Z6100,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2474 112),(R Z6917 u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3458,Z7494,Z3458,Z3458⟩⟩,⟨⟨(R Z1116 u21 21),Z5312,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R Z1950 u54 54),Z6366,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2778 118),(R (R Z7057 u75 75) u89 89),(R u118 Z2778 118),(R u118 Z2778 118)⟩,⟨Z3697,Z7632,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,(R Z7721 u89 89),(R u65 Z25 65)⟩,⟨(R u85 Z1186 85),Z5411,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u48 Z2032 48),Z6426,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2942 u89 89),Z7082,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨(R Z352 u69 69),Z4742,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u32 Z1420 32),Z5733,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2204,(R (R Z6660 u55 55) u119 119),Z2204,Z2204⟩,⟨Z3103,(R Z7305 u75 75),Z3103,Z3103⟩⟩,⟨⟨Z654,Z5007,Z654,Z654⟩,⟨(R u96 Z1604 96),(R Z5958 u68 68),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2352 48),(R Z6812 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3326,Z7416,Z3326,Z3326⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5198,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1815 u97 97),(R Z6238 u75 75),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2551 113),Z6949,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3540,Z7533,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3831,Z7756,(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1235 96),Z5565,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2073 112),(R (R (R Z6518 u55 55) u89 89) u119 119),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2994,Z7104,Z2994,Z2994⟩⟩,⟨⟨(R u74 Z492 74),Z4789,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u96 Z1458 96),Z5767,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2240 u75 75),(R (R Z6720 u68 68) u89 89),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R Z3130 u57 57),(R Z7329 u75 75),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R u74 Z704 74),Z5064,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u96 Z1647 96),(R Z6006 u68 68),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2390 112),(R (R (R Z6852 u55 55) u68 68) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3384,Z7447,Z3384,Z3384⟩⟩,⟨⟨Z991,Z5258,Z991,Z991⟩,⟨Z1852,(R Z6283 u75 75),Z1852,Z1852⟩,⟨Z2645,(R (R (R Z6988 u55 55) u89 89) u119 119),Z2645,Z2645⟩,⟨Z3614,Z7565,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3866,Z7786,(R Z272 u2 2)⟩,⟨Z1316,Z5652,Z1316,Z1316⟩,⟨(R Z2134 u97 97),Z6559,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3030,Z7135,Z3030,Z3030⟩⟩,⟨⟨(R u74 Z510 74),Z4897,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u32 Z1520 32),Z5827,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2279 112),(R Z6742 u68 68),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3181,(R Z7363 u75 75),Z3181,Z3181⟩⟩,⟨⟨(R Z773 u75 75),Z5110,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6062,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2435 112),(R Z6883 u68 68),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3436,(R (R Z7475 u55 55) u119 119),Z3436,Z3436⟩⟩,⟨⟨Z1037,Z5286,Z1037,Z1037⟩,⟨(R u37 Z1886 37),(R (R Z6333 u55 55) u119 119),(R u37 Z1886 37),(R u37 Z1886 37)⟩,⟨Z2675,(R (R Z7023 u55 55) u119 119),Z2675,Z2675⟩,⟨Z3649,(R (R Z7614 u55 55) u119 119),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z315,Z3886,Z7840,Z315⟩,⟨Z1371,Z5696,Z1371,Z1371⟩,⟨(R u74 Z2171 74),Z6596,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3051,Z7162,Z3051,Z3051⟩⟩,⟨⟨Z620,Z4928,Z620,Z620⟩,⟨(R u96 Z1558 96),Z5863,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u37 Z2315 37),(R Z6783 u68 68),(R u37 Z2315 37),(R u37 Z2315 37)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7395 u75 75),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z894,Z5152,Z894,Z894⟩,⟨(R (R Z1786 u33 33) u51 51),Z6114,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2478 112),(R Z6923 u75 75),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3488,Z7499,Z3488,Z3488⟩⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z5349,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u118 Z1967 118),Z6380,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R Z7062 u75 75),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,⟨Z3704,(R (R (R Z7693 u55 55) u89 89) u119 119),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3774,(R (R (R Z7729 u55 55) u89 89) u119 119),(R u65 Z68 65)⟩,⟨(R u32 Z1203 32),Z5459,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2041 48),Z6438,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2962,Z7088,Z2962,Z2962⟩⟩,⟨⟨Z375,Z4756,Z375,Z375⟩,⟨(R u32 Z1430 32),Z5743,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2208,Z6672,Z2208,Z2208⟩,⟨Z3108,(R Z7310 u75 75),Z3108,Z3108⟩⟩,⟨⟨(R Z666 u69 69),Z5030,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1627 32),(R (R Z5968 u68 68) u75 75),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2362 48),(R (R Z6829 u68 68) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3333,Z7421,Z3333,Z3333⟩⟩,⟨⟨Z969,Z5213,Z969,Z969⟩,⟨Z1821,(R (R Z6250 u75 75) u89 89),Z1821,Z1821⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6956,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3559,Z7538,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3849,(R (R Z7764 u55 55) u119 119),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u96 Z1242 96),Z5583,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2084,(R Z6526 u89 89),Z2084,Z2084⟩,⟨Z2998,(R Z7119 u89 89),Z2998,Z2998⟩⟩,⟨⟨(R u74 Z498 74),Z4843,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1478,Z5782,Z1478,Z1478⟩,⟨(R u48 Z2248 48),(R (R (R Z6727 u55 55) u68 68) u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3138,(R (R Z7346 u75 75) u89 89),Z3138,Z3138⟩⟩,⟨⟨Z724,Z5068,Z724,Z724⟩,⟨(R u96 Z1651 96),(R Z6018 u68 68),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2405 48),(R Z6866 u68 68),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3393,Z7452,Z3393,Z3393⟩⟩,⟨⟨Z996,Z5262,Z996,Z996⟩,⟨(R Z1866 u68 68),(R Z6290 u75 75),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6994,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3618,(R Z7581 u89 89),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z293,Z3871,Z7794,Z293⟩,⟨(R Z1333 u10 10),Z5668,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2141,Z6568,Z2141,Z2141⟩,⟨Z3034,(R (R Z7141 u55 55) u119 119),Z3034,Z3034⟩⟩,⟨⟨Z522,Z4904,Z522,Z522⟩,⟨(R u32 Z1530 32),Z5837,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2286 112),(R Z6747 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u118 Z3202 118),(R Z7368 u75 75),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5132,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1750,Z6078,Z1750,Z1750⟩,⟨(R u48 Z2457 48),Z6891,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3445,(R (R Z7483 u55 55) u119 119),Z3445,Z3445⟩⟩,⟨⟨(R Z1041 u68 68),Z5293,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u37 (R Z1893 u33 33) 37),Z6340,(R u37 (R Z1893 u33 33) 37),(R u37 (R Z1893 u33 33) 37)⟩,⟨Z2679,(R (R Z7032 u55 55) u119 119),Z2679,Z2679⟩,⟨Z3656,(R (R Z7619 u55 55) u119 119),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z4013,(R (R Z7850 u55 55) u119 119),(R Z326 u3 3)⟩,⟨Z1376,Z5701,Z1376,Z1376⟩,⟨Z2179,Z6632,Z2179,Z2179⟩,⟨Z3066,Z7170,Z3066,Z3066⟩⟩,⟨⟨Z628,Z4940,Z628,Z628⟩,⟨(R u32 Z1576 32),Z5867,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2334,(R (R (R Z6789 u55 55) u68 68) u119 119),Z2334,Z2334⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7400 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5173,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6130,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2482 112),(R Z6930 u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3496,(R Z7515 u89 89),Z3496,Z3496⟩⟩,⟨⟨(R u85 Z1129 85),Z5359,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨Z1977,Z6390,Z1977,Z1977⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z7067 u75 75),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,⟨Z3715,(R Z7698 u89 89),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3799,Z7735,(R u65 Z126 65)⟩,⟨(R u32 Z1212 32),Z5507,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2050 48),Z6446,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2971 u50 50) u57 57),Z7093,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z403,Z4769,Z403,Z403⟩,⟨(R u96 Z1444 96),Z5748,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2223,(R (R Z6698 u55 55) u119 119),Z2223,Z2223⟩,⟨Z3115,(R (R (R Z7316 u55 55) u75 75) u119 119),Z3115,Z3115⟩⟩,⟨⟨Z671,Z5055,Z671,Z671⟩,⟨(R u32 Z1633 32),(R Z5980 u68 68),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2376 112),(R (R (R (R Z6835 u55 55) u68 68) u89 89) u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3341,(R Z7437 u89 89),Z3341,Z3341⟩⟩,⟨⟨Z981,Z5230,Z981,Z981⟩,⟨Z1834,(R Z6258 u75 75),Z1834,Z1834⟩,⟨(R u113 Z2603 113),(R (R Z6967 u55 55) u119 119),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3566,Z7551,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z247,Z3856,Z7768,Z247⟩,⟨Z1255,Z5614,Z1255,Z1255⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6534,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3009,(R Z7125 u89 89),Z3009,Z3009⟩⟩,⟨⟨(R u74 Z502 74),Z4863,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R Z1488 u21 21),Z5788,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u48 Z2255 48),(R (R Z6732 u68 68) u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3153 u117 117),(R (R Z7351 u75 75) u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z738,Z5072,Z738,Z738⟩,⟨(R u96 Z1655 96),Z6030,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2410 48),(R Z6871 u68 68),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3399,Z7458,Z3399,Z3399⟩⟩,⟨⟨Z1005,Z5266,Z1005,Z1005⟩,⟨(R Z1870 u68 68),(R Z6306 u89 89),(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨Z2661,Z7002,Z2661,Z2661⟩,⟨Z3633,Z7590,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3875,Z7820,(R Z297 u69 69)⟩,⟨(R u74 Z1350 74),Z5682,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2158 u10 10),Z6578,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3043,Z7152,Z3043,Z3043⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4912,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1534 32),Z5851,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2302,(R (R Z6770 u68 68) u75 75),Z2302,Z2302⟩,⟨Z3234,(R Z7382 u75 75),Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5139,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1756,Z6090,Z1756,Z1756⟩,⟨(R u48 Z2468 48),(R (R Z6897 u55 55) u119 119),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3452,Z7487,Z3452,Z3452⟩⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5305,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1924,Z6350,Z1924,Z1924⟩,⟨(R u118 Z2774 118),Z7036,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3665,(R (R Z7628 u55 55) u119 119),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z336,Z4333,Z336,Z336⟩,⟨Z1395,Z5706,Z1395,Z1395⟩,⟨Z2183,(R (R Z6640 u55 55) u119 119),Z2183,Z2183⟩,⟨Z3078,(R Z7294 u75 75),Z3078,Z3078⟩⟩,⟨⟨Z638,Z4957,Z638,Z638⟩,⟨(R u32 Z1580 32),Z5872,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2343 u101 101),(R Z6793 u68 68),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3317,Z7405,Z3317,Z3317⟩⟩,⟨⟨(R Z931 u81 81),Z5184,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1799,Z6142,Z1799,Z1799⟩,⟨(R u112 Z2487 112),(R Z6935 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3505,(R Z7521 u89 89),Z3505,Z3505⟩⟩,⟨⟨Z1148,Z5371,Z1148,Z1148⟩,⟨(R u37 Z1990 37),Z6398,(R u37 Z1990 37),(R u37 Z1990 37)⟩,⟨(R u118 Z2879 118),Z7072,(R u118 Z2879 118),(R u118 Z2879 118)⟩,⟨Z3758,(R Z7703 u89 89),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3763,(R Z7717 u89 89),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u85 Z1175 85),Z5393,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2025 u101 101),Z6412,(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u113 Z2930 113),Z7079,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z348 u69 69),Z4717,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1411 u75 75),Z5716,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2200,Z6648,Z2200,Z2200⟩,⟨Z3093,(R Z7301 u75 75),Z3093,Z3093⟩⟩,⟨⟨Z647,Z4994,Z647,Z647⟩,⟨(R u96 Z1601 96),Z5951,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2349 48),(R Z6805 u68 68),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3322,(R Z7412 u89 89),Z3322,Z3322⟩⟩,⟨⟨Z941,Z5192,Z941,Z941⟩,⟨(R Z1812 u97 97),Z6162,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6945,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3533,Z7529,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z160,Z3828,(R (R Z7750 u55 55) u119 119),Z160⟩,⟨(R u32 Z1221 32),Z5550,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2067 112),(R Z6508 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2988,Z7100,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z450 65),Z4779,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1452 96),Z5760,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2237 u75 75),(R Z6716 u68 68),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3126 u57 57),(R Z7325 u75 75),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z694 u10 10),Z5061,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1644 96),(R Z5996 u68 68),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2387 112),(R (R (R Z6844 u55 55) u68 68) u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3372,(R Z7443 u89 89),Z3372,Z3372⟩⟩,⟨⟨(R Z988 u81 81),Z5250,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1846,(R Z6272 u75 75),Z1846,Z1846⟩,⟨(R u113 Z2617 113),(R Z6983 u89 89),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3595,(R (R Z7562 u55 55) u119 119),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z267,Z3861,(R (R Z7783 u55 55) u119 119),Z267⟩,⟨Z1307,Z5637,Z1307,Z1307⟩,⟨(R Z2130 u97 97),(R (R Z6554 u55 55) u119 119),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3026,Z7131,Z3026,Z3026⟩⟩,⟨⟨(R u74 Z507 74),Z4888,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u85 Z1507 85),Z5823,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2273 112),(R Z6738 u68 68),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3165,(R (R (R Z7358 u55 55) u75 75) u119 119),Z3165,Z3165⟩⟩,⟨⟨Z748,Z5097,Z748,Z748⟩,⟨Z1723,Z6048,Z1723,Z1723⟩,⟨(R u112 Z2432 112),(R (R (R Z6880 u55 55) u68 68) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3432,Z7471,Z3432,Z3432⟩⟩,⟨⟨Z1022,Z5276,Z1022,Z1022⟩,⟨(R u37 Z1880 37),Z6322,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2672,(R (R Z7018 u55 55) u119 119),Z2672,Z2672⟩,⟨Z3642,Z7602,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z309,Z3880,(R (R Z7837 u55 55) u119 119),Z309⟩,⟨Z1364,Z5693,Z1364,Z1364⟩,⟨Z2168,Z6590,Z2168,Z2168⟩,⟨Z3048,(R (R Z7159 u55 55) u119 119),Z3048,Z3048⟩⟩,⟨⟨(R Z591 u10 10),Z4925,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1549 96),Z5859,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u37 Z2312 37),(R Z6779 u68 68),(R u37 Z2312 37),(R u37 Z2312 37)⟩,⟨(R Z3261 u119 119),(R (R (R Z7392 u55 55) u75 75) u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5145,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1763 u97 97),(R Z6106 u75 75),(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2475 112),(R Z6918 u75 75),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3460,Z7495,Z3460,Z3460⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5332,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u118 Z1962 118),Z6374,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2779 118),(R Z7058 u75 75),(R u118 Z2779 118),(R u118 Z2779 118)⟩,⟨Z3699,(R Z7688 u89 89),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3769,(R Z7722 u89 89),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u85 Z1188 85),Z5414,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u48 Z2035 48),Z6428,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2946,(R Z7084 u89 89),Z2946,Z2946⟩⟩,⟨⟨Z354,Z4745,Z354,Z354⟩,⟨(R u32 Z1424 32),Z5738,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2205,Z6663,Z2205,Z2205⟩,⟨Z3104,(R Z7306 u75 75),Z3104,Z3104⟩⟩,⟨⟨Z656,Z5012,Z656,Z656⟩,⟨(R u96 Z1606 96),(R Z5959 u68 68),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2359 48),(R (R (R Z6814 u55 55) u68 68) u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3327,Z7417,Z3327,Z3327⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5202,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R Z1817 u97 97),(R Z6240 u75 75),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2552 113),Z6950,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3553,(R (R Z7535 u55 55) u119 119),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3832,Z7757,(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1236 96),Z5578,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2074 112),(R (R (R Z6520 u55 55) u89 89) u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2995,Z7105,Z2995,Z2995⟩⟩,⟨⟨(R u74 Z495 74),Z4793,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1466,Z5773,Z1466,Z1466⟩,⟨(R Z2241 u75 75),(R Z6722 u68 68),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R Z3131 u57 57),(R Z7331 u75 75),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u74 Z714 74),Z5065,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1648 96),(R Z6008 u68 68),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2402 48),(R Z6853 u68 68),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3385,(R (R Z7449 u55 55) u119 119),Z3385,Z3385⟩⟩,⟨⟨Z992,Z5259,Z992,Z992⟩,⟨Z1856,(R Z6284 u75 75),Z1856,Z1856⟩,⟨Z2646,(R Z6989 u89 89),Z2646,Z2646⟩,⟨Z3615,Z7566,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z287,Z3868,(R (R Z7791 u55 55) u119 119),Z287⟩,⟨Z1322,Z5658,Z1322,Z1322⟩,⟨(R Z2135 u97 97),Z6560,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3031,Z7136,Z3031,Z3031⟩⟩,⟨⟨(R u74 Z511 74),Z4900,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u32 Z1521 32),Z5832,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),(R (R (R Z6744 u55 55) u68 68) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3182 u54 54),(R Z7364 u75 75),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z774,Z5116,Z774,Z774⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6066,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2436 112),Z6886,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3437,Z7476,Z3437,Z3437⟩⟩,⟨⟨(R Z1038 u68 68),Z5288,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u37 Z1887 37),(R (R Z6334 u55 55) u119 119),(R u37 Z1887 37),(R u37 Z1887 37)⟩,⟨Z2676,Z7024,Z2676,Z2676⟩,⟨Z3651,Z7615,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z316,Z3977,Z7841,Z316⟩,⟨Z1373,Z5697,Z1373,Z1373⟩,⟨(R u74 Z2172 74),Z6598,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3052,(R (R Z7167 u55 55) u119 119),Z3052,Z3052⟩⟩,⟨⟨Z621,Z4929,Z621,Z621⟩,⟨(R u32 Z1573 32),Z5864,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2327,(R Z6784 u68 68),Z2327,Z2327⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7396 u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z905 u50 50),Z5156,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6116,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2479 112),(R Z6925 u75 75),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3489,Z7500,Z3489,Z3489⟩⟩,⟨⟨(R u85 Z1126 85),Z5353,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1968,(R (R Z6385 u55 55) u119 119),Z1968,Z1968⟩,⟨(R u118 (R Z2783 u117 117) 118),(R (R (R Z7064 u55 55) u75 75) u119 119),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,⟨Z3706,(R Z7694 u89 89),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3793,(R Z7730 u89 89),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u32 Z1206 32),Z5467,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2045 48),Z6440,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2965,Z7089,Z2965,Z2965⟩⟩,⟨⟨Z377,Z4757,Z377,Z377⟩,⟨(R u32 Z1431 32),Z5744,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2209,(R (R Z6692 u55 55) u119 119),Z2209,Z2209⟩,⟨Z3109,(R Z7311 u75 75),Z3109,Z3109⟩⟩,⟨⟨(R Z668 u69 69),Z5035,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1628 32),(R Z5970 u68 68),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2363 48),(R (R Z6830 u68 68) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3335,Z7422,Z3335,Z3335⟩⟩,⟨⟨Z972,Z5217,Z972,Z972⟩,⟨Z1822,(R (R Z6252 u75 75) u89 89),Z1822,Z1822⟩,⟨(R u113 Z2556 113),Z6957,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3560,Z7546,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3852,(R (R Z7765 u55 55) u119 119),(R u1 Z205 1)⟩,⟨(R u96 Z1244 96),Z5586,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6528 u89 89),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2999,(R Z7121 u89 89),Z2999,Z2999⟩⟩,⟨⟨(R u74 Z499 74),Z4848,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1479,Z5785,Z1479,Z1479⟩,⟨(R u48 Z2249 48),(R Z6728 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3147,(R (R Z7347 u75 75) u89 89),Z3147,Z3147⟩⟩,⟨⟨Z735,Z5069,Z735,Z735⟩,⟨(R u96 Z1652 96),(R Z6020 u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2406 48),(R Z6867 u68 68),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3394,Z7454,Z3394,Z3394⟩⟩,⟨⟨Z997,Z5263,Z997,Z997⟩,⟨(R Z1867 u68 68),Z6296,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6995,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3619,(R (R (R Z7584 u55 55) u89 89) u119 119),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3872,Z7795,(R Z294 u69 69)⟩,⟨(R u74 Z1347 74),Z5669,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2144,Z6574,Z2144,Z2144⟩,⟨Z3035,Z7142,Z3035,Z3035⟩⟩,⟨⟨Z531,Z4905,Z531,Z531⟩,⟨(R u32 Z1531 32),Z5842,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2287 112),(R (R Z6764 u68 68) u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3207,(R (R (R Z7379 u55 55) u75 75) u119 119),Z3207,Z3207⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5133,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1751,Z6080,Z1751,Z1751⟩,⟨(R u48 Z2461 48),Z6892,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3446,(R (R Z7484 u55 55) u119 119),Z3446,Z3446⟩⟩,⟨⟨(R u85 Z1070 85),Z5298,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 (R Z1894 u33 33) 37),Z6342,(R u37 (R Z1894 u33 33) 37),(R u37 (R Z1894 u33 33) 37)⟩,⟨Z2680,(R (R Z7033 u55 55) u119 119),Z2680,Z2680⟩,⟨Z3658,Z7620,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z331,Z4025,(R (R Z7851 u55 55) u119 119),Z331⟩,⟨Z1378,Z5702,Z1378,Z1378⟩,⟨(R u74 Z2180 74),(R (R Z6637 u55 55) u119 119),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3074,Z7171,Z3074,Z3074⟩⟩,⟨⟨Z632,Z4942,Z632,Z632⟩,⟨(R u32 Z1577 32),Z5868,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2337,(R Z6790 u68 68),Z2337,Z2337⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7401,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z920,Z5177,Z920,Z920⟩,⟨Z1796,Z6132,Z1796,Z1796⟩,⟨(R u112 Z2483 112),(R Z6931 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3498,(R Z7516 u89 89),Z3498,Z3498⟩⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z5360,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u37 Z1978 37),Z6392,(R u37 Z1978 37),(R u37 Z1978 37)⟩,⟨(R Z2865 u55 55),Z7068,(R Z2865 u55 55),(R Z2865 u55 55)⟩,⟨Z3716,(R Z7699 u89 89),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3800,(R (R Z7737 u55 55) u119 119),(R u65 Z127 65)⟩,⟨(R u32 Z1215 32),Z5524,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2058 112),(R Z6494 u89 89),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2979,Z7094,Z2979,Z2979⟩⟩,⟨⟨(R Z404 u68 68),Z4772,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u96 Z1445 96),Z5749,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2226,(R (R Z6700 u55 55) u119 119),Z2226,Z2226⟩,⟨Z3119,(R Z7318 u75 75),Z3119,Z3119⟩⟩,⟨⟨Z679,Z5056,Z679,Z679⟩,⟨(R u32 Z1636 32),(R (R Z5986 u68 68) u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2377 112),(R (R Z6836 u68 68) u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3351,(R Z7438 u89 89),Z3351,Z3351⟩⟩,⟨⟨(R Z983 u81 81),Z5241,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1839,(R Z6260 u75 75),Z1839,Z1839⟩,⟨(R u113 Z2604 113),Z6968,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3568,(R (R Z7553 u55 55) u119 119),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z249,Z3857,(R (R Z7778 u55 55) u119 119),Z249⟩,⟨(R Z1275 u9 9),Z5616,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨Z2110,Z6536,Z2110,Z2110⟩,⟨Z3018,(R Z7126 u89 89),Z3018,Z3018⟩⟩,⟨⟨(R u74 Z503 74),Z4867,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R Z1490 u21 21),Z5801,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u48 Z2259 48),(R Z6733 u68 68),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3155 u117 117),(R (R Z7352 u75 75) u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z739,Z5076,Z739,Z739⟩,⟨(R u96 Z1656 96),Z6032,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2411 48),(R Z6872 u68 68),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3424,Z7459,Z3424,Z3424⟩⟩,⟨⟨Z1014,Z5267,Z1014,Z1014⟩,⟨(R u37 Z1873 37),(R Z6307 u89 89),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2664,(R (R Z7005 u55 55) u119 119),Z2664,Z2664⟩,⟨Z3635,Z7591,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3876,(R (R Z7827 u55 55) u119 119),(R Z298 u69 69)⟩,⟨(R u74 Z1353 74),Z5684,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R Z2159 u10 10),Z6580,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3044,(R (R Z7154 u55 55) u119 119),Z3044,Z3044⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4915,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1535 32),Z5852,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2305,(R (R Z6773 u68 68) u75 75),Z2305,Z2305⟩,⟨(R Z3235 u55 55),(R (R (R Z7384 u55 55) u75 75) u119 119),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5140,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1759 u97 97),Z6092,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2471 48),Z6898,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3454,Z7488,Z3454,Z3454⟩⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5306,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 Z1925 37),(R Z6358 u89 89),(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨(R u118 Z2775 118),(R Z7053 u75 75),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3668,(R (R Z7629 u55 55) u119 119),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z343,Z4481,Z343,Z343⟩,⟨Z1404,Z5707,Z1404,Z1404⟩,⟨Z2189,Z6641,Z2189,Z2189⟩,⟨Z3080,(R (R Z7296 u75 75) u89 89),Z3080,Z3080⟩⟩,⟨⟨(R Z639 u9 9),Z4970,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1581 32),Z5879,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2344,(R (R Z6795 u68 68) u89 89),Z2344,Z2344⟩,⟨Z3318,(R (R Z7407 u55 55) u119 119),Z3318,Z3318⟩⟩,⟨⟨(R Z932 u81 81),Z5185,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1800,Z6144,Z1800,Z1800⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6940,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3506,Z7522,Z3506,Z3506⟩⟩,⟨⟨Z1154,Z5372,Z1154,Z1154⟩,⟨(R u37 Z1992 37),Z6400,(R u37 Z1992 37),(R u37 Z1992 37)⟩,⟨(R Z2891 u119 119),Z7073,(R Z2891 u119 119),(R Z2891 u119 119)⟩,⟨Z3759,(R Z7704 u89 89),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3764,(R (R (R Z7719 u55 55) u89 89) u119 119),(R u65 Z19 65)⟩,⟨(R u85 Z1177 85),Z5394,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2027 u101 101) u119 119),Z6414,(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨(R u113 Z2933 113),Z7080,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z349 u69 69),Z4729,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u32 Z1414 32),Z5720,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2202,Z6650,Z2202,Z2202⟩,⟨Z3099,(R (R (R Z7303 u55 55) u75 75) u119 119),Z3099,Z3099⟩⟩,⟨⟨Z648,Z4996,Z648,Z648⟩,⟨(R u96 Z1602 96),(R Z5956 u68 68),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2350 48),(R (R Z6807 u68 68) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3323,Z7413,Z3323,Z3323⟩⟩,⟨⟨(R Z958 u51 51),Z5196,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R Z1813 u97 97),(R Z6234 u75 75),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6946,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3534,Z7530,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z161,Z3829,Z7751,Z161⟩,⟨(R u96 Z1229 96),Z5562,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2070 112),(R Z6510 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2991,Z7101,Z2991,Z2991⟩⟩,⟨⟨(R u74 Z488 74),Z4786,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u96 Z1456 96),Z5764,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2238 u75 75),(R Z6717 u68 68),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3127 u57 57),(R Z7326 u75 75),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z697 u10 10),Z5062,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1645 96),(R Z6002 u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2388 112),(R Z6846 u68 68),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3375,Z7444,Z3375,Z3375⟩⟩,⟨⟨Z989,Z5252,Z989,Z989⟩,⟨Z1847,(R (R (R Z6278 u55 55) u75 75) u119 119),Z1847,Z1847⟩,⟨(R Z2626 u119 119),(R Z6985 u89 89),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3596,(R (R Z7563 u55 55) u119 119),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3863,Z7784,(R Z268 u2 2)⟩,⟨Z1309,Z5649,Z1309,Z1309⟩,⟨(R Z2131 u97 97),(R (R Z6556 u55 55) u119 119),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3028,(R (R Z7133 u55 55) u119 119),Z3028,Z3028⟩⟩,⟨⟨(R u74 Z508 74),Z4895,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u85 Z1512 85),Z5825,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2274 112),(R Z6739 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3179 u54 54),(R Z7359 u75 75),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z749,Z5100,Z749,Z749⟩,⟨(R (R Z1733 u33 33) u50 50),Z6050,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2433 112),(R Z6881 u68 68),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3433,Z7472,Z3433,Z3433⟩⟩,⟨⟨Z1024,Z5279,Z1024,Z1024⟩,⟨(R u37 Z1881 37),Z6326,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2673,Z7019,Z2673,Z2673⟩,⟨Z3644,Z7603,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z310,Z3881,(R (R Z7838 u55 55) u119 119),Z310⟩,⟨Z1368,Z5694,Z1368,Z1368⟩,⟨(R u74 Z2169 74),Z6592,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3049,Z7160,Z3049,Z3049⟩⟩,⟨⟨(R (R Z616 u68 68) u75 75),Z4926,(R (R Z616 u68 68) u75 75),(R (R Z616 u68 68) u75 75)⟩,⟨(R u96 Z1556 96),Z5861,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u37 Z2313 37),(R Z6780 u68 68),(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨(R Z3262 u119 119),(R (R (R Z7393 u55 55) u75 75) u119 119),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5146,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,(R Z6108 u75 75),Z1765,Z1765⟩,⟨(R u112 Z2476 112),(R Z6919 u75 75),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3463,(R (R Z7497 u55 55) u119 119),Z3463,Z3463⟩⟩,⟨⟨(R (R Z1120 u21 21) u54 54),Z5342,(R (R Z1120 u21 21) u54 54),(R (R Z1120 u21 21) u54 54)⟩,⟨Z1963,Z6376,Z1963,Z1963⟩,⟨(R u118 Z2780 118),(R Z7059 u75 75),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3701,(R Z7690 u89 89),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3771,(R (R (R Z7727 u55 55) u89 89) u119 119),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1191,Z5416,Z1191,Z1191⟩,⟨(R u48 Z2038 48),(R (R Z6434 u55 55) u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2958,Z7085,Z2958,Z2958⟩⟩,⟨⟨Z366,Z4751,Z366,Z366⟩,⟨(R u32 Z1425 32),Z5741,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2206,Z6664,Z2206,Z2206⟩,⟨Z3105,(R Z7307 u75 75),Z3105,Z3105⟩⟩,⟨⟨Z660,Z5015,Z660,Z660⟩,⟨(R u96 Z1607 96),(R Z5960 u68 68),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2360 48),(R Z6815 u68 68),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3328,(R (R Z7419 u55 55) u119 119),Z3328,Z3328⟩⟩,⟨⟨Z967,Z5203,Z967,Z967⟩,⟨Z1818,(R Z6242 u75 75),Z1818,Z1818⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6952,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3555,Z7536,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3842,Z7758,(R u1 Z195 1)⟩,⟨(R u96 Z1238 96),Z5579,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2076 112),(R Z6523 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2996,Z7106,Z2996,Z2996⟩⟩,⟨⟨(R u74 Z496 74),Z4826,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1472,Z5778,Z1472,Z1472⟩,⟨(R u48 Z2243 48),(R Z6724 u68 68),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3132,(R (R Z7343 u75 75) u89 89),Z3132,Z3132⟩⟩,⟨⟨(R u74 Z715 74),Z5066,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1649 96),(R (R (R Z6014 u55 55) u68 68) u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2403 48),(R Z6854 u68 68),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3388,Z7450,Z3388,Z3388⟩⟩,⟨⟨Z993,Z5260,Z993,Z993⟩,⟨Z1858,(R Z6286 u75 75),Z1858,Z1858⟩,⟨Z2647,(R Z6990 u89 89),Z2647,Z2647⟩,⟨Z3616,(R Z7578 u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z288,Z3869,(R (R Z7792 u55 55) u119 119),Z288⟩,⟨Z1325,Z5661,Z1325,Z1325⟩,⟨Z2136,Z6564,Z2136,Z2136⟩,⟨Z3032,Z7138,Z3032,Z3032⟩⟩,⟨⟨Z518,Z4902,Z518,Z518⟩,⟨(R u32 Z1522 32),Z5834,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),(R Z6745 u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3184 u54 54),(R (R (R Z7366 u55 55) u75 75) u119 119),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R Z775 u75 75),Z5122,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6074,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2437 112),Z6887,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3439,Z7477,Z3439,Z3439⟩⟩,⟨⟨(R Z1039 u68 68),Z5289,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1891 37),(R (R Z6335 u55 55) u119 119),(R u37 Z1891 37),(R u37 Z1891 37)⟩,⟨Z2677,Z7025,Z2677,Z2677⟩,⟨Z3653,Z7616,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z320,Z3981,Z7842,Z320⟩,⟨Z1374,Z5699,Z1374,Z1374⟩,⟨Z2176,Z6599,Z2176,Z2176⟩,⟨Z3054,(R (R Z7168 u55 55) u119 119),Z3054,Z3054⟩⟩,⟨⟨Z622,Z4931,Z622,Z622⟩,⟨(R u32 Z1574 32),Z5865,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2328,(R Z6786 u68 68),Z2328,Z2328⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7397 u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5160,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6118,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),(R (R (R Z6928 u55 55) u75 75) u119 119),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3493,(R Z7512 u89 89),Z3493,Z3493⟩⟩,⟨⟨(R u85 Z1127 85),Z5355,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u118 Z1969 118),(R (R Z6387 u55 55) u119 119),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7065 u75 75),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,⟨Z3708,(R Z7695 u89 89),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3794,(R Z7732 u89 89),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u32 Z1209 32),Z5470,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2047 48),Z6442,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7091 u55 55) u119 119),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z378,Z4763,Z378,Z378⟩,⟨(R u32 Z1432 32),Z5745,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2214,(R (R Z6694 u55 55) u119 119),Z2214,Z2214⟩,⟨Z3113,(R Z7313 u75 75),Z3113,Z3113⟩⟩,⟨⟨(R Z669 u69 69),Z5041,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1629 32),(R Z5974 u68 68),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2364 48),(R (R Z6832 u68 68) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3337,(R Z7434 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z979,Z5224,Z979,Z979⟩,⟨Z1828,(R Z6254 u75 75),Z1828,Z1828⟩,⟨(R u113 Z2557 113),Z6962,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3561,(R (R Z7548 u55 55) u119 119),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3854,Z7766,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u96 Z1245 96),Z5597,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6530 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3005,(R Z7122 u89 89),Z3005,Z3005⟩⟩,⟨⟨(R u74 Z500 74),Z4854,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1482,Z5786,Z1482,Z1482⟩,⟨(R u48 Z2253 48),(R Z6729 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3150,(R (R (R (R Z7349 u55 55) u75 75) u89 89) u119 119),Z3150,Z3150⟩⟩,⟨⟨Z736,Z5070,Z736,Z736⟩,⟨(R u96 Z1653 96),(R Z6024 u68 68),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2407 48),(R Z6868 u68 68),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3395,Z7455,Z3395,Z3395⟩⟩,⟨⟨Z998,Z5264,Z998,Z998⟩,⟨(R Z1868 u68 68),Z6298,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6997 u55 55) u119 119),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3620,(R Z7585 u89 89),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3873,Z7796,(R Z295 u69 69)⟩,⟨Z1348,Z5671,Z1348,Z1348⟩,⟨Z2150,Z6575,Z2150,Z2150⟩,⟨Z3041,Z7143,Z3041,Z3041⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4909,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1532 32),Z5846,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2295,(R (R Z6766 u68 68) u75 75),Z2295,Z2295⟩,⟨Z3211,(R Z7380 u75 75),Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5137,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1752,(R (R Z6086 u55 55) u119 119),Z1752,Z1752⟩,⟨(R u48 Z2462 48),Z6894,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3447,(R (R Z7485 u55 55) u119 119),Z3447,Z3447⟩⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5303,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u37 (R Z1896 u33 33) 37),Z6344,(R u37 (R Z1896 u33 33) 37),(R u37 (R Z1896 u33 33) 37)⟩,⟨(R u49 (R u37 Z2698 37) 49),Z7034,(R u49 (R u37 Z2698 37) 49),(R u49 (R u37 Z2698 37) 49)⟩,⟨Z3661,Z7621,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z332,Z4129,Z332,Z332⟩,⟨Z1380,Z5704,Z1380,Z1380⟩,⟨(R u74 Z2181 74),(R (R Z6638 u55 55) u119 119),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3075,Z7172,Z3075,Z3075⟩⟩,⟨⟨Z633,Z4943,Z633,Z633⟩,⟨(R u32 Z1578 32),Z5870,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2340,(R Z6791 u68 68),Z2340,Z2340⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7402,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z921,Z5178,Z921,Z921⟩,⟨Z1797,Z6134,Z1797,Z1797⟩,⟨(R u112 Z2484 112),Z6932,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3500,(R (R (R Z7518 u55 55) u89 89) u119 119),Z3500,Z3500⟩⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),Z5362,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u37 Z1981 37),Z6394,(R u37 Z1981 37),(R u37 Z1981 37)⟩,⟨(R Z2866 u54 54),Z7069,(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z3724,(R (R (R Z7701 u55 55) u89 89) u119 119),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3823,Z7739,(R u65 Z130 65)⟩,⟨(R u32 Z1216 32),Z5526,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2061 112),(R Z6498 u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2982,(R Z7096 u89 89),Z2982,Z2982⟩⟩,⟨⟨(R Z405 u68 68),Z4773,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R u96 Z1446 96),Z5750,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2229,Z6708,Z2229,Z2229⟩,⟨Z3120,(R Z7319 u75 75),Z3120,Z3120⟩⟩,⟨⟨Z680,Z5057,Z680,Z680⟩,⟨(R u32 Z1638 32),(R Z5990 u68 68),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2378 112),(R (R Z6838 u68 68) u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3352,(R (R (R Z7440 u55 55) u89 89) u119 119),Z3352,Z3352⟩⟩,⟨⟨(R Z984 u81 81),Z5242,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1843,(R Z6266 u75 75),Z1843,Z1843⟩,⟨(R u113 Z2605 113),Z6969,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3572,Z7554,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z261,Z3858,Z7779,Z261⟩,⟨(R (R Z1278 u9 9) u57 57),Z5624,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2112,Z6542,Z2112,Z2112⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7127 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4879,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u85 Z1500 85),Z5813,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2260 48),(R Z6734 u68 68),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3156 u117 117),(R Z7353 u75 75),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z740,Z5077,Z740,Z740⟩,⟨(R u96 Z1657 96),(R Z6038 u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2428 112),(R Z6873 u68 68),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3427,Z7460,Z3427,Z3427⟩⟩,⟨⟨Z1016,Z5269,Z1016,Z1016⟩,⟨(R u37 Z1874 37),(R Z6308 u89 89),(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨Z2669,Z7006,Z2669,Z2669⟩,⟨Z3637,(R (R Z7593 u55 55) u119 119),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z300,Z3877,(R (R Z7828 u55 55) u119 119),Z300⟩,⟨(R Z1355 u89 89),Z5685,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2162 u10 10),(R (R Z6586 u55 55) u119 119),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3045,Z7155,Z3045,Z3045⟩⟩,⟨⟨Z565,Z4916,Z565,Z565⟩,⟨(R u96 Z1546 96),Z5855,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u37 Z2306 37),(R (R (R (R Z6775 u55 55) u68 68) u75 75) u119 119),(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨(R Z3236 u55 55),(R Z7385 u75 75),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5141,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1760 u97 97),Z6094,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2472 112),Z6899,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3455,Z7491,Z3455,Z3455⟩⟩,⟨⟨Z1095,Z5309,Z1095,Z1095⟩,⟨(R u37 Z1929 37),(R Z6360 u89 89),(R u37 Z1929 37),(R u37 Z1929 37)⟩,⟨(R u118 Z2776 118),(R Z7054 u75 75),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3670,Z7630,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z344,Z4577,Z344,Z344⟩,⟨(R (R Z1407 u75 75) u89 89),Z5712,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2191,Z6643,Z2191,Z2191⟩,⟨Z3082,(R Z7297 u75 75),Z3082,Z3082⟩⟩,⟨⟨(R Z640 u9 9),Z4979,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1582 32),Z5930,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2345 u101 101),(R Z6796 u68 68),(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3319,Z7408,Z3319,Z3319⟩⟩,⟨⟨(R Z933 u81 81),Z5186,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1801,Z6148,Z1801,Z1801⟩,⟨(R u113 Z2506 113),(R (R Z6942 u55 55) u119 119),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3510,Z7524,Z3510,Z3510⟩⟩,⟨⟨Z1165,Z5374,Z1165,Z1165⟩,⟨Z2010,(R Z6406 u89 89),Z2010,Z2010⟩,⟨(R u113 Z2921 113),Z7075,(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3760,(R Z7712 u89 89),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R Z7720 u89 89),(R u65 Z21 65)⟩,⟨(R u85 Z1185 85),Z5410,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R Z2028 u119 119),Z6422,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u113 Z2936 113),Z7081,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z350 u69 69),Z4735,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1419 32),Z5727,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2203,Z6652,Z2203,Z2203⟩,⟨Z3101,(R Z7304 u75 75),Z3101,Z3101⟩⟩,⟨⟨Z650,Z5001,Z650,Z650⟩,⟨(R u96 Z1603 96),(R Z5957 u68 68),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2351 48),(R Z6808 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3325,Z7414,Z3325,Z3325⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5197,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R Z1814 u97 97),(R Z6236 u75 75),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2550 113),(R Z6948 u89 89),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3536,Z7532,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3830,(R (R Z7755 u55 55) u119 119),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1232 96),Z5563,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2071 112),(R Z6512 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2993,(R (R Z7103 u55 55) u119 119),Z2993,Z2993⟩⟩,⟨⟨(R u74 Z491 74),Z4787,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1457 96),Z5765,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2239 u75 75),(R Z6718 u68 68),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R Z3128 u57 57),(R (R (R Z7328 u55 55) u75 75) u119 119),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R u74 Z702 74),Z5063,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1646 96),(R Z6004 u68 68),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2389 112),(R Z6847 u68 68),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3378,Z7446,Z3378,Z3378⟩⟩,⟨⟨Z990,Z5253,Z990,Z990⟩,⟨Z1850,(R (R (R Z6280 u55 55) u75 75) u119 119),Z1850,Z1850⟩,⟨Z2628,(R Z6986 u89 89),Z2628,Z2628⟩,⟨Z3613,Z7564,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3864,Z7785,(R Z270 u2 2)⟩,⟨Z1312,Z5651,Z1312,Z1312⟩,⟨(R Z2133 u97 97),Z6558,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3029,Z7134,Z3029,Z3029⟩⟩,⟨⟨(R u74 Z509 74),Z4896,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R Z1515 u89 89),Z5826,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2275 112),(R Z6741 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3180 u54 54),(R Z7360 u75 75),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z764,Z5104,Z764,Z764⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6058 u89 89),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2434 112),(R Z6882 u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3434,Z7473,Z3434,Z3434⟩⟩,⟨⟨(R Z1036 u68 68),Z5280,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u37 Z1885 37),Z6328,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2674,Z7020,Z2674,Z2674⟩,⟨Z3647,Z7604,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z314,Z3884,(R (R Z7839 u55 55) u119 119),Z314⟩,⟨Z1369,Z5695,Z1369,Z1369⟩,⟨Z2170,Z6594,Z2170,Z2170⟩,⟨Z3050,Z7161,Z3050,Z3050⟩⟩,⟨⟨Z618,Z4927,Z618,Z618⟩,⟨(R u96 Z1557 96),Z5862,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2314,(R (R Z6782 u68 68) u89 89),Z2314,Z2314⟩,⟨Z3264,(R (R (R Z7394 u55 55) u75 75) u119 119),Z3264,Z3264⟩⟩,⟨⟨Z883,Z5147,Z883,Z883⟩,⟨Z1770,Z6110,Z1770,Z1770⟩,⟨(R u112 Z2477 112),(R Z6922 u75 75),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3465,Z7498,Z3465,Z3465⟩⟩,⟨⟨(R u85 Z1122 85),Z5348,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u118 Z1966 118),Z6378,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z7061 u75 75),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,⟨Z3703,(R Z7691 u89 89),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3773,(R (R (R Z7728 u55 55) u89 89) u119 119),(R u65 Z67 65)⟩,⟨(R Z1199 u119 119),Z5417,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u48 Z2039 48),(R (R Z6436 u55 55) u119 119),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2959,Z7086,Z2959,Z2959⟩⟩,⟨⟨Z372,Z4752,Z372,Z372⟩,⟨(R u32 Z1426 32),Z5742,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2207,Z6668,Z2207,Z2207⟩,⟨Z3107,(R (R Z7309 u75 75) u89 89),Z3107,Z3107⟩⟩,⟨⟨(R Z665 u69 69),Z5020,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u96 Z1608 96),(R (R Z5966 u68 68) u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2361 48),(R Z6817 u68 68),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3331,Z7420,Z3331,Z3331⟩⟩,⟨⟨Z968,Z5211,Z968,Z968⟩,⟨Z1820,(R Z6244 u75 75),Z1820,Z1820⟩,⟨(R u118 (R u113 Z2554 113) 118),(R (R Z6955 u55 55) u119 119),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3557,Z7537,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3847,(R (R Z7763 u55 55) u119 119),(R u1 Z199 1)⟩,⟨(R u96 Z1241 96),Z5580,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2083,(R Z6524 u89 89),Z2083,Z2083⟩,⟨Z2997,(R Z7118 u89 89),Z2997,Z2997⟩⟩,⟨⟨(R u74 Z497 74),Z4839,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1473,Z5781,Z1473,Z1473⟩,⟨(R u48 Z2247 48),(R Z6725 u68 68),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3135,(R (R Z7344 u75 75) u89 89),Z3135,Z3135⟩⟩,⟨⟨Z721,Z5067,Z721,Z721⟩,⟨(R u96 Z1650 96),(R (R (R Z6016 u55 55) u68 68) u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2404 48),(R (R (R Z6865 u55 55) u68 68) u119 119),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3392,Z7451,Z3392,Z3392⟩⟩,⟨⟨Z995,Z5261,Z995,Z995⟩,⟨Z1865,(R Z6288 u75 75),Z1865,Z1865⟩,⟨Z2648,(R Z6991 u89 89),Z2648,Z2648⟩,⟨Z3617,(R Z7579 u89 89),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z289,Z3870,(R (R Z7793 u55 55) u119 119),Z289⟩,⟨(R Z1330 u10 10),Z5666,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2138,Z6566,Z2138,Z2138⟩,⟨Z3033,Z7139,Z3033,Z3033⟩⟩,⟨⟨Z519,Z4903,Z519,Z519⟩,⟨(R u32 Z1523 32),Z5836,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),(R Z6746 u68 68),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u118 Z3189 118),(R Z7367 u75 75),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z777,Z5127,Z777,Z777⟩,⟨Z1749,Z6076,Z1749,Z1749⟩,⟨(R u48 Z2456 48),(R Z6890 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3443,Z7478,Z3443,Z3443⟩⟩,⟨⟨(R Z1040 u68 68),Z5291,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u37 (R Z1892 u33 33) 37),(R (R Z6336 u55 55) u119 119),(R u37 (R Z1892 u33 33) 37),(R u37 (R Z1892 u33 33) 37)⟩,⟨Z2678,(R (R Z7031 u55 55) u119 119),Z2678,Z2678⟩,⟨Z3654,Z7617,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3989,(R (R Z7849 u55 55) u119 119),(R Z323 u3 3)⟩,⟨Z1375,Z5700,Z1375,Z1375⟩,⟨(R u74 Z2177 74),Z6630,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3056,(R (R Z7169 u55 55) u119 119),Z3056,Z3056⟩⟩,⟨⟨Z627,Z4932,Z627,Z627⟩,⟨(R u32 Z1575 32),Z5866,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2333,(R Z6787 u68 68),Z2333,Z2333⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7398,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5167,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6126 u89 89),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R Z6929 u75 75),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3495,(R Z7513 u89 89),Z3495,Z3495⟩⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z5357,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R Z1972 u101 101),(R (R Z6388 u55 55) u119 119),(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z7066 u75 75),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,⟨Z3710,(R Z7696 u89 89),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3797,Z7734,(R u65 Z71 65)⟩,⟨(R u32 Z1210 32),Z5505,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2048 48),Z6444,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2970 u50 50) u57 57),Z7092,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z379,Z4768,Z379,Z379⟩,⟨(R u96 Z1440 96),Z5746,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2217,(R (R Z6696 u55 55) u119 119),Z2217,Z2217⟩,⟨Z3114,(R Z7314 u75 75),Z3114,Z3114⟩⟩,⟨⟨(R Z670 u69 69),Z5053,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1632 32),(R Z5978 u68 68),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2375 112),(R (R Z6833 u68 68) u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3339,(R Z7435 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z980,Z5225,Z980,Z980⟩,⟨Z1830,(R Z6256 u75 75),Z1830,Z1830⟩,⟨(R u113 Z2558 113),Z6964,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3564,Z7550,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3855,Z7767,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u96 Z1247 96),Z5603,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6532 u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3006,(R (R (R Z7124 u55 55) u89 89) u119 119),Z3006,Z3006⟩⟩,⟨⟨(R u74 Z501 74),Z4860,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1485,Z5787,Z1485,Z1485⟩,⟨(R u48 Z2254 48),(R Z6730 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3152 u117 117),(R (R Z7350 u75 75) u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z737,Z5071,Z737,Z737⟩,⟨(R u96 Z1654 96),(R Z6026 u68 68),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z6870 u55 55) u68 68) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3397,(R (R Z7457 u55 55) u119 119),Z3397,Z3397⟩⟩,⟨⟨Z999,Z5265,Z999,Z999⟩,⟨(R Z1869 u68 68),(R Z6305 u89 89),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2659,Z6999,Z2659,Z2659⟩,⟨Z3632,(R Z7586 u89 89),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3874,(R (R Z7819 u55 55) u119 119),(R Z296 u69 69)⟩,⟨(R u74 Z1349 74),Z5681,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2153,Z6576,Z2153,Z2153⟩,⟨Z3042,Z7144,Z3042,Z3042⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4910,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1533 32),Z5849,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u37 Z2300 37),(R (R (R Z6768 u68 68) u75 75) u89 89),(R u37 Z2300 37),(R u37 Z2300 37)⟩,⟨Z3224,(R Z7381 u75 75),Z3224,Z3224⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5138,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1753,(R (R Z6088 u55 55) u119 119),Z1753,Z1753⟩,⟨(R u48 Z2466 48),Z6895,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3449,Z7486,Z3449,Z3449⟩⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5304,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u37 (R Z1897 u33 33) 37),Z6348,(R u37 (R Z1897 u33 33) 37),(R u37 (R Z1897 u33 33) 37)⟩,⟨(R u118 Z2771 118),Z7035,(R u118 Z2771 118),(R u118 Z2771 118)⟩,⟨Z3663,(R (R Z7627 u55 55) u119 119),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z333,Z4153,Z333,Z333⟩,⟨Z1381,Z5705,Z1381,Z1381⟩,⟨(R u74 Z2182 74),(R (R Z6639 u55 55) u119 119),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3077,(R Z7293 u75 75),Z3077,Z3077⟩⟩,⟨⟨Z634,Z4946,Z634,Z634⟩,⟨(R u32 Z1579 32),Z5871,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2342 u101 101),(R Z6792 u68 68),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7404,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z927,Z5183,Z927,Z927⟩,⟨Z1798,Z6135,Z1798,Z1798⟩,⟨(R u112 Z2485 112),Z6933,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3503,(R Z7519 u89 89),Z3503,Z3503⟩⟩,⟨⟨(R u118 Z1140 118),Z5368,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u37 Z1988 37),Z6396,(R u37 Z1988 37),(R u37 Z1988 37)⟩,⟨(R u118 Z2878 118),(R Z7071 u89 89),(R u118 Z2878 118),(R u118 Z2878 118)⟩,⟨Z3756,(R Z7702 u89 89),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3826,Z7740,Z158⟩,⟨(R u32 Z1218 32),Z5537,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2064 112),(R Z6499 u89 89),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2984,Z7097,Z2984,Z2984⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4775,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u96 Z1450 96),Z5751,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2232,Z6712,Z2232,Z2232⟩,⟨Z3121,(R Z7322 u75 75),Z3121,Z3121⟩⟩,⟨⟨(R Z692 u10 10),Z5058,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨(R u32 Z1642 32),(R Z5992 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2385 112),(R Z6839 u68 68),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3357,(R Z7441 u89 89),Z3357,Z3357⟩⟩,⟨⟨(R Z985 u81 81),Z5247,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1844,(R Z6268 u75 75),Z1844,Z1844⟩,⟨(R u113 Z2615 113),Z6970,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3589,Z7556,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z262,Z3859,Z7780,Z262⟩,⟨(R (R Z1279 u9 9) u57 57),Z5629,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨Z2115,Z6546,Z2115,Z2115⟩,⟨(R (R Z3023 u51 51) u57 57),Z7128,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u74 Z505 74),Z4880,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u85 Z1501 85),Z5815,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2261 48),(R Z6735 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3157 u117 117),(R Z7355 u75 75),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z741,Z5083,Z741,Z741⟩,⟨(R u96 Z1658 96),Z6042,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2429 112),(R (R (R Z6878 u55 55) u68 68) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3428,Z7468,Z3428,Z3428⟩⟩,⟨⟨Z1017,Z5271,Z1017,Z1017⟩,⟨(R u37 Z1875 37),Z6312,(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨Z2670,Z7007,Z2670,Z2670⟩,⟨Z3639,Z7599,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z302,Z3878,(R (R Z7829 u55 55) u119 119),Z302⟩,⟨Z1360,Z5690,Z1360,Z1360⟩,⟨(R u74 Z2166 74),(R (R Z6587 u55 55) u119 119),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3046,Z7156,Z3046,Z3046⟩⟩,⟨⟨(R Z588 u10 10),Z4921,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1547 96),Z5856,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u37 Z2310 37),(R (R Z6777 u68 68) u75 75),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3250,(R Z7386 u75 75),Z3250,Z3250⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5143,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1761 u97 97),Z6096,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2473 112),Z6900,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3456,Z7492,Z3456,Z3456⟩⟩,⟨⟨Z1107,Z5311,Z1107,Z1107⟩,⟨(R u37 Z1931 37),Z6362,(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨(R u118 Z2777 118),(R Z7055 u75 75),(R u118 Z2777 118),(R u118 Z2777 118)⟩,⟨Z3675,Z7631,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z346,Z4617,Z346,Z346⟩,⟨(R Z1408 u89 89),Z5714,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2193,Z6644,Z2193,Z2193⟩,⟨Z3086,(R Z7298 u75 75),Z3086,Z3086⟩⟩,⟨⟨(R Z643 u9 9),Z4985,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1599 96),Z5942,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2346 u101 101),(R Z6799 u68 68),(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3320,Z7409,Z3320,Z3320⟩⟩,⟨⟨(R Z934 u81 81),Z5189,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1809,(R (R Z6156 u55 55) u119 119),Z1809,Z1809⟩,⟨(R u113 Z2508 113),Z6943,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3528,Z7525,Z3528,Z3528⟩⟩,⟨⟨(R Z1169 u21 21),Z5379,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2021,(R Z6408 u89 89),Z2021,Z2021⟩,⟨(R u113 Z2924 113),Z7076,(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3761,(R (R (R Z7714 u55 55) u89 89) u119 119),Z3761,Z3761⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34317 ok34317)
