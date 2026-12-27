import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s36477 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424585) (lf 57349) (lf 57349)) (node (lf 24741763391493) (lf 109962102145096) (lf 24741763391493) (lf 24741763391493)) (node (lf 1035945575462789314) (lf 630578720125583368) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 128108608430249) (lf 882786896328556564) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 42333143932933) (lf 3219847) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449468967) (lf 774698305845559312) (lf 7449468967) (lf 7449468967)) (node (lf 114912858267791) (lf 1044909887320375304) (lf 114912858267791) (lf 114912858267791)) (node (lf 974931) (lf 84667898560538) (lf 974931) (lf 974931))) (node (node (lf 10182981059645553156100) (lf 878304192388087836) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 93694038668630720082395158) (lf 7822203200455068467230) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215052822) (lf 76973733101580) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69826975227999) (lf 127551268519972) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 120407194837147) (lf 94568939356204) (lf 120407194837147) (lf 120407194837147)) (node (lf 16980091037) (lf 666609719321985036) (lf 16980091037) (lf 16980091037)) (node (lf 16980353181) (lf 1062927584633176078) (lf 16980353181) (lf 16980353181)) (node (lf 3277083) (lf 127551268519986) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630814725) (lf 3195219) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174565) (lf 117660831105100) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455614601) (lf 5534689829625983565832) (lf 114912455614601) (lf 114912455614601)) (node (lf 1639371844329504812) (lf 81371779973140) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 25840603750411) (lf 878285499884830736) (lf 25840603750411) (lf 25840603750411)) (node (lf 3288719377) (lf 8043618169236979400728) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125265038) (lf 8707908112678497615880) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147447) (lf 7453367395972985421850) (lf 8121147447) (lf 8121147447))) (node (node (lf 47830836371463) (lf 1135014318951071772) (lf 47830836371463) (lf 47830836371463)) (node (lf 3825541145) (lf 7896107270340352737310) (lf 3825541145) (lf 3825541145)) (node (lf 5973385241) (lf 891789697536802828) (lf 5973385241) (lf 5973385241)) (node (lf 2105599) (lf 1071964470836232230) (lf 2105599) (lf 2105599))) (node (node (lf 85837127537679366701088780) (lf 107214061273134) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 17114325179) (lf 82472029798422) (lf 17114325179) (lf 17114325179)) (node (lf 14967070879) (lf 8781559984283183562766) (lf 14967070879) (lf 14967070879)) (node (lf 3260709) (lf 1044942873609175108) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40133852274697) (lf 3473761) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044936280432255112) (lf 963886881576763476) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 50033081294923) (lf 7231799291609604079624) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507192058031) (lf 891795194289373206) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9346855575561) (lf 1116982327450206224) (lf 9346855575561) (lf 9346855575561)) (node (lf 16174686377) (lf 6862945485923151052828) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 7231790286609372577804) (lf 16174948553) (lf 16174948553)) (node (lf 2056315) (lf 107756703236132) (lf 2056315) (lf 2056315))) (node (node (lf 84626873552489231146975240) (lf 954870333990141982) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4228341787) (lf 8855401020266358947884) (lf 4228341787) (lf 4228341787)) (node (lf 51133398278171) (lf 1071933685047869452) (lf 51133398278171) (lf 51133398278171)) (node (lf 3482023) (lf 127551268519974) (lf 3482023) (lf 3482023))) (node (node (lf 17044242358287) (lf 981883685752750132) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564849) (lf 10805198898) (lf 1564849) (lf 1564849)) (node (lf 729121) (lf 675621313469136916) (lf 729121) (lf 729121)) (node (lf 3326251) (lf 1062958371630317638) (lf 3326251) (lf 3326251)))) (node (node (node (lf 106507) (lf 3375473) (lf 106507) (lf 106507)) (node (lf 59926403915789) (lf 1135026963804553306) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114897932) (lf 74774709829640) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 111225898279995991998988336) (lf 891795195094941718) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 6493974569610265067656) (lf 927831143637172248) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11363464596172608782356) (lf 8043681221830785957916) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14564368581) (lf 9224065668171392303116) (lf 14564368581) (lf 14564368581)) (node (lf 139654822838458) (lf 107760058925092) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 7969822190145161576584) (lf 900827139132686376) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8389107771) (lf 9371927876426256826426) (lf 8389107771) (lf 8389107771)) (node (lf 1810525) (lf 1062927584633061390) (lf 1810525) (lf 1810525)) (node (lf 3490065) (lf 1062958370958917682) (lf 3490065) (lf 3490065))) (node (node (lf 122606218043535) (lf 1116992774085738550) (lf 122606218043535) (lf 122606218043535)) (node (lf 1459212463588810756) (lf 127551268519969) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1597603) (lf 1071938082556903444) (lf 1597603) (lf 1597603)) (node (lf 3440961) (lf 137447141720146) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335443) (lf 3195211) (lf 1335443) (lf 1335443)) (node (lf 1315075283132653572) (lf 963880282359513160) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 48933166964805) (lf 630578722541502472) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835670185) (lf 882786898744475668) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 95118293082253) (lf 3441021) (lf 95118293082253) (lf 95118293082253)) (node (lf 91277957943850287122137102) (lf 8043681215233716191248) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 113813078204559) (lf 882780299258789896) (lf 113813078204559) (lf 113813078204559)) (node (lf 679987) (lf 909811792090546202) (lf 679987) (lf 679987))) (node (node (lf 117110136348821) (lf 107212853313564) (lf 117110136348821) (lf 117110136348821)) (node (lf 12752191671) (lf 7896017198347805163550) (lf 12752191671) (lf 12752191671)) (node (lf 999917878962077846) (lf 76971317280780) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 115457138711704186097745982) (lf 130849803452452) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 837756402579759250) (lf 963864889196724268) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 4228341807) (lf 891801246435426318) (lf 4228341807) (lf 4228341807)) (node (lf 6376087631) (lf 882783597793673230) (lf 6376087631) (lf 6376087631)) (node (lf 3473693) (lf 130849803452466) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3391829) (lf 4764803079) (lf 4764803079)) (node (lf 26940786647049) (lf 138549404860492) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035269) (lf 666607514997129224) (lf 128107132035269) (lf 128107132035269)) (node (lf 138554573168812) (lf 1071938083094380564) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 81605370723237347941498886) (lf 774708755769425936) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7583703085) (lf 6346391615862070296604) (lf 7583703085) (lf 7583703085)) (node (lf 5436465225) (lf 639588115316588556) (lf 5436465225) (lf 5436465225)) (node (lf 8523800663) (lf 7453376403172240179226) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256777044238889312262) (lf 878296495940796446) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12416639145) (lf 8043735266125826129950) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 8707773006888699510796) (lf 14564384981) (lf 14564384981)) (node (lf 3162371) (lf 1071965570347876390) (lf 3162371) (lf 3162371))) (node (node (lf 86322065875085) (lf 981880387217866798) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819226783) (lf 84671052791834) (lf 12819226783) (lf 12819226783)) (node (lf 17114587343) (lf 78073245089806) (lf 17114587343) (lf 17114587343)) (node (lf 3211559) (lf 909835981883523142) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605869319544422404) (lf 3178857) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 163830319906826) (lf 1135023665269669972) (lf 163830319906826) (lf 163830319906826)) (node (lf 1486237360290619402) (lf 8559964864919107715080) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 140203773452495) (lf 82471291240470) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 82209907429036952849072136) (lf 734173610880778264) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3691421747) (lf 8043564128240474112028) (lf 3691421747) (lf 3691421747)) (node (lf 50033618231379) (lf 8707529812508821061644) (lf 50033618231379) (lf 50033618231379)) (node (lf 8389615675) (lf 130849265991716) (lf 8389615675) (lf 8389615675))) (node (node (lf 84628054252200188107194376) (lf 981891931754414110) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8254873627) (lf 9372026949020989390894) (lf 8254873627) (lf 8254873627)) (node (lf 50033349713947) (lf 675618011847245838) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293449) (lf 1126030756914511910) (lf 3293449) (lf 3293449))) (node (node (lf 52228882915343) (lf 1144013272338382900) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548449) (lf 130850541649970) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 7231817312605183361044) (lf 1827025) (lf 1827025)) (node (lf 3309875) (lf 1062960569982271562) (lf 3309875) (lf 3309875)))) (node (node (node (lf 5033287691) (lf 3482023) (lf 5033287691) (lf 5033287691)) (node (lf 103365905588364) (lf 1144046257687216240) (lf 103365905588364) (lf 103365905588364)) (node (lf 61028197556295) (lf 891787497707978760) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192107217) (lf 8560199059796312801302) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7674638256168252833928) (lf 1080953530968047640) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103366442524820) (lf 8043708243428550230044) (lf 103366442524820) (lf 103366442524820)) (node (lf 121510330671253) (lf 909804095509135372) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020102025499227422780) (lf 1071965570347876388) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 50029859676187) (lf 954855490918711336) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094009373) (lf 1135023662652096588) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 882783596853903374) (lf 6241869853) (lf 6241869853)) (node (lf 3293461) (lf 1044946171204288562) (lf 3293461) (lf 3293461))) (node (node (lf 8191210140627843104910) (lf 900822190994817082) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14228693186) (lf 1126030759531855982) (lf 14228693186) (lf 14228693186)) (node (lf 16040911047) (lf 1044916484390043668) (lf 16040911047) (lf 16040911047)) (lf 3547567)))) (node (node (node (node (lf 1409359877) (lf 3391821) (lf 1409359877) (lf 1409359877)) (node (lf 25841275035655) (lf 1117002669690388552) (lf 25841275035655) (lf 25841275035655)) (node (lf 57729259970569) (lf 639585917232857096) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129196200) (lf 891794097999233044) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 11544002701) (lf 3359103) (lf 11544002701) (lf 11544002701)) (node (lf 130854635831471) (lf 6641539518842936737816) (lf 130854635831471) (lf 130854635831471)) (node (lf 131406606491847) (lf 891787498513547272) (lf 131406606491847) (lf 131406606491847)) (node (lf 16980287669) (lf 882790193923768346) (lf 16980287669) (lf 16980287669))) (node (node (lf 954862087519248530) (lf 954870333855924252) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1515577) (lf 837756397210255390) (lf 1515577) (lf 1515577)) (node (lf 122060220711062) (lf 76973733199884) (lf 122060220711062) (lf 122060220711062)) (node (lf 140204578693311) (lf 5503336486) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 981886983952621714) (lf 1135001675037114412) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228309023) (lf 88520216461326) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 882783600209592334) (lf 8523604055) (lf 8523604055)) (node (lf 3408159) (lf 909834882371895364) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3424599) (lf 2617434119) (lf 2617434119)) (node (lf 89464347826477860678565896) (lf 963883580894396494) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 128107132035209) (lf 8559955857719852957704) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826572574799) (lf 693636813906198550) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113811198713999) (lf 837759150552727568) (lf 113811198713999) (lf 113811198713999)) (node (lf 11879702701) (lf 711654508132024348) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 639588118403596300) (lf 7583965261) (lf 7583965261)) (node (lf 2039929) (lf 8707773014585280905242) (lf 2039929) (lf 2039929))) (node (node (lf 118209782161559) (lf 837759151492251678) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622745) (lf 9371927861033094037534) (lf 12416622745) (lf 12416622745)) (node (lf 14564368585) (lf 1071933684510769164) (lf 14564368585) (lf 14564368585)) (node (lf 3260675) (lf 1071967769371164710) (lf 3260675) (lf 3260675))) (node (node (lf 103914386137229) (lf 1144009973803499566) (lf 103914386137229) (lf 103914386137229)) (node (lf 1056831) (lf 1125984577896005658) (lf 1056831) (lf 1056831)) (node (lf 778329) (lf 8781713106670514438158) (lf 778329) (lf 778329)) (node (lf 3326247) (lf 9224281872839343685702) (lf 3326247) (lf 3326247)))) (node (node (node (lf 110512261243017) (lf 3178861) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288703013) (lf 1080981569252753494) (lf 3288703013) (lf 3288703013)) (node (lf 44535388921925) (lf 74769341120520) (lf 44535388921925) (lf 44535388921925)) (node (lf 1144046262788341934) (lf 82468875419670) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 114908697059469) (lf 783715955561054232) (lf 114908697059469) (lf 114908697059469)) (node (lf 1482805) (lf 7379535384781250838556) (lf 1482805) (lf 1482805)) (node (lf 1522266157846528083) (lf 675616915422625804) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204713140443) (lf 127550328553508) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 101715094462601) (lf 1135014319085289502) (lf 101715094462601) (lf 101715094462601)) (node (lf 104466222637210) (lf 7896107283534492270646) (lf 104466222637210) (lf 104466222637210)) (node (lf 104576584825608357357895706) (lf 8781325797102559870990) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326221) (lf 1044942872669356082) (lf 3326221) (lf 3326221))) (node (node (lf 86441664369572614550798350) (lf 100066497495094) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9445588753034933305504) (lf 137447141163041) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1810641) (lf 8781343814799604269076) (lf 1810641) (lf 1810641)) (node (lf 3359031) (lf 1044946172144058442) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 129754989961356) (lf 1144052856904466556) (lf 129754989961356) (lf 129754989961356)) (node (lf 61028197523471) (lf 1062924286098194440) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057660081) (lf 82471291600918) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84672462880915) (lf 734173611149213724) (lf 84672462880915) (lf 84672462880915)) (node (lf 34638307680295) (lf 9150566931048665137180) (lf 34638307680295) (lf 34638307680295)) (node (lf 1761367) (lf 76973733085196) (lf 1761367) (lf 1761367)) (node (lf 16980599005) (lf 1071967769371164708) (lf 16980599005) (lf 16980599005))) (node (node (lf 50029859659787) (lf 1116985077504344104) (lf 50029859659787) (lf 50029859659787)) (node (lf 12685107373) (lf 137449759055994) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 1062927584633077774) (lf 8389369933) (lf 8389369933)) (node (lf 3326231) (lf 1126010965704917042) (lf 3326231) (lf 3326231))) (node (node (lf 270365) (lf 963872585778118714) (lf 270365) (lf 270365)) (node (lf 47833655336967) (lf 5534653800828964536328) (lf 47833655336967) (lf 47833655336967)) (node (lf 66528037642281) (lf 891794094777843732) (lf 66528037642281) (lf 66528037642281)) (lf 3293509)))) (node (node (node (node (lf 2483134469) (lf 3408207) (lf 2483134469) (lf 2483134469)) (node (lf 1324087979945549830) (lf 1144024269602144328) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 119310502125765) (lf 8559928836122088685576) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129722466349) (lf 909808496508747796) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 17043571204103) (lf 3473791) (lf 17043571204103) (lf 17043571204103)) (node (lf 130854635823246) (lf 8855211858086892765208) (lf 130854635823246) (lf 130854635823246)) (node (lf 8781650092566125297862) (lf 8560199052099731406856) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16644735156) (lf 1062934181702942746) (lf 16644735156) (lf 16644735156))) (node (node (lf 30238650343447) (lf 981891931620196380) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639543) (lf 8855274911780210950174) (lf 8120639543) (lf 8120639543)) (node (lf 8120901719) (lf 8560172032700990390284) (lf 8120901719) (lf 8120901719)) (node (lf 1056895) (lf 7919255590) (lf 1056895) (lf 1056895))) (node (node (lf 51129237069845) (lf 837765199141748782) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341855) (lf 909815645347594260) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 891790799464349710) (lf 8523603999) (lf 8523603999)) (node (lf 3522847) (lf 1044942872669470788) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13745036271623) (lf 3318163) (lf 13745036271623) (lf 13745036271623)) (node (lf 127555698294953) (lf 1117005968225271886) (lf 127555698294953) (lf 127555698294953)) (node (lf 8560262138234951729288) (lf 5682272789415183171592) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1648379043718479918) (lf 82468875304982) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 113261375783055) (lf 954852740864573456) (lf 113261375783055) (lf 113261375783055)) (node (lf 11879686313) (lf 8855148809891132719132) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 5682263784414951669772) (lf 7583965201) (lf 7583965201)) (node (lf 16712016089) (lf 1125984577425915930) (lf 16712016089) (lf 16712016089))) (node (node (lf 963870386017198226) (lf 89620801486878) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16711622809) (lf 8855256905078282829868) (lf 16711622809) (lf 16711622809)) (node (lf 14564270233) (lf 1044912087283597324) (lf 14564270233) (lf 14564270233)) (node (lf 3326211) (lf 7919517734) (lf 3326211) (lf 3326211))) (node (node (lf 8117414157133615939732) (lf 98966985867316) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1056825) (lf 7919157281) (lf 1056825) (lf 1056825)) (node (lf 761945) (lf 675621310516346900) (lf 761945) (lf 761945)) (node (lf 3195179) (lf 1126008766681727046) (lf 3195179) (lf 3195179)))) (node (node (node (lf 109962438312073) (lf 3211631) (lf 109962438312073) (lf 109962438312073)) (node (lf 3020201997) (lf 1144031964036055126) (lf 3020201997) (lf 3020201997)) (node (lf 59928551710733) (lf 909801896485879816) (lf 59928551710733) (lf 59928551710733)) (node (lf 1974385) (lf 82471291338774) (lf 1974385) (lf 1974385))) (node (node (lf 97316510998665) (lf 837759151089598488) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339638464533) (lf 8855274910680699322396) (lf 31339638464533) (lf 31339638464533)) (node (lf 46734814781461) (lf 7453178237092054122508) (lf 46734814781461) (lf 46734814781461)) (node (lf 139654890217690) (lf 909834881834975268) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 119307280490633) (lf 810740302842593320) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548349) (lf 8043735281518988918842) (lf 1548349) (lf 1548349)) (node (lf 138003676356811) (lf 78067876003854) (lf 138003676356811) (lf 138003676356811)) (node (lf 3375377) (lf 1126007667169984562) (lf 3375377) (lf 3375377))) (node (node (lf 122606218076311) (lf 963870386754863158) (lf 122606218076311) (lf 122606218076311)) (node (lf 1613893) (lf 127550328815649) (lf 1613893) (lf 1613893)) (node (lf 1712289) (lf 882786895388770324) (lf 1712289) (lf 1712289)) (node (lf 3391803) (lf 1071984262045827154) (lf 3391803) (lf 3391803)))) (node (node (node (lf 24740152582149) (lf 3473785) (lf 24740152582149) (lf 24740152582149)) (node (lf 3288719375) (lf 8043483056850111528976) (lf 3288719375) (lf 3288719375)) (node (lf 114912858300615) (lf 882780298319118344) (lf 114912858300615) (lf 114912858300615)) (node (lf 9445818464107209818288) (lf 1071939182606008342) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 46731190542357) (lf 783715955829489692) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424633258007) (lf 8043537107742221467678) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003799) (lf 76971317182476) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980353213) (lf 7919517732) (lf 16980353213) (lf 16980353213))) (node (node (lf 10404368998033204142090) (lf 810742501865848876) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12685058205) (lf 1071945231127920648) (lf 12685058205) (lf 12685058205)) (node (lf 16980353243) (lf 891790796242960398) (lf 16980353243) (lf 16980353243)) (node (lf 3473689) (lf 7919517746) (lf 3473689) (lf 3473689))) (node (node (lf 1319069) (lf 1116994973108994106) (lf 1319069) (lf 1319069)) (node (lf 1468220762757849094) (lf 630578717978099720) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1621357445551554600) (lf 81371779710996) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3227975))))) (node (node (node (node (node (lf 90117) (lf 3457353) (lf 90117) (lf 90117)) (node (lf 29140078338053) (lf 109964249628744) (lf 29140078338053) (lf 29140078338053)) (node (lf 1035945575865442498) (lf 8559919828922833928200) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136905372803273) (lf 8560172037099036901396) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 42334217805837) (lf 3375485) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468943) (lf 7822203192758487072784) (lf 7449468943) (lf 7449468943)) (node (lf 131405666967695) (lf 1062924286098292744) (lf 131405666967695) (lf 131405666967695)) (node (lf 974899) (lf 1062934181702828058) (lf 974899) (lf 974899))) (node (node (lf 99516339658901) (lf 900809546141335580) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855638) (lf 8043564129339985739806) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441649815) (lf 882782497342373900) (lf 119311441649815) (lf 119311441649815)) (node (lf 115457138711704186634747998) (lf 1071986461069115428) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 120407060603027) (lf 107213927055404) (lf 120407060603027) (lf 120407060603027)) (node (lf 9298010295745849426076) (lf 76974471659532) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1135028616763703452) (lf 1071934784022134798) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3375389) (lf 1071986461069115442) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3227987) (lf 1006706695) (lf 1006706695)) (node (lf 22542605918217) (lf 119857706909772) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906183) (lf 5682263782215928414216) (lf 128107668906183) (lf 128107668906183)) (node (lf 1639378441399271468) (lf 8781695095570539806740) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 25840603750407) (lf 734172510832263184) (lf 25840603750407) (lf 25840603750407)) (node (lf 7583703087) (lf 7822320290746845429784) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092016033906830) (lf 8781695088973470040072) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69827109511255) (lf 882790194863439898) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 47832447049751) (lf 1144003926019784732) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639529) (lf 8043681222930297585694) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 8707754992490189996044) (lf 8120901705) (lf 8120901705)) (node (lf 2105597) (lf 107760058925094) (lf 2105597) (lf 2105597))) (node (node (lf 85837127663781805736280084) (lf 927837191689322542) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819292335) (lf 1044917583901630486) (lf 12819292335) (lf 12819292335)) (node (lf 14967038159) (lf 909805197973864462) (lf 14967038159) (lf 14967038159)) (node (lf 3309861) (lf 1062957272118689860) (lf 3309861) (lf 3309861)))) (node (node (node (lf 40134926016521) (lf 3490145) (lf 40134926016521) (lf 40134926016521)) (node (lf 3959808045) (lf 981901277938794580) (lf 3959808045) (lf 3959808045)) (node (lf 50032947060747) (lf 7305586267904576503816) (lf 50032947060747) (lf 50032947060747)) (node (lf 140203907735759) (lf 82468875321366) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 82208726765350394861289480) (lf 1134996725959720976) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16174686353) (lf 8043537106642709839900) (lf 16174686353) (lf 16174686353)) (node (lf 14027399313) (lf 7305577262904345001996) (lf 14027399313) (lf 14027399313)) (node (lf 8523849851) (lf 5503238180) (lf 8523849851) (lf 8523849851))) (node (node (lf 84628054144109948558278664) (lf 963859941058854942) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 8254906427) (lf 7822239238048180518958) (lf 8254906427) (lf 8254906427)) (node (lf 51133398212635) (lf 7453151216593801478158) (lf 51133398212635) (lf 51133398212635)) (node (lf 3514795) (lf 1071986461069115430) (lf 3514795) (lf 3514795))) (node (node (lf 34636696870935) (lf 1080962877555081268) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564833) (lf 8657715250) (lf 1564833) (lf 1564833)) (node (lf 106390194915959185433296928) (lf 8781325800401094754324) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3457325) (lf 1071965570885075014) (lf 3457325) (lf 3457325)))) (node (node (node (lf 5033271307) (lf 3408241) (lf 5033271307) (lf 5033271307)) (node (lf 90673421238059478307602444) (lf 1144034163059310682) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1695823) (lf 1125974681820889096) (lf 1695823) (lf 1695823)) (node (lf 111225898279995991730552880) (lf 8560181045397803286550) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 7674566190327676371080) (lf 954852741401444376) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11363464596172608667668) (lf 954848888547278876) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 119311307415701) (lf 76969169682444) (lf 119311307415701) (lf 119311307415701)) (node (lf 2072701) (lf 108857154650148) (lf 2072701) (lf 2072701))) (node (node (lf 7969822190145161560200) (lf 92369916100648) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4094074925) (lf 1080973869248512072) (lf 4094074925) (lf 4094074925)) (node (lf 6241869909) (lf 1071934784022020110) (lf 6241869909) (lf 6241869909)) (node (lf 3522833) (lf 1071965570347876402) (lf 3522833) (lf 3522833))) (node (node (lf 122608365592727) (lf 1135007172595253302) (lf 122608365592727) (lf 122608365592727)) (node (lf 1459212463857246212) (lf 1126027460996972648) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 15436628130) (lf 81367216209940) (lf 15436628130) (lf 15436628130)) (node (lf 3473729) (lf 1062977063327989864) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597587) (lf 3244363) (lf 1597587) (lf 1597587)) (node (lf 1315079681179164676) (lf 963880284506996808) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 57729259987013) (lf 5534662808028219293704) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621465800) (lf 9224254823753788719124) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 94568470151309) (lf 3473789) (lf 94568470151309) (lf 94568470151309)) (node (lf 131403519221903) (lf 5829873772398985314328) (lf 131403519221903) (lf 131403519221903)) (node (lf 131406606491851) (lf 8560172030501967134728) (lf 131406606491851) (lf 131406606491851)) (node (lf 16980582613) (lf 84667898576922) (lf 16980582613) (lf 16980582613))) (node (node (lf 810733705035423890) (lf 927831143905607708) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 104465954168982) (lf 8043591150937750011934) (lf 104465954168982) (lf 104465954168982)) (node (lf 122060287959190) (lf 1044912086343630860) (lf 122060287959190) (lf 122060287959190)) (node (lf 115457138711701987074490430) (lf 107756703334438) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 981871590655615122) (lf 981879287706239020) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228341791) (lf 88520216166414) (lf 4228341791) (lf 4228341791)) (node (lf 8523604059) (lf 8560172033800502018062) (lf 8523604059) (lf 8523604059)) (node (lf 3490077) (lf 137447141720114) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543626759) (lf 3424597) (lf 1543626759) (lf 1543626759)) (node (lf 57727112224777) (lf 138551552344140) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 7231790284410349322248) (lf 114912455598217) (lf 114912455598217)) (node (lf 16108069036) (lf 693636808537489430) (lf 16108069036) (lf 16108069036))) (node (node (lf 81605370723245044522893318) (lf 783715955024183312) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3288670225) (lf 6420178592157042720796) (lf 3288670225) (lf 3288670225)) (node (lf 7583965263) (lf 639588115450806284) (lf 7583965263) (lf 7583965263)) (node (lf 8523800631) (lf 891797394118197274) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256777044239291965446) (lf 783715955963707422) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12416639129) (lf 8855419026968287068190) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 909804098462236684) (lf 14564384969) (lf 14564384969)) (node (lf 3195139) (lf 108859570569254) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186389) (lf 1080959579020197934) (lf 103914386186389) (lf 103914386186389)) (node (lf 17114325167) (lf 88521021767706) (lf 17114325167) (lf 17114325167)) (node (lf 14966972575) (lf 8707908115977032499214) (lf 14966972575) (lf 14966972575)) (node (lf 3227943) (lf 8560199086184591867974) (lf 3227943) (lf 3227943)))) (node (node (node (lf 92919001391241) (lf 3211625) (lf 92919001391241) (lf 92919001391241)) (node (lf 163831125213194) (lf 1135023667417153620) (lf 163831125213194) (lf 163831125213194)) (node (lf 119860593516738) (lf 675614718815289352) (lf 119860593516738) (lf 119860593516738)) (node (lf 140203773452463) (lf 882787994900512790) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 82209907429036952849055752) (lf 756694357796782104) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3959857203) (lf 6862999529118679597084) (lf 3959857203) (lf 3959857203)) (node (lf 5839167571) (lf 8781316788803793485836) (lf 5839167571) (lf 5839167571)) (node (lf 68727731871803) (lf 7919157284) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 84122774184073) (lf 1080953531370700830) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550665754) (lf 7896026217641687826484) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626072694811) (lf 7305586271203111387150) (lf 67626072694811) (lf 67626072694811)) (node (lf 3326217) (lf 891820483057057842) (lf 3326217) (lf 3326217))) (node (node (lf 52231030431771) (lf 837769597188259894) (lf 52231030431771) (lf 52231030431771)) (node (lf 1515697) (lf 7919255585) (lf 1515697) (lf 1515697)) (node (lf 2105567) (lf 7453178241490100633620) (lf 2105567) (lf 2105567)) (node (lf 3375413) (lf 1071967769371230282) (lf 3375413) (lf 3375413)))) (node (node (node (lf 221195) (lf 3506545) (lf 221195) (lf 221195)) (node (lf 129754989985965) (lf 1135043456478969976) (lf 129754989985965) (lf 129754989985965)) (node (lf 43435743043599) (lf 909801896485896200) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192074449) (lf 909809596020375574) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10134659219) (lf 1116982327987077144) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 8043735265026314502172) (lf 1499191) (lf 1499191)) (node (lf 14832803989) (lf 76971317166092) (lf 14832803989) (lf 14832803989)) (node (lf 114852675792889672121417788) (lf 108859570569252) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 32437539397643) (lf 963862690173468712) (lf 32437539397643) (lf 32437539397643)) (node (lf 8389107757) (lf 88520082333708) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 891790796242862094) (lf 6241820749) (lf 6241820749)) (node (lf 3211543) (lf 1062960569982206002) (lf 3211543) (lf 3211543))) (node (node (lf 8191210140627843072142) (lf 102265520750650) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1630279) (lf 137449758998646) (lf 1630279) (lf 1630279)) (node (lf 130857454854342) (lf 1071938082556919828) (lf 130857454854342) (lf 130857454854342)) (lf 3178821)))) (node (node (node (node (lf 2483101701) (lf 3440973) (lf 2483101701) (lf 2483101701)) (node (lf 30239321546759) (lf 1135017068199903304) (lf 30239321546759) (lf 30239321546759)) (node (lf 99135164195684672269221896) (lf 7231763262812585050120) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1941613) (lf 909808494092828692) (lf 1941613) (lf 1941613))) (node (node (lf 94568470151309) (lf 3383707) (lf 94568470151309) (lf 94568470151309)) (node (lf 130853696299150) (lf 6862900447727854010392) (lf 130853696299150) (lf 130853696299150)) (node (lf 122609439662223) (lf 8560181037701221892104) (lf 122609439662223) (lf 122609439662223)) (node (lf 16913465556) (lf 891797393312727066) (lf 16913465556) (lf 16913465556))) (node (node (lf 954862087519273109) (lf 963859940924637212) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3825655861) (lf 7600896314765679738910) (lf 3825655861) (lf 3825655861)) (node (lf 1777753) (lf 1125976880844259340) (lf 1777753) (lf 1777753)) (node (lf 1153061709118423230) (lf 127550328553510) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1286173) (lf 1144008874291871788) (lf 1286173) (lf 1286173)) (node (lf 8523341879) (lf 81372517810196) (lf 8523341879) (lf 8523341879)) (node (lf 6376054815) (lf 891790797048430606) (lf 6376054815) (lf 6376054815)) (node (lf 3440927) (lf 8707773037675025088580) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3359067) (lf 4764917767) (lf 4764917767)) (node (lf 128104984289417) (lf 963883583041880142) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668906121) (lf 8707529810309797806088) (lf 128107668906121) (lf 128107668906121)) (node (lf 69826572574767) (lf 82465922514966) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113811198828687) (lf 900809545336029200) (lf 113811198828687) (lf 113811198828687)) (node (lf 11879702697) (lf 7600770212876601507868) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 8707502790911056789516) (lf 5436448785) (lf 5436448785)) (node (lf 13872528070710259286072) (lf 9224281848650087874586) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 118209782210711) (lf 878304192522305566) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711622837) (lf 7822203205952626606120) (lf 16711622837) (lf 16711622837)) (node (lf 16711885013) (lf 76973733462028) (lf 16711885013) (lf 16711885013)) (node (lf 3285391) (lf 111058593857574) (lf 3285391) (lf 3285391))) (node (node (lf 121506572181645) (lf 819754099167117364) (lf 121506572181645) (lf 121506572181645)) (node (lf 499769) (lf 8657354788) (lf 499769) (lf 499769)) (node (lf 778321) (lf 1062927585304739854) (lf 778321) (lf 778321)) (node (lf 3424553) (lf 1044943972181098566) (lf 3424553) (lf 3424553)))) (node (node (node (lf 92369178460297) (lf 3244397) (lf 92369178460297) (lf 92369178460297)) (node (lf 3288702989) (lf 1117010366271782998) (lf 3288702989) (lf 3288702989)) (node (lf 51132458688581) (lf 74770146426888) (lf 51132458688581) (lf 51132458688581)) (node (lf 1080995317645164718) (lf 1044917583901769750) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 97316511015049) (lf 878297595049787416) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339638579237) (lf 837755297698627612) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 675616917838544908) (lf 1744981) (lf 1744981)) (node (lf 140204713140411) (lf 129749620244516) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 119307280507017) (lf 1144003926154002462) (lf 119307280507017) (lf 119307280507017)) (node (lf 137451705696443) (lf 8043681238323460374586) (lf 137451705696443) (lf 137451705696443)) (node (lf 138003542139083) (lf 675618017350172686) (lf 138003542139083) (lf 138003542139083)) (node (lf 3211535) (lf 1062957271447273522) (lf 3211535) (lf 3211535))) (node (node (lf 86441664369572614550765582) (lf 107214598144054) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1614019) (lf 107760058925089) (lf 1614019) (lf 1614019)) (node (lf 1810593) (lf 9224065672569438814228) (lf 1810593) (lf 1810593)) (node (lf 3424567) (lf 8781713139655863271498) (lf 3424567) (lf 3424567)))) (node (node (node (lf 24740152582155) (lf 3408249) (lf 24740152582155) (lf 24740152582155)) (node (lf 1062952877965025420) (lf 7822104113566684741648) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 61029271330831) (lf 1071931485487153160) (lf 61029271330831) (lf 61029271330831)) (node (lf 132506789224625) (lf 1044917584841736214) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1220629) (lf 878288799225069596) (lf 1220629) (lf 1220629)) (node (lf 65425170161715) (lf 9298140883638609985564) (lf 65425170161715) (lf 65425170161715)) (node (lf 65426915254343) (lf 1125976880844144652) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980598973) (lf 1126010965704917028) (lf 16980598973) (lf 16980598973))) (node (node (lf 50031738740763) (lf 1134999476013858856) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107357) (lf 630578723279699976) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 1071934784022036494) (lf 6241755165) (lf 6241755165)) (node (lf 3375385) (lf 127550328815666) (lf 3375385) (lf 3375385))) (node (node (lf 270361) (lf 981886984287633466) (lf 270361) (lf 270361)) (node (lf 47834057990151) (lf 5682227753418909384712) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129453998121) (lf 909808493555761172) (lf 62129453998121) (lf 62129453998121)) (lf 3342661)))) (node (node (node (node (lf 4630618117) (lf 3457359) (lf 4630618117) (lf 4630618117)) (node (lf 1324087980348203014) (lf 113260637044812) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 128106595147973) (lf 8707502788712033533960) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792233005) (lf 9224281845351552991252) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 25840603766799) (lf 3506559) (lf 25840603766799) (lf 25840603766799)) (node (lf 1450033) (lf 7822203197156533583896) (lf 1450033) (lf 1450033)) (node (lf 8191291231262545068174) (lf 1044909887320637448) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16913170612) (lf 1071941381091901466) (lf 16913170612) (lf 16913170612))) (node (node (lf 47830836387863) (lf 1080953531236483100) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825639465) (lf 9150422816960100646942) (lf 3825639465) (lf 3825639465)) (node (lf 5973401625) (lf 8707745985290935238668) (lf 5973401625) (lf 5973401625)) (node (lf 1056893) (lf 909834881834975270) (lf 1056893) (lf 1056893))) (node (node (lf 33537051025421) (lf 900815593925050414) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819325111) (lf 81371779571732) (lf 12819325111) (lf 12819325111)) (node (lf 14967070935) (lf 909805195557945358) (lf 14967070935) (lf 14967070935)) (node (lf 3178789) (lf 1071964470836346948) (lf 3178789) (lf 3178789)))) (node (node (node (lf 40133852209159) (lf 3375457) (lf 40133852209159) (lf 40133852209159)) (node (lf 127555161366664) (lf 1135020366734786638) (lf 127555161366664) (lf 127555161366664)) (node (lf 8560262142083443769480) (lf 675614713312362504) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1648386740299874350) (lf 1044917583901655062) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 927837191354318991) (lf 963859940119330832) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11879686289) (lf 9150296715071022415900) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 666609713080860684) (lf 14027448521) (lf 14027448521)) (node (lf 16712016057) (lf 9224434971037418749978) (lf 16712016057) (lf 16712016057))) (node (node (lf 963870386419851410) (lf 107212987531294) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 9150418326558640242840) (lf 837764093791649836) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 16711884953) (lf 8781713105571002810380) (lf 16711884953) (lf 16711884953)) (node (lf 3350935) (lf 137447141425190) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939724) (lf 927840490224205876) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96718788214909369626001440) (lf 111055640870945) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761937) (lf 675621311321653268) (lf 761937) (lf 761937)) (node (lf 3244331) (lf 8707908146763358076998) (lf 3244331) (lf 3244331)))) (node (node (node (lf 900812294652559497) (lf 3244399) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 7315234853) (lf 1144031966183538774) (lf 7315234853) (lf 7315234853)) (node (lf 44535388872717) (lf 74772293910536) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856946281) (lf 7305793441184017317910) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114908697043081) (lf 878304192119652376) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538661720085) (lf 9150422815860589019164) (lf 33538661720085) (lf 33538661720085)) (node (lf 51132995510293) (lf 693631313932140556) (lf 51132995510293) (lf 51132995510293)) (node (lf 139654890217658) (lf 1044942872669356068) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 119309428007049) (lf 819747502097350696) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094124085) (lf 8855419042361449857082) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356763) (lf 882783596853886990) (lf 138003676356763) (lf 138003676356763)) (node (lf 3408145) (lf 909835981346619442) (lf 3408145) (lf 3408145))) (node (node (lf 105014032031887) (lf 963877534855512118) (lf 105014032031887) (lf 105014032031887)) (node (lf 46734412161093) (lf 7919517729) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445732885817342951584) (lf 81369363677204) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3350935) (lf 127551268520018) (lf 3350935) (lf 3350935)))) (node (node (node (lf 24740957921293) (lf 3506553) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026184060967) (lf 6198817656675055681552) (lf 61026184060967) (lf 61026184060967)) (node (lf 131405666967755) (lf 891787497708077064) (lf 131405666967755) (lf 131405666967755)) (node (lf 9445818464106941382832) (lf 1125982378402955286) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 46732801155093) (lf 810737553593761820) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638307581975) (lf 6862963501421172195358) (lf 34638307581975) (lf 34638307581975)) (node (lf 65427317907479) (lf 1044912086343532556) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445872513899808129212) (lf 137447141425188) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10404369013426366930954) (lf 819749701120606252) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 16980091061) (lf 88519813808136) (lf 16980091061) (lf 16980091061)) (node (lf 14832853149) (lf 909805195020877838) (lf 14832853149) (lf 14832853149)) (node (lf 3490073) (lf 137447141425202) (lf 3490073) (lf 3490073))) (node (node (lf 1319065) (lf 1135009371618508858) (lf 1319065) (lf 1319065)) (node (lf 127007486189767) (lf 7231754255613330292744) (lf 127007486189767) (lf 127007486189767)) (node (lf 1621361843598065704) (lf 1125981278890770452) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3260743))))) (node (node (node (node (node (lf 90119) (lf 3539273) (lf 90119) (lf 90119)) (node (lf 10773132750418941878276) (lf 927851485340483656) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1646665) (lf 8707493781512778776584) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 8707745989688981749780) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61027123585063) (lf 8043618164838932889616) (lf 61027123585063) (lf 61027123585063)) (node (lf 122609439695047) (lf 1071931485487251464) (lf 122609439695047) (lf 122609439695047)) (node (lf 1007699) (lf 1125984577425539098) (lf 1007699) (lf 1007699))) (node (node (lf 117108525703317) (lf 900827138327379996) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407757334) (lf 6715425577628246376478) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 122609976533143) (lf 891789696731332620) (lf 122609976533143) (lf 122609976533143)) (node (lf 115457138711704186634747966) (lf 129750291808292) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 120409073885339) (lf 927836092177694764) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564735) (lf 88520215805966) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 78073244827662) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 129750291808306) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3277139) (lf 1543577607) (lf 1543577607)) (node (lf 57727112241189) (lf 131952334995532) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502125705) (lf 666607514057605128) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104396091565) (lf 8781713109969049321492) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 43433863667727) (lf 734173610343907344) (lf 43433863667727) (lf 43433863667727)) (node (lf 3288703017) (lf 9372062965723380514840) (lf 3288703017) (lf 3288703017)) (node (lf 1712209) (lf 1044909888260341768) (lf 1712209) (lf 1712209)) (node (lf 69827109511223) (lf 8707745992987516633114) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 10256632915856673923078) (lf 756694358199435294) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 8120639513) (lf 981871586225782814) (lf 8120639513) (lf 8120639513)) (node (lf 5973286937) (lf 891789699952721932) (lf 5973286937) (lf 5973286937)) (node (lf 2105593) (lf 108857154650150) (lf 2105593) (lf 2105593))) (node (node (lf 85837127663781805736280076) (lf 954858789453594670) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819292319) (lf 82471291199510) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 1044913185855520782) (lf 17114587351) (lf 17114587351)) (node (lf 3326245) (lf 9224434994127162933316) (lf 3326245) (lf 3326245)))) (node (node (node (lf 40134926082057) (lf 3514795) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154485259) (lf 1080980469741125716) (lf 3154485259) (lf 3154485259)) (node (lf 1486230763086635018) (lf 7453160220494521352200) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 140203907735727) (lf 1044917583901671446) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 82209907356971112272592904) (lf 1144003925214478352) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8855234388183685070992) (lf 8043555121041219354652) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948497) (lf 7453151215494289850380) (lf 16174948497) (lf 16174948497)) (node (lf 69827377979483) (lf 127550328455204) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 84628054252200188107210772) (lf 963877533244899358) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 3959840795) (lf 8043618181331607306286) (lf 3959840795) (lf 3959840795)) (node (lf 52232909840411) (lf 666610815679496206) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 129750291808294) (lf 3547567) (lf 3547567))) (node (node (lf 52228882915351) (lf 1116991674574110772) (lf 52228882915351) (lf 52228882915351)) (node (lf 1548473) (lf 17247649842) (lf 1548473) (lf 1548473)) (node (lf 1827037) (lf 675621315885056020) (lf 1827037) (lf 1827037)) (node (lf 3506479) (lf 1126008766682021958) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1812062219) (lf 3441009) (lf 1812062219) (lf 1812062219)) (node (lf 130304007577741) (lf 1117024659922944112) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535523139655) (lf 74770146443272) (lf 44535523139655) (lf 44535523139655)) (node (lf 111225898279994892218925104) (lf 891795197510860822) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 7674638256168252850316) (lf 963859940656201752) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416622741) (lf 981870486714155036) (lf 12416622741) (lf 12416622741)) (node (lf 14564368533) (lf 882782497342259212) (lf 14564368533) (lf 14564368533)) (node (lf 14020102025499227553884) (lf 1044943972181000228) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1269787) (lf 107213658619944) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 1135017065582264392) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 78073244712974) (lf 6241869901) (lf 6241869901)) (node (lf 3178773) (lf 108859570569266) (lf 3178773) (lf 3178773))) (node (node (lf 8191075032088930599054) (lf 1135014320695902262) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13423386818) (lf 1126029660020228204) (lf 13423386818) (lf 13423386818)) (node (lf 16040927463) (lf 882786895388786708) (lf 16040927463) (lf 16040927463)) (node (lf 3506497) (lf 1071984262582747240) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 13020446866) (lf 3293515) (lf 13020446866) (lf 13020446866)) (node (lf 1315079681447600132) (lf 981894680869027912) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 40136939708425) (lf 639585916293333000) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621465768) (lf 891794095583313940) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 10470162573) (lf 3506557) (lf 10470162573) (lf 10470162573)) (node (lf 131404458745999) (lf 6862891440528599253016) (lf 131404458745999) (lf 131404458745999)) (node (lf 122609439694991) (lf 8707745983091911983112) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980582581) (lf 84670314496026) (lf 16980582581) (lf 16980582581))) (node (node (lf 954848893111279762) (lf 927848736091652124) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12349530262) (lf 7379517371482252951582) (lf 12349530262) (lf 12349530262)) (node (lf 118761685827734) (lf 1062926485121548300) (lf 118761685827734) (lf 118761685827734)) (node (lf 140204578824415) (lf 108856349179942) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 981886983952629915) (lf 1080958479508570156) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341883) (lf 1044923633766301710) (lf 8523341883) (lf 8523341883)) (node (lf 6376087583) (lf 8707745986390446866446) (lf 6376087583) (lf 6376087583)) (node (lf 3522845) (lf 891820483862380612) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3539285) (lf 2617368583) (lf 2617368583)) (node (lf 89462576903014139050622984) (lf 139648916504652) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128107668906181) (lf 7305577260705321746440) (lf 128107668906181) (lf 128107668906181)) (node (lf 16913375404) (lf 693636809342795798) (lf 16913375404) (lf 16913375404))) (node (node (lf 96217938927759) (lf 810737552788455440) (lf 96217938927759) (lf 96217938927759)) (node (lf 7583703081) (lf 6641539521041959993372) (lf 7583703081) (lf 7583703081)) (node (lf 5436465169) (lf 639588116256112652) (lf 5436465169) (lf 5436465169)) (node (lf 7986667575) (lf 891797396534116378) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615985504407) (lf 810737553727979550) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622839) (lf 9150566932148176764958) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 1044912086343893004) (lf 16711885015) (lf 16711885015)) (node (lf 3227907) (lf 111056177938470) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230805) (lf 1116988376039227438) (lf 121506572230805) (lf 121506572230805)) (node (lf 17114325151) (lf 1125984577425514522) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 8781695092272004923406) (lf 17114587295) (lf 17114587295)) (node (lf 3260711) (lf 8707773038774536716358) (lf 3260711) (lf 3260711)))) (node (node (node (lf 110511187435657) (lf 3309929) (lf 110511187435657) (lf 110511187435657)) (node (lf 163831125229578) (lf 1144030864524427348) (lf 163831125229578) (lf 163831125229578)) (node (lf 13826089154) (lf 9224047651573859532808) (lf 13826089154) (lf 13826089154)) (node (lf 140203773255855) (lf 891795194289471510) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 79724190736521) (lf 774708756306296856) (lf 79724190736521) (lf 79724190736521)) (node (lf 3959873587) (lf 8043591149838238384156) (lf 3959873587) (lf 3959873587)) (node (lf 6107603027) (lf 666609718583787532) (lf 6107603027) (lf 6107603027)) (node (lf 8523833403) (lf 108856349179940) (lf 8523833403) (lf 8523833403))) (node (node (lf 101715094462613) (lf 1116982328389730334) (lf 101715094462613) (lf 101715094462613)) (node (lf 138001394393243) (lf 8043618184630142189620) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072629275) (lf 7453160223793056235534) (lf 67626072629275) (lf 67626072629275)) (node (lf 3178765) (lf 909834881834975282) (lf 3178765) (lf 3178765))) (node (node (lf 86441664234464075638292494) (lf 900819991971561526) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1515681) (lf 10805493810) (lf 1515681) (lf 1515681)) (node (lf 1826977) (lf 693635711978651668) (lf 1826977) (lf 1826977)) (node (lf 3391797) (lf 111058593923146) (lf 3391797) (lf 3391797)))) (node (node (node (lf 5033385995) (lf 3539313) (lf 5033385995) (lf 5033385995)) (node (lf 129754184654988) (lf 1144050655733727352) (lf 129754184654988) (lf 129754184654988)) (node (lf 52232104534031) (lf 74772293926920) (lf 52232104534031) (lf 52232104534031)) (node (lf 132507191877809) (lf 1044917583902031894) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10403094675) (lf 1134996726496591896) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 9298113862040845713436) (lf 31339772796967) (lf 31339772796967)) (node (lf 14295802005) (lf 1062926485121433612) (lf 14295802005) (lf 14295802005)) (node (lf 14020102025498287898684) (lf 111056177938468) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 50029725442059) (lf 981877088682983464) (lf 50029725442059) (lf 50029725442059)) (node (lf 8389107741) (lf 88520216551438) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 909805195020779534) (lf 8389369941) (lf 8389369941)) (node (lf 3277079) (lf 1071967769371164722) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 927843788759089210) (lf 1318945) (lf 1318945)) (node (lf 47834058006599) (lf 5239505895649074839560) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 81371779612692) (lf 1908841) (lf 1908841)) (lf 3227973)))) (node (node (node (node (lf 4630585349) (lf 3457357) (lf 4630585349) (lf 4630585349)) (node (lf 30239724199943) (lf 1135017070347386952) (lf 30239724199943) (lf 30239724199943)) (node (lf 99135754527527676485877768) (lf 7453124191697502322696) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 68727060930637) (lf 8707773011286746021908) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 1071961176731410574) (lf 8043492068447412797464) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405532684431) (lf 8707754990291166740488) (lf 131405532684431) (lf 131405532684431)) (node (lf 16913465524) (lf 909811792090644506) (lf 16913465524) (lf 16913465524))) (node (node (lf 1237015) (lf 963877533110681628) (lf 1237015) (lf 1237015)) (node (lf 3825655849) (lf 7822257243650597011486) (lf 3825655849) (lf 3825655849)) (node (lf 5973401685) (lf 7453367388276404027404) (lf 5973401685) (lf 5973401685)) (node (lf 9445881521099197104318) (lf 129749620244518) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 15944730714125) (lf 810743601377476654) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228243487) (lf 81367216168980) (lf 4228243487) (lf 4228243487)) (node (lf 8523604047) (lf 8707754993589701623822) (lf 8523604047) (lf 8523604047)) (node (lf 3473695) (lf 909834884787814468) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160329) (lf 981897979403911246) (lf 128105521160329) (lf 128105521160329)) (node (lf 8560262142083443769540) (lf 8781316786604770230280) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129856700463) (lf 82466727821334) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 95668115996815) (lf 89619861962768) (lf 95668115996815) (lf 95668115996815)) (node (lf 11879702673) (lf 7822131141761518780444) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 8781289767206029213708) (lf 7583965257) (lf 7583965257)) (node (lf 113643749955258445145505848) (lf 1044919782925287450) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 819742003801809042) (lf 900809546275553310) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12416524441) (lf 8043618178033072422952) (lf 12416524441) (lf 12416524441)) (node (lf 14564368537) (lf 8707908114877520871436) (lf 14564368537) (lf 14564368537)) (node (lf 3293443) (lf 1126010965704917030) (lf 3293443) (lf 3293443))) (node (node (lf 6936696433977169445004) (lf 837768497676632116) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 499761) (lf 3355754529) (lf 499761) (lf 499761)) (node (lf 1056863) (lf 1071934784559497230) (lf 1056863) (lf 1056863)) (node (lf 3522857) (lf 1062958370959016006) (lf 3522857) (lf 3522857)))) (node (node (node (lf 109961364504713) (lf 3309933) (lf 109961364504713) (lf 109961364504713)) (node (lf 7315267629) (lf 1135024764781297750) (lf 7315267629) (lf 7315267629)) (node (lf 59928551710789) (lf 882780298319003656) (lf 59928551710789) (lf 59928551710789)) (node (lf 1144046262788145326) (lf 1062931982679687190) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 114908697059465) (lf 810737553325326360) (lf 114908697059465) (lf 114908697059465)) (node (lf 33538661834789) (lf 7822257242551085383708) (lf 33538661834789) (lf 33538661834789)) (node (lf 48933972369477) (lf 693631310845132812) (lf 48933972369477) (lf 48933972369477)) (node (lf 139105067032763) (lf 7919255588) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 119309428007063) (lf 774711505823563816) (lf 119309428007063) (lf 119309428007063)) (node (lf 137451571470490) (lf 981886979388571706) (lf 137451571470490) (lf 137451571470490)) (node (lf 121510733373595) (lf 693632413443768334) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244303) (lf 1071964470836232242) (lf 3244303) (lf 3244303))) (node (node (lf 87421577519247) (lf 927841589735833654) (lf 87421577519247) (lf 87421577519247)) (node (lf 1630403) (lf 1044943972181000225) (lf 1630403) (lf 1630403)) (node (lf 1777873) (lf 81366410887188) (lf 1777873) (lf 1777873)) (node (lf 3506487) (lf 9224434997425697816650) (lf 3506487) (lf 3506487)))) (node (node (node (lf 42333143932939) (lf 3424633) (lf 42333143932939) (lf 42333143932939)) (node (lf 1433647) (lf 5829873768000938803216) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 74774709846024) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9445818464107210014928) (lf 1062931983351250966) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 15944596496389) (lf 756694358065217564) (lf 15944596496389) (lf 15944596496389)) (node (lf 30239992635415) (lf 9371927859933582409756) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003847) (lf 76969169698828) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067180221) (lf 129749620506660) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 50031738707979) (lf 1144006675268616232) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091067) (lf 666607520298729480) (lf 16980091067) (lf 16980091067)) (node (lf 8389369885) (lf 78073244729358) (lf 8389369885) (lf 8389369885)) (node (lf 3408153) (lf 129749620506674) (lf 3408153) (lf 3408153))) (node (node (lf 270353) (lf 981891933633462330) (lf 270353) (lf 270353)) (node (lf 1468216364308684806) (lf 630578717038575624) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 66527500509225) (lf 81369363791892) (lf 66527500509225) (lf 66527500509225)) (lf 3162439)))) (node (node (node (node (lf 2483200005) (lf 3490127) (lf 2483200005) (lf 2483200005)) (node (lf 1384489) (lf 116559171977292) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 8781289765007005958152) (lf 110514274869385) (lf 110514274869385)) (node (lf 1639378441600868428) (lf 1044916484390404116) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 43432789811215) (lf 3539327) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288719405) (lf 6715425574329711493144) (lf 3288719405) (lf 3288719405)) (node (lf 8781587041621250719886) (lf 1071931485487513608) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523817079) (lf 84670314594330) (lf 8523817079) (lf 8523817079))) (node (node (lf 47832447000599) (lf 1116982328255512604) (lf 47832447000599) (lf 47832447000599)) (node (lf 3825639449) (lf 9297996769550045495326) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 882782500697964556) (lf 5973385289) (lf 5973385289)) (node (lf 1056889) (lf 1044942872669356070) (lf 1056889) (lf 1056889))) (node (node (lf 51129237069837) (lf 900827139535339566) (lf 51129237069837) (lf 51129237069837)) (node (lf 12819325103) (lf 81372518465556) (lf 12819325103) (lf 12819325103)) (node (lf 14967070927) (lf 8560199055398266290190) (lf 14967070927) (lf 14967070927)) (node (lf 3195173) (lf 107760059039812) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13745036271621) (lf 3408225) (lf 13745036271621) (lf 13745036271621)) (node (lf 127555698237576) (lf 1144027565989544014) (lf 127555698237576) (lf 127555698237576)) (node (lf 8560262142083443753096) (lf 675614713446580232) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 140203907735783) (lf 82471291224086) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113261375897743) (lf 981874338628845584) (lf 113261375897743) (lf 113261375897743)) (node (lf 16174686381) (lf 9297870667660967264284) (lf 16174686381) (lf 16174686381)) (node (lf 16174948559) (lf 666609713215078412) (lf 16174948559) (lf 16174948559)) (node (lf 16711884985) (lf 1125984577426210842) (lf 16711884985) (lf 16711884985))) (node (node (lf 1253401) (lf 927831144039825438) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 8043618180232095678508) (lf 1531963) (lf 1531963)) (node (lf 9150562459341049888920) (lf 1062926485793112076) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3416479) (lf 1062977062656868390) (lf 3416479) (lf 3416479))) (node (node (lf 8117414157133615890572) (lf 954862087988478004) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1564861) (lf 111059332055090) (lf 1564861) (lf 1564861)) (node (lf 1056861) (lf 7305586274501646270484) (lf 1056861) (lf 1056861)) (node (lf 3260715) (lf 1044943973120802886) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1006739467) (lf 3285391) (lf 1006739467) (lf 1006739467)) (node (lf 7315365933) (lf 1080983768276009050) (lf 7315365933) (lf 7315365933)) (node (lf 59928551661581) (lf 1044909887320260616) (lf 59928551661581) (lf 59928551661581)) (node (lf 111225898279995991999184976) (lf 882787995840184342) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 114910844559501) (lf 900809545872900120) (lf 114910844559501) (lf 114910844559501)) (node (lf 93089501971846011145191444) (lf 9297996768450533867548) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544200349672429731860) (lf 8707556834106585333772) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1144052860663316666) (lf 1062957271447273508) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 6789122479188201341064) (lf 837761900606865448) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4094124077) (lf 9150566947541339553850) (lf 4094124077) (lf 4094124077)) (node (lf 138003407790235) (lf 891790796242845710) (lf 138003407790235) (lf 138003407790235)) (node (lf 3440913) (lf 108857154650162) (lf 3440913) (lf 3440913))) (node (node (lf 122606218076303) (lf 981884785264377910) (lf 122606218076303) (lf 122606218076303)) (node (lf 42336097181701) (lf 10805493842) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892547) (lf 1044916484390027284) (lf 1892547) (lf 1892547)) (node (lf 3375425) (lf 129750291808338) (lf 3375425) (lf 3375425)))) (node (node (node (lf 42333143965709) (lf 3539321) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228243495) (lf 6862900443329807499280) (lf 4228243495) (lf 4228243495)) (node (lf 114912858300559) (lf 909801896485994504) (lf 114912858300559) (lf 114912858300559)) (node (lf 9445818463007429755056) (lf 84665751076890) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 46732801187861) (lf 819744752848519196) (lf 46732801187861) (lf 46732801187861)) (node (lf 65425170161703) (lf 8043555122140730982430) (lf 65425170161703) (lf 65425170161703)) (node (lf 65426780905495) (lf 1062926485121449996) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089087) (lf 1062977062656868388) (lf 2089087) (lf 2089087))) (node (node (lf 10404369013426501148682) (lf 837764099630121004) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12684992669) (lf 74775448698888) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 78070828908558) (lf 16980353237) (lf 16980353237)) (node (lf 3522841) (lf 1062977062656868402) (lf 3522841) (lf 3522841))) (node (node (lf 1319057) (lf 1135014320964337722) (lf 1319057) (lf 1319057)) (node (lf 963883583378350274) (lf 7305541231908302716936) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 136905372803303) (lf 7305793440084505690132) (lf 136905372803303) (lf 136905372803303)) (lf 3293511))))) (node (node (node (node (node (lf 141837671120900) (lf 3162443) (lf 141837671120900) (lf 141837671120900)) (node (lf 1315079681447624741) (lf 954873083104755784) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 44535120453701) (lf 8781280757807751200776) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789159081) (lf 8781532965983954173972) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 81000834017453136196747268) (lf 3416479) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 61026049777679) (lf 7822320286348798918672) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717255) (lf 74774709944328) (lf 131405532717255) (lf 131405532717255)) (node (lf 1007667) (lf 84665751093274) (lf 1007667) (lf 1007667))) (node (node (lf 117110136316053) (lf 89620667269148) (lf 117110136316053) (lf 117110136316053)) (node (lf 104465954168982) (lf 6862999530218191224862) (lf 104465954168982) (lf 104465954168982)) (node (lf 122060287959238) (lf 909804095509250060) (lf 122060287959238) (lf 122060287959238)) (node (lf 115457138711704186634616894) (lf 1126029657402867748) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 120409073901723) (lf 954857689941966892) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228341815) (lf 882783600947789838) (lf 4228341815) (lf 4228341815)) (node (lf 6376087639) (lf 7453367389375915655182) (lf 6376087639) (lf 6376087639)) (node (lf 3440925) (lf 1126029657402867762) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3342675) (lf 2617319431) (lf 2617319431)) (node (lf 57727112241161) (lf 136350381572172) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 666607514191822856) (lf 128106595147913) (lf 128106595147913)) (node (lf 16913400045) (lf 9224434967738883866644) (lf 16913400045) (lf 16913400045))) (node (node (lf 81605370651179753903570950) (lf 756694357259911184) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3288702993) (lf 6198817663272125448220) (lf 3288702993) (lf 3288702993)) (node (lf 5436465229) (lf 1071931486024613896) (lf 5436465229) (lf 5436465229)) (node (lf 66528440148023) (lf 9224254827052323602458) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 10256777031044749778950) (lf 774708756708950046) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12416639157) (lf 8043708244528061857822) (lf 12416639157) (lf 12416639157)) (node (lf 8120901657) (lf 909804096046317580) (lf 8120901657) (lf 8120901657)) (node (lf 2105585) (lf 1044943972181000230) (lf 2105585) (lf 2105585))) (node (node (lf 85837127663781805736230924) (lf 963865988708352046) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17114325175) (lf 88521021210650) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 1071934784022396942) (lf 14967038111) (lf 14967038111)) (node (lf 3162407) (lf 1071964471373447236) (lf 3162407) (lf 3162407)))) (node (node (node (lf 79791760605864921497911300) (lf 3539297) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1342104577880981514) (lf 1117009266760155220) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1486237360156401674) (lf 675614716399370248) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 132507191861423) (lf 1071939182068547606) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 82209907429036952849072140) (lf 734172511369134104) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 32439284441139) (lf 6862972507520915324956) (lf 32439284441139) (lf 32439284441139)) (node (lf 1080978823360086160) (lf 666609716167868428) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 69827377979451) (lf 129749620146212) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 84628054252200188107210760) (lf 981874339568369694) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8254873651) (lf 7822320302841473335342) (lf 8254873651) (lf 8254873651)) (node (lf 67626072694859) (lf 8781316789903305113614) (lf 67626072694859) (lf 67626072694859)) (node (lf 3178761) (lf 130849803452454) (lf 3178761) (lf 3178761))) (node (node (lf 34636696870927) (lf 1135006073083625524) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548465) (lf 130849266090017) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 693635709831168020) (lf 1827033) (lf 1827033)) (node (lf 3277107) (lf 1044946171204354122) (lf 3277107) (lf 3277107)))) (node (node (node (lf 122891) (lf 3457393) (lf 122891) (lf 122891)) (node (lf 130304812884109) (lf 1135039058432458864) (lf 130304812884109) (lf 130304812884109)) (node (lf 52232104534087) (lf 882780298319020040) (lf 52232104534087) (lf 52232104534087)) (node (lf 132507192107241) (lf 909809593604456470) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7674638256168252850312) (lf 981874339165716504) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685058197) (lf 1134992876326453276) (lf 12685058197) (lf 12685058197)) (node (lf 14832804037) (lf 891789696731217932) (lf 14832804037) (lf 14832804037)) (node (lf 14020102025499227553852) (lf 1062958370958917668) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 32437673631771) (lf 927833893154439208) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107765) (lf 8855365006862502707272) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 78068681326606) (lf 8389369947) (lf 8389369947)) (node (lf 3277077) (lf 111056177938482) (lf 3277077) (lf 3277077))) (node (node (lf 8191210140627843104918) (lf 1144014371850010678) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 116561655931074) (lf 130849803452449) (lf 116561655931074) (lf 116561655931074)) (node (lf 15638257863) (lf 81369363693588) (lf 15638257863) (lf 15638257863)) (node (lf 3522881) (lf 1071986461606002796) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 872488965) (lf 3342667) (lf 872488965) (lf 872488965)) (node (lf 30239724216359) (lf 1080973872671359048) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259986953) (lf 639585916427550728) (lf 57729259986953) (lf 57729259986953)) (node (lf 1080992019110232232) (lf 8781541973183208931348) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11543904397) (lf 3539325) (lf 11543904397) (lf 11543904397)) (node (lf 104465417232526) (lf 8043483061248158040088) (lf 104465417232526) (lf 104465417232526)) (node (lf 131405532717199) (lf 8781532959386884407304) (lf 131405532717199) (lf 131405532717199)) (node (lf 16711852213) (lf 1125984577425555482) (lf 16711852213) (lf 16711852213))) (node (node (lf 954862087250813074) (lf 954852741669879836) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12752183446) (lf 7379535385880762466334) (lf 12752183446) (lf 12752183446)) (node (lf 999917878962077846) (lf 1071933684510507020) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 140204578824383) (lf 111055640870950) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 981886983818403986) (lf 1116987276527599660) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4228309039) (lf 1071934784021995534) (lf 4228309039) (lf 4228309039)) (node (lf 6376054863) (lf 8781532962685419290638) (lf 6376054863) (lf 6376054863)) (node (lf 3359007) (lf 891820486278299716) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764852231) (lf 3359063) (lf 4764852231) (lf 4764852231)) (node (lf 89464347826477860678582280) (lf 954876381639639118) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128106595131529) (lf 666607517144612872) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 693636811490279446) (lf 1957999) (lf 1957999))) (node (node (lf 113810124972175) (lf 819744752043212816) (lf 113810124972175) (lf 113810124972175)) (node (lf 7583703057) (lf 6862900449926877265948) (lf 7583703057) (lf 7583703057)) (node (lf 5436448841) (lf 7231763265011608305676) (lf 5436448841) (lf 5436448841)) (node (lf 69826975031351) (lf 9224263834251578359834) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118208171548823) (lf 819744752982736926) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622761) (lf 9298140884738121613342) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 1062926485121810444) (lf 14564384921) (lf 14564384921)) (node (lf 3252619) (lf 1062960569982205990) (lf 3252619) (lf 3252619))) (node (node (lf 121506572230797) (lf 1135002774548742190) (lf 121506572230797) (lf 121506572230797)) (node (lf 516145) (lf 1125988427864424474) (lf 516145) (lf 516145)) (node (lf 778333) (lf 1044913186795225102) (lf 778333) (lf 778333)) (node (lf 3309863) (lf 909835984299442246) (lf 3309863) (lf 3309863)))) (node (node (node (lf 110512261177481) (lf 3342697) (lf 110512261177481) (lf 110512261177481)) (node (lf 1417261) (lf 981902377450422358) (lf 1417261) (lf 1417261)) (node (lf 14631395522) (lf 8559982879317617229832) (lf 14631395522) (lf 14631395522)) (node (lf 1144046262788341966) (lf 909809593067388950) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 97316511015053) (lf 878296495538143256) (lf 97316511015053) (lf 97316511015053)) (node (lf 1378133375436881971) (lf 8043600157037493141532) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 6107619411) (lf 9224038646573628030988) (lf 6107619411) (lf 6107619411)) (node (lf 69827243499579) (lf 5503336484) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 119307280507029) (lf 1134996726899245086) (lf 119307280507029) (lf 119307280507029)) (node (lf 138001528610971) (lf 8043618185729653817398) (lf 138001528610971) (lf 138001528610971)) (node (lf 104576584825608357357961242) (lf 675618014934253582) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293453) (lf 107757643006002) (lf 3293453) (lf 3293453))) (node (node (lf 86441664369572614550798358) (lf 900827140072210486) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1450145) (lf 17247944754) (lf 1450145) (lf 1450145)) (node (lf 1810649) (lf 8707556838504631844884) (lf 1810649) (lf 1810649)) (node (lf 3424565) (lf 8781695125257353756746) (lf 3424565) (lf 3424565)))) (node (node (node (lf 614411) (lf 3252619) (lf 614411) (lf 614411)) (node (lf 1062952877965025420) (lf 1144052854756982908) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 61028197556239) (lf 1044909887320277000) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507057856721) (lf 1071939182068908054) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10403111059) (lf 1144003925751349272) (lf 10403111059) (lf 10403111059)) (node (lf 31339772698647) (lf 8855419025868775440412) (lf 31339772698647) (lf 31339772698647)) (node (lf 990910679573102740) (lf 1071933684510392332) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 16980599021) (lf 1062960569982205988) (lf 16980599021) (lf 16980599021))) (node (node (lf 50031738724379) (lf 1080956280485314600) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107381) (lf 88520619204628) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 1044913185855160334) (lf 6241820701) (lf 6241820701)) (node (lf 3293463) (lf 111058593857586) (lf 3293463) (lf 3293463))) (node (node (lf 270367) (lf 954865386523361338) (lf 270367) (lf 270367)) (node (lf 43435608825863) (lf 5460866824533992112136) (lf 43435608825863) (lf 43435608825863)) (node (lf 66528037642313) (lf 882786895388885012) (lf 66528037642313) (lf 66528037642313)) (lf 3260741)))) (node (node (node (node (lf 1409392645) (lf 3359055) (lf 1409392645) (lf 1409392645)) (node (lf 1324083581899038726) (lf 1144024267454660680) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 114912455614661) (lf 639585919380340744) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930605) (lf 8781559987581718446100) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 17043571204107) (lf 3441023) (lf 17043571204107) (lf 17043571204107)) (node (lf 1071961176731410574) (lf 7822176175558769311768) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131406606491791) (lf 909801897023062024) (lf 131406606491791) (lf 131406606491791)) (node (lf 138555109834932) (lf 84667898675226) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 17044108140551) (lf 981874339434151964) (lf 17044108140551) (lf 17044108140551)) (node (lf 3825655833) (lf 8043618172535514284062) (lf 3825655833) (lf 3825655833)) (node (lf 5973401673) (lf 882782498282045452) (lf 5973401673) (lf 5973401673)) (node (lf 1153061708313116862) (lf 130849266090022) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 33537051025429) (lf 819750800632234030) (lf 33537051025429) (lf 33537051025429)) (node (lf 8523341871) (lf 81372517908500) (lf 8523341871) (lf 8523341871)) (node (lf 6375989279) (lf 8781541969884674048014) (lf 6375989279) (lf 6375989279)) (node (lf 3490079) (lf 9224281871739832057924) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3539291) (lf 1122313) (lf 1122313)) (node (lf 101166882300040) (lf 1080977171206242382) (lf 101166882300040) (lf 101166882300040)) (node (lf 8560226109437932765320) (lf 666607519560531976) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826438094895) (lf 891795194289356822) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113260302041231) (lf 927831143100301328) (lf 113260302041231) (lf 113260302041231)) (node (lf 16174686383) (lf 8043492070646436053020) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 639588120819515404) (lf 5436416017) (lf 5436416017)) (node (lf 13872528070709319761976) (lf 84670314856474) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 963857191877664914) (lf 900827138461597726) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16711622825) (lf 6862999537914772619308) (lf 16711622825) (lf 16711622825)) (node (lf 16711885001) (lf 8781695091172493295628) (lf 16711885001) (lf 16711885001)) (node (lf 3318163) (lf 130849266352166) (lf 3318163) (lf 3318163))) (node (node (lf 8117288054694580748428) (lf 900818892459933748) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 466993) (lf 8657453094) (lf 466993) (lf 466993)) (node (lf 778273) (lf 1125977980356444174) (lf 778273) (lf 778273)) (node (lf 3162411) (lf 108859570667590) (lf 3162411) (lf 3162411)))) (node (node (node (lf 109962438246537) (lf 3342701) (lf 109962438246537) (lf 109962438246537)) (node (lf 4094009381) (lf 1135024766928781398) (lf 4094009381) (lf 4094009381)) (node (lf 42336231399437) (lf 891787497707962376) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144045712428351662) (lf 1071939182068645910) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 114910844559503) (lf 819744752580083736) (lf 114910844559503) (lf 114910844559503)) (node (lf 29140480991253) (lf 8043618171436002656284) (lf 29140480991253) (lf 29140480991253)) (node (lf 51132995625029) (lf 693631311784656908) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204578660539) (lf 137447141163044) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 101715094446217) (lf 783718705078321192) (lf 101715094446217) (lf 101715094446217)) (node (lf 137451705688218) (lf 8043708259921224646714) (lf 137451705688218) (lf 137451705688218)) (node (lf 138003542139035) (lf 693632415859687438) (lf 138003542139035) (lf 138003542139035)) (node (lf 3293455) (lf 107760058925106) (lf 3293455) (lf 3293455))) (node (node (lf 105014032031895) (lf 954863187500105782) (lf 105014032031895) (lf 105014032031895)) (node (lf 1663171) (lf 108859570569249) (lf 1663171) (lf 1663171)) (node (lf 1777825) (lf 81367216193556) (lf 1777825) (lf 1777825)) (node (lf 3359035) (lf 1071967769908330570) (lf 3359035) (lf 3359035)))) (node (node (node (lf 15944059559941) (lf 3449251) (lf 15944059559941) (lf 15944059559941)) (node (lf 3288719399) (lf 6862891436130552741904) (lf 3288719399) (lf 3288719399)) (node (lf 100949364644900102929432590) (lf 1125974681820905480) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9445818464107210014896) (lf 9224434968838395494422) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 29139004497941) (lf 774708756574732316) (lf 29139004497941) (lf 29139004497941)) (node (lf 65424633258023) (lf 6862945487022662680606) (lf 65424633258023) (lf 65424633258023)) (node (lf 47834326425623) (lf 909804095509151756) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980484317) (lf 130849266352164) (lf 16980484317) (lf 16980484317))) (node (node (lf 10404224882845128286218) (lf 783720904101576748) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 12685058221) (lf 74775448043528) (lf 12685058221) (lf 12685058221)) (node (lf 14832853205) (lf 882783596854001678) (lf 14832853205) (lf 14832853205)) (node (lf 3424537) (lf 130849266352178) (lf 3424537) (lf 3424537))) (node (node (lf 1319071) (lf 1080966176089964602) (lf 1319071) (lf 1319071)) (node (lf 1468220762355195910) (lf 630578717172793352) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 1621361844068098088) (lf 1071938082557018132) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3211591)))) (node (node (node (node (lf 4630683653) (lf 3539279) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663461) (lf 117658683621452) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035271) (lf 639585921796259848) (lf 128107132035271) (lf 128107132035271)) (node (lf 1639378441600868396) (lf 1071938082557280276) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 43433863553039) (lf 734170311808974864) (lf 43433863553039) (lf 43433863553039)) (node (lf 3288719401) (lf 7896017195049270280216) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092566125297806) (lf 74774710206472) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147479) (lf 1125984577425653786) (lf 8121147479) (lf 8121147479))) (node (node (lf 30238650327047) (lf 1134996726765027356) (lf 30238650327047) (lf 30238650327047)) (node (lf 8120639541) (lf 9371783745845017919518) (lf 8120639541) (lf 8120639541)) (node (lf 8120901717) (lf 9224254819355742208012) (lf 8120901717) (lf 8120901717)) (node (lf 1056881) (lf 1062957271447273510) (lf 1056881) (lf 1056881))) (node (node (lf 85835946946058649289785356) (lf 95668450983982) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12819325087) (lf 1125988427461771284) (lf 12819325087) (lf 12819325087)) (node (lf 17114587355) (lf 8707773007988211138574) (lf 17114587355) (lf 17114587355)) (node (lf 3227941) (lf 1126007667170099268) (lf 3227941) (lf 3227941)))) (node (node (node (lf 22541666230281) (lf 3440993) (lf 22541666230281) (lf 22541666230281)) (node (lf 1044936280432255112) (lf 963886879429279828) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1663051) (lf 675614714251886600) (lf 1663051) (lf 1663051)) (node (lf 132507192058063) (lf 82466727837718) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187857) (lf 1080953530431176720) (lf 1187857) (lf 1187857)) (node (lf 11879653521) (lf 9371657643955939688476) (lf 11879653521) (lf 11879653521)) (node (lf 14027448465) (lf 666609714020384780) (lf 14027448465) (lf 14027448465)) (node (lf 1153058409375531192) (lf 3355754532) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 13745439023113) (lf 954852741804097566) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341811) (lf 900814488574951468) (lf 4228341811) (lf 4228341811)) (node (lf 1794139) (lf 9224434963340837355532) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 1071984262045827110) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 963869287243235380) (lf 1302559) (lf 1302559)) (node (lf 1564857) (lf 5503336481) (lf 1564857) (lf 1564857)) (node (lf 1056857) (lf 7453160227091591118868) (lf 1056857) (lf 1056857)) (node (lf 3309867) (lf 8781713137456840015942) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1812045835) (lf 3342703) (lf 1812045835) (lf 1812045835)) (node (lf 7315234829) (lf 1117012565295038554) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114947084) (lf 1071931485487136776) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 111225898279995991999184944) (lf 882787998256103446) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 114910844559497) (lf 89620398833688) (lf 114910844559497) (lf 114910844559497)) (node (lf 11363464596172608782372) (lf 9371783744745506291740) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 12544200349672429617172) (lf 693631316348059660) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 138555311210682) (lf 1071964470836232228) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 7969822190145161576596) (lf 900812295390167080) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4094124061) (lf 9298140900131284402234) (lf 4094124061) (lf 4094124061)) (node (lf 999920078253801626) (lf 1044913185855143950) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3457297) (lf 1044943972181000242) (lf 3457297) (lf 3457297))) (node (node (lf 105014031999119) (lf 1080963977066709046) (lf 105014031999119) (lf 105014031999119)) (node (lf 1459208065542299652) (lf 17247944786) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1892515) (lf 1062930883167944724) (lf 1892515) (lf 1892515)) (node (lf 3408193) (lf 130849803452498) (lf 3408193) (lf 3408193)))) (node (node (node (lf 42334217707533) (lf 3187075) (lf 42334217707533) (lf 42334217707533)) (node (lf 3154436111) (lf 8043492064049366286352) (lf 3154436111) (lf 3154436111)) (node (lf 131405666967751) (lf 74772294025224) (lf 131405666967751) (lf 131405666967751)) (node (lf 1007735) (lf 909811792090529818) (lf 1007735) (lf 1007735))) (node (node (lf 10182981059645284720644) (lf 837759151358033948) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 65424633159703) (lf 6862972508620426952734) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 1071933684510408716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827243729007) (lf 1071984262045827108) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 102815008792731) (lf 900814494413422636) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091053) (lf 1125988426656464904) (lf 16980091053) (lf 16980091053)) (node (lf 14832803997) (lf 1044913185855258638) (lf 14832803997) (lf 14832803997)) (node (lf 3244315) (lf 1071984262045827122) (lf 3244315) (lf 3244315))) (node (node (lf 29140078370853) (lf 1144016570873266234) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035941177416278210) (lf 7453115184498247565320) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 132506789404873) (lf 7453367392674450538516) (lf 132506789404873) (lf 132506789404873)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p36477 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42c41fa513180420f823abc8390ead44be01083e28c7718ec3fc485b90de216a896c21b0e6b001c39a87aea25700641045121806a448231dc86f10b618ea894c0ef03aa04ea893c03309fa44961fc87f7800e1fdc440872aa247075405e485991022162890d0450435447e27883f896cb1b0c5af473d8e7a092a5b1c09d013e2c0a59fcb65167e185c5b15021838200ac3aac0ab000e40843aa480583e203e419081488efb052420a88050ef9447602082a700f6434288dc71f055a17cc33251198576039288bc59f0e2d44562d28506a227055c0874439898a0b0c0734437886e175421c46638e3e198a888c1fb025e07aa887c4c301c944361518660837b07e40de510b86da1baa87ec78f0ee543a62b3871b0b1a07bc1b086cb02e60e2c87486ea826304c419590fca21314ac2d184bb0bb5441e301860500ad44161ed84af08c120de0b986cb058e3a7a209c51d07b6104a3ccc1f106be05bc0d1454f839e153c41b8798a207146c08d8144a20307d403e8573034d43fe0f8836900f6069a826c71b0ada1bb20bbc007209a05da87ec52f02bd43ee13e9056a1f31ec410c50b7a16e0f82118c323046143de2f2860c900b1fa440250f581f215bc86450f390d61d864228760a1e30abc25c80c6a1df15d43af8af50dd943b61ea841d07c943ae2698692a1c707cc1928527028a433435b4b618aea0db437681a315eb22343c5c8450f152b7e20e8058957f2d8457a8adf02e62afa5b0d0e3163e05a45b050e9911e07443a2c7450f31439e2f8832321cb405433250e382de059c59850df83e2437a870c51f03e20c9407c90df82921e140d150dd86da15d437490a70d65436e0f9857501ee1d7a864c1f32191436615590d0a1af0eec0a387e10eef21dc3bb50d58fc20eea869c6b72127424c1dd50d183e6052406590cf8eee21dc3ae47d191261f4283dd07b0349433643d877b908a1dea865c2a30cc91d7e1b681a68e831d043af48378e8a20da3c7c8930f1d427e84f882aa19305243c281a68f9f1f3c17050c7829603ac09c50c582121a4a861c5c30d6e1cfc41f50c1a1420f7a85fc42f07c942f61f190a1a142082a3b1c7450ec541c60f89070a1770bc482b50b987be42de85082088f0b1e14443877490cf1d0443350b590f2200e43488028f6b1d143da50b381de0032858c3e1215f1fac3fa50ad855e12e433250ab86ce1bb2854c36d0aea1adc37690a790e622164438884a14b0b4434a50a3a09e0862850c7a30fe320e43f847cf8f9e427e43b8888a13b1d143be509ba0b221ca821c06908892a0622b825901822a023a3c87f0e8d1ec63d8904307ed426639085a90bb5425e15c8236a12b0eec35a90938e7e1f82201c3d50805424683d81a69087170c42184dea11f170c38588911075421e0fc857b210d4236159828ea1170f2c1df828ea1130dbc1a850878b3a176a1f4c3d30976167484085db0a620fa233ec727098219f2842c2f905fe33d22e5c5cb0b9a0f42300c6010bc5420e393867ca10315dc1f4507f81da042a3efc7df07750f9e1e983e68fbb1f741dd507d87a60fa2836c31320d937b617a8dec954b1c6438e8aa490eb1d14423473f8e7e21d283dc5c30f0a221c41e5079a0ce067a16ec38705b9210e41e8829910e20a23a1c7431086170a83aceeb09ee3be277dc5c709351f763ee8891912622423b5c8810ed53bce77d85491de50b761ad8313058e0eec83a82dc8f9b221c3e65077877641d63e688870fbd41ce29b86be8eff21bc3bf506d86ca41b2838c1a705c61e1c837c8770f9d41b616383870b7a0b72835c37705720f420aec1fb02b941a623583f4a0cf1e2c1dd87430fc941961cd8350a0c70f5400647bd87a60032399c17d0f021ccc3de824c82c307ec29c8160a0c307ec0b047538ea6220440448239016208a82fc5e90bc5416e1b6905aa0bb1eac43787548faf224c3eb472f8eaa1cbc3d582168e171c64385505b8e3615d41dd81a70fbe41664438784a0af1c7c33190158776219c43487e2905f224c417486190c2205e449881690a321fc428473da02a406a2dec7cd0f9e1cf439f87df0f0e0eec2de81a6a0ab1eb43b6c85d0ed91ff641c87fca047408c224472d8e5a001a829c06f08924054126505180ce09fc126504f8f361e9a826d0210efd412e0df817c8f831ffc126873b8e761f02824c7bf0e6f001c39ac7370e69411e39d87b0a08b1ec41fc90438e761ffa820c8810ea540fe3fe88390f5d40f63fb88811041202e437880aa0770084106503980421eee3dd82090e5e1e7a3d2c73b0f4940de1eb83e8a06b096c819c20d20631e6c3db4fff800e3ffc106476590fe1d92412c85d104940be01a8218a05b0a04124502b81d60032814c02d050e086a813c195002e04023cdc87f0f351d3643f874c8f8f21743e35025888e408e003880b204321bc396501f819a02e280ec7a9042d406e0378446a03300841045017901a112280ac7bf101b20e4406501388aa111a808c06d0891403e234900d88920fe47fc8808a017111c1f19009900e1fae43f87eaa00f007c1f1500580620bfc10c5003841640060038fff8f3621fc3944ffd88aa0f8a7fdc21b1fe209327fcc8810fed3fde43787ba9feb0a047f68ff384363fc63dc87a991021ea27f7c46907f13fb6035828104993fae01a821a9fd312d415685f30cc5) (ReplayFast.packedGroup 6 0x402902c66321e60322901c4fd05fe43e2900cb5f02ce2bca8ffc25b08aa2f7a8fec02107bd1cf6037873ca3f706a404851f980ce02a28fbc225043147d60df8275017947ce0109048a2e745cc0554b1f8d8a2c7a5e7c04121a12f165e28681179d47c634e8706a3df445c3f2507b86da01f483d51ed90e222443834bcf8d122f3a8f5c1f106d2020c83d512185ee44828b3c225042d42e63f587b697bf008485c444580de11125e2cbdf0d062f12222d167088947a60e080aaa3cf122422651e5844a466a8f1c287005a085a8f0c96f12ea18cc4ab51df936218c44d55039a072092a8eec8850fc9476e7f490f32101405e80b87bea3b301bc22251d78e6a08623a5c74b0ffd47560308248a3a742bc1fa51d1911a1bb28e7c64d0e2d47360db81bb06f2043a8e5c57f06e606ea8e4c2b70cf1471e1d481e8a38b13848e1c41907cd47063fb83f4a37f101430751bd874646ee1958308a37311a422251b78b5212628dac6e9236722143ef51b18a7e064c0c751af873e0d428d6c5e50bc51f6e3ed83baa35717a41ff486188ee218433151a98d221b7a8d3d0490491469622c84551a05468e00387eb1ff9468615e8678a33f1cfc35b519d843a0bac10c519b806208628b7c4f922dd466625e83fea287009c8a151978fba1c228a7c653058602e2803c01f229e401a8b3d167101d46563588692a3271cb48bd880b21c5464623f9160a31f400410447218dbe1b6c1d38720a31b11fc20f83fea3171e7c8c4cff704950c3e4ec830d861e0efc18644f3881213cc1fb454f8b1a153a8c3c41b07c946168a783e2a1c71014871518385ee30fa8c0c26b124d45fe067808aa2fb0b9434c517ba29e0f7a8bcc4bd0cf145de32d85f8a2eb0e0436f51738eae1efa8b8c42f07cd45be17f8031025545b61ad87e6810b0f7c04287518ea21fca8b5c2b5052145a617f80310435459e39d8248a2cb10741f35163864a1f9a8b0c41707fd440e1119102a2bf0a0c124515d8f2e0eea8adc73f112d456613f802d04350fde01a83f6a2af206c41e51558fb21f7a8a9c14b00b14546010801318cd453e3f58006a29b005c39b514b84b608328a4c27f0491451e20783f6a28b446c88e402380461cda8a1c0110e7145064338662a2370d3488d511d8dc21b7c38786f307a1446e1a783d0a23314ec087487390e6445e44286e8a223096c882510f80660fda886c4f509f238da871d0e307fd401e22a84d9200d442e10e8208a20b08ac881c013041143d637886dea1df0f4c2f150e78e86226a871c4630889438620283e4a1bb1cac7fc83f6a15700bc85550cb81da06a40c750ab88d60fe2854c66110ce20f2848c4ed20f91df6292877c8a9f07bc2a75079855a439a838c1f1212141b60f89078a0d712dc88e505b8e3643725b0c1f121dd224e1b29070910f1c6c85445bd83e216f2440c1f120d921fe29090f490ef15bc870486f83e22d82434c1f120b52016290880490bb1c7c88648538e3a438a209c4af0825212e0f99102909315ac88248458e36442a41cc71d2155207638f90ca8ebf07c43af47e9865e41aa35bc71d0d6d1ad638e86b4834b07c40d241a383e2068a0cfc1f1033d06860f881a0834f07c40d347078e321c1a384c7190e111c0e38c87028e0b1c6438240c383ea030a062c1f501891ace38e86b28dcf1c6c37340cb83ea032a063c1f5018d197e38f865e8cbb1c7c32e46658e3e19920a4c1f30291050e0f98142828b07cc0a2414183e605020a3c1f3028d1ba638d86e88ddb1c6c37646e58e361b92375c71b0dd5198638f86608f1b1fa43c647db908a20723cbc8450f2d1ce63ed87388ee31f6c3b847518fb61d423a5c7db0e951dbe41c876e8ed320e43b4474f90721d3a3a4c8390e91206e434881a902b21a440a47c390d21f0a418c877106120ae43b882a900321dc40047d390ee1f4a41ac8871069204644388108fb3221c3ec4833912620ca3c0c85d0f011d9e42e8766908f21bc42948419102212a41fc87f1091170e42385c2907b21042e1483b907e170a3f2c83d0b851f8e41d85c287771f941dd47298fc60eea003c729000d1ce639c80068e571cac00341cd83de07320e7c1ef039d07460f781d0819307d406441d383de074a878c4b5223541ce2d391108e431c8488b47258e4a41ca85fc1fd223142b60fe910ea09b0d9c826508183ea43c23ccc5690f313fa638f90ac90eb0f4c8404727865e425a074c1fd01d1038e0fe80e281c307f407040e783fa039a0dcc1f903710f961e983e481cb07f407241b783f206da0dac1f9036906ee0fc81ba889b0f5c22641eb83ee07aa0f3c1f703cd19ee393867a8cf31c9c33c46778e4e19da33ac7270ce91c8e38f8fe888030f5420043fd87aa0ff21ffc3d507fd058e0fd816282bf07ec0af444b87ae112a227c3d7089d1c5e39087168d7f1c9435f41e583ee07920f4c1f703d11c5639087148e271c8438946fb8e461bea21cc1fd08711f861e990be826307ec09847b387761f8443b87b28fcf0eec2e188750fcd44fe1dd87e90fcd44f60ea80b6a27717a424a8402a2730334047513781de07540c844a38002082224ec49d09463e2c3448fe089471a143438f78893b1a04341867f1ef50a6625185c909390a4e14983c1053140860329020a26b3fe43ce50f9806a43e2806c02f20191cc63988006a267)) (q (ReplayFast.packedGroup 6 0x2bcc1af90d50eee0eec3b092e10f1644fc416888f02d64ba43488b290ade4402578c1ed0f66059c579835f21aa1ddc54a80f715e20522880c0f90292440426f8039007a45ea974c7b306be059c5b281f725924b9e3748b2ea5cb17641e7860721054b8602084b721a705245b7c19501952bce0fb871f0e3a2cac9638b2c95e307dc3d98167128e07f453f8949152a17641e7804116462bc438f85ff16552bc63d981f702ce2a540fe8a7f01ee0d7c0f681f907761e2c8808afa8f672a541e681fd03ee07b40fc83cf03f62adc53c838b21a62bcc578868d0d162b340898aeb06b60c7407d852116de4b7456192c715de0abc86a8777029200dc02087b315c14b7601f82ab25af4a1c0a44af183f207dc55b838b152a17641e78af1064a149c96b908315de4b741ae92e115894b8e03880caa5c30f241e7826aa5bb07e40fe8a79055e149c192871d03da44fc43e86b70be207e456192d9879a0f3c11c52d783f22bc438e83c903ee2adc1c581fd14f2246448b81ed0bb20f3c2f691ad0d6e19e443e8aef055e44fc1ae826b158946862e683c3255d434e0fb81f9156e0e2c0fe8a79152a1764371836125ae2bc4192852725b21b7496e85ed21a60a9c15082af158a2b2457786452341434e29383250e3607b486952dd864a1c6c0fc81fd14f207b42ec83cf21062bbc157913f25b94b7e3178716a5bb223c5b286e703f20f3c2ec908315de07dc30a8afaa5b31c6c0fc81fd14f207dc55b8b650b9a07b42ec83cf07862f943898abf0b324b642f6908315de0abc32d9196a5b307e438d81fd14f207b496c8aef055e434a96cc1f703f22adc2cc85d9079e19e43178709233e225a96bc6e3152a175c1e692d70dba4b6435f52db8d1e2baa96ccb6503f207f453c8baf16fe010401f8ae10c122b0a5d7c1fd03f62ebc3048052a5af1b8c2e683c30dbe1c4a96ac7d106052d962e683c30d821c4c5b252d3907620c427f52d183fa07dc53e82af16312b6e0fb81f9163605a456d4add83ee07e456e4a8d83ee07e40fd8a8d02d22a4a967d081032a0512966d13f10fa1aca965caf102ce2cb2964c1670aea2cba54ac1f703f207ec54a8167151d4b1e2ec83cf0c0a420a5b2c1f703f22d9455f52c581924b0e3a0872896cb174c1e486c10df64b0495f8b64a2bb046418b915d03a54b060fb81f90d9e1b1c90b52bf83ee07e43628add95ba2c721f4c44d089e0fa41f252bda54a00d43ff83f4a47315ec91c52bb84b208228a4c06722914ae62ef85dd00194ade19881070a6a058a95ac2830c714ace00c802108c14ac60c0857b03754abe8d68716a55b016407352ab80ca1ce2954c4e109ce176a953c06b0e714a9601a87388ea711bc1438752a547100425d8402a06740cc12552a186ee0ba2092c0010382049294fc37f056209a28b9d1730499468e03791a2a53b1bbc36f529b882208ac88285f9253321043ce463f8c7e12f433d5297901e112294ac4d302214a4e1368980a52316b4389528f88860f8a813c259204e0834946c7670f4140f6226859d089d001600283f9207a13425d7c1fd03f6015233fcbaf0cfe2eaa945d04f04114a260d181cf0f1e1e0a943c77721a94a162cc839903a14a0e1b686e8a5031fac3cd83e101f6082a850c0f901ee428292dc4bf24b549fe2069202a4fb15dc2cd855ea4f715ec0de4271884e0ffa136c26d078e09c2042c457010949e602c80530a56130c2ed5277855e12e4331527587aa0f5c32184bd093149ce1d485ad0c8a1c5a288c3250a4e051c86780c88a1b14442e3850ca4e31754283526f8a56141a936c09b072a074a935c4b30ad620ea11fc329056608fa934c3250d65499e2d681eaa4cb14c42948400a4a3494433d84c500ad498e247844ca4bb4974930d26108de11c47ad52619eda11ac7b1525f875a16b40f4525d9b0635e42348d7aa4b70ad405880e4a4b3167c36b8712a39f0eac8e752578c9e195c92ac2b72105494e2d391c6a4a3130433d4f5f9ebe10347a8524fa34a341a38ac5a90e29473e2d491ce8f671824120422d8f6608b2926c5a703d51d4e22487530155492e2d585ad0cad492615c837107a1491e0338738a48b07f40fd8052a48712f432382b70cf5490620585f907ea1ff4426523f8b4e07923b8c12b07f21dc43ff51d988aa476291ec7a91ff200d41fb86a7043142de01090b6a3af0bd48eb523b819a44e4046923986fa06e291bc64f0162194291ac52d0d7d46d6294850a8b8316e42df85c10d8e0e348da5233870e0c4c3ef52318aea020c30d922f834a2bd4375522d863e1aca915c2a90cc148a629d833902c5489e16180e8a44b14ac29c8138a44714ec0af45ffa10617fc2f147858f0a0512910c5df0c19487e2f286670c161a34314521d8bca199c32951458122023415d80e6a23b199c3154bc5978a451288dcbc5223944265e2911aa10f2f1488443e9978a0fa26e3cbc5210d1fa65e287e88bb72f142ed43d1978a0f421abc3470692371a1aac355077a0d5a90dc153241d4866231844c8fab1e5c3ea5217a4022cba56ec16915b9485601090a1a1420f825aac97312de185c4aa4afd87321c2257dcae5164a059c5aa4aa995522bf40b78afaa42706141a852118db2061c36d520f819a0152904d209034d48363a08788a4170db42ba81a524131e2c44686e8a40f219c43c47658eca) (ReplayFast.packedGroup 6 0x159c1b086e9111a1d0c2908527156a2aec34792e9155a2afc18e85c08b7f174c1e486fb10e61b820e2c16b03f207dc2e683c30b162afc38b811702d605cc0b781f703f2162c55f8589156619240e1c8f311e2178a0b8c11703ee05ac0b9816f03f223cc4788170822f07f40fb85d9079e045c4998a7d1262070c25c84b7163217fc58741c383ee045c0b58a8d03f22abc0e18adb0a4e16fc2b481ed038a2afc2c5869d8e8621ec139c69d24d107162e683c30e2e16fc0b58a8d03862b6c29381f703f2045c557856903da09cc3a1887b064a17641e781c521060a262f686b6838b07dc08b85bf02d62a340e18adb0a4e07e4557856903da09cc2e1909d0ec60c9449881fd14fa24cc2eb85d925a207149708289161e00dc82f843a851342743b190d284e705ac0fb8117126224cc2c48b1310e619242f141c5822e07dc49889332359070e2df81f7022e24c4499816b03f20a240e281c30b1609ca2dfc1f7022e24c449981f90bb20f3c38f871916322afc8d09082838b07dc08b893103f224cc0b58a8d0bae0f342928b0f25d22afc2df86bf038a4b440fb8b19051207f453e83cf078617b43048af7007e032c3b0886b0cc618bc319829115fd16fe0fb81fd14fa07e4557807d162107162ec83cf03890a260fb81fd14fa17641e784b9096e2c6458781c58c06420a0e1c16b03ee07e408b8aaf0ad207f453e8a8d03da17641e787430fca170c446905910521d8c84e81c31632420c963860315ee2c3c155832125c1070e0b581f703f2045c557816d0ad207f453e8a8d16ca0abc0fb81fd14fa07e45579283163a1a2c3468b15160e0c741b292e12201045e1e485d3022e070c37086fa8387070c0fe81f902d605a453b81c515b212e40fb8117157e1c642c68a8d16ca07b456e86dd0ace2f945f4865b17c60a2456d83250a4e430a2a0c87b0d6d0a260fe81f914ee2ebc5bf8041007e2b443048ac0838707f40fc816b02d229dc0e28ad9097207dc08b8abf0e32070c2c68a8d16ca07b41e485d30c5e1c2444d86e10df62b742b387430a4e2b6c44a8885113607b40fc85670dd21d0c1b3852115961a3c56a41c583f205ac0b4890111fe05c62ec83cf0b7d045e0fc816b02d2240447f85d9079e045c2df8ad8822f070c0fc816b02d2240447f85d70b9a0f341e187b310e6045c9578ada822f18bc0fe81f902d229dc563809b09720abc38f81710b1a2a340f68527038a1d0c3f185c30f8a21ac3c787630512198c93680c90be2046408b919b007a1cd20e2c1fd03ee15040e2864901762e2a439c5cd07861c5a3d9c16b0b9a0f0c38b81690c9607160fc890111fe178a0e1c1fd03f205ac0b48a77120223fc54681f7075e0e640e381c3072a2afc5638af125d22b6456d84b90a2200fc96c8ac082d705ac4fa89f30bb20f3c0e28b5b0b7f19e48d69082847f166457e41cb90e61ada0e2c1fb02d62a842df8b5d0a4e0c943d981f915ae07f454281f7162e07b41e483cf055e12e40e2819906d209ac59e41c593e627d40fd8aa103fa2a140fb8b1703f20e640e381c3072a0e4455f8511168a2d3c8d08037007e08fc59a4199838a12e415787e7077606640ce87610ef642040e08144838b0abc0e581c9038a0eec3b0877b259d16fe3d9816b13e627d40fd8aa103f207f454281f7162e2d9496285bf06420c7459a8b4d258e4ba45ad8abf097216640fd8aa103f22b5c0fb8b1703da1a3c3468b59240215bc29091ee8f6705ac4f989f503ee07e42ec83cf0e3e1c645ad8abf0cf218f42f145bf82d64b2496285bf03f62a840fc8ad703fa2a140fb8b1716ca07b41dd87df0ef622145968b35007e20143d98b58965b05ac96492c50b7e07f45428b65258e2cb425c8b5aa59327cc4fa81f7162e07e41cc8272a58b07e40b58ad703ee2c5c1b2836d169a1a349004b2d83f62a840fc8ad703ee2c5c0f683bb0fbe1dec44287b316b215bc29080f90fce07140a24af38ef61d8429292e08f671a2c90085750dd116fe0fe8a8505560abc59a92c716b505ae5b281fd03ee07b454a87b302ce0d7c53f816b0b7e16e429085250a4e2ca45918b2d15e62db45f5913f05560abc57c92e516552fae0fb831d0d1e2c2a5b6c1f7111e1a2c9734af383ee251c4a481f9071a09ce9748abe82d707dc3d98167128e07f453f894906be2a545b281f902d62be401f82ab06422bcc55f8b6d165612e49748b2d0be209cc065919f0eb909ce0fb81f907920f3c038807b04e62aa25b7c321055600fc1dd92dd0ec22dba5b6c1fd03ee29fc0f685d9079e19e43218af1164e02ec58184ad16c60e245b692c495e72a5419081fd03ee059c53f82ab007e0d7c0f685d9079e1c641c692dd227e0eec0ca889d0ec2032c2d984b90e122cac317867882d707dc3d98167152a2d94579816b064a0c745968b0b258e2cac380c1f703f2059c4a4894725d22afc0fe8a7f09720d7c2eb83cd03da1a3435f92c9165e1b742f68beb0dd2222c44688670e861c0493b52e98bae17341e683c3255f4abc35f416b8f66059c0fb8947129207e40b5838d157e4b668d092d895e317641e786450cf105ae3d9816715e607f40fb8a7f16ca07b40fc83c90bb2174c1e7816b05420abc5818b2b0cf24b9431786470c8a2c8c5938abf0dc212dc2ca86fb0e124b24873416b8f66059c0fb8af116162a540fe8a7f03da))) (q (q (ReplayFast.packedGroup 6 0xf3c0cb80bb0382066c1d9835b159a1a3433f852703920fec0a341c983f2024c05d809503ee2adc0fe8a7901362b2404e8ae9052a2b5c0c68abf077207241c5877311220a5a0cdc1f703f2063404981970176025455b81fd14f2026c564809d15d20a5455f871903822b5c1c581fb151e07b413184730cfe066c86a8777028e14843458aea88e7149c19290d6852b0f3c1e1864d0529098e0fc809303fa29e40fd8263151d0fee01b803f00822b0c3008ae0852f0f3c1e187090c5e0a5a1dcc1f9012607dc0c683b915ad02ee0fc809315ae06340fb80bb07731b041e486cd157d02ee0fd81f901262a3c0fe8a790176098e01f8ac300822b8401b891712320f341e786008177065c05d81f901262b5c0fb8ab7071607f453c803d03da03243b082630cfe066c346929d159a2dc41ad83ba84c707e40fe809314f202ec0fb8ab703f62a3c1e683c30a22067608a811906162b3a0cdc1fb03f2024c547831d0d1a2b320cbc1f9031a07dc3b181970ae22bea0cbc763032e066636085cd078607dc0fc818d0ec6024c56b86c70e262afa0cbc1f901262b5c1b0871b017607dc55b838b03f62a3c48b8919031a00f430981ed0dd62234447913f064a0c7433f8acd25d22afc2cc87430a424b6a05dc1f9012607dc0fe8a7903320632049c18d032e066c04983410175024e0fe81f7031a065c0b38a7f007a07e438f871b10e62cbc3128b25012601f45b5419b83fa07dc0c6819702ce29fc157887305422c0c4a389490c82178a05dc1f7031a065c0b3894712920d7c54a81ed03f202ec2dc85210a4e2ca433f92e917d62afc89f8b6d0d164b0205dc1f7031a065c0b3894712922a540fc80bb064a0c7433f8b0b25d22afc34686dd25821bfc3808872817707f40fb818d032e059c53f835f152a07b40fc8729227e1f7c1dd87c3102a219c447905915e606745b7819b01761f9c2b98afa817706340cb816703ee2be459181fd14fe0d7c01e86130bb20f3c2d783b90cc221cc303867b04c61d8c37580bb0c8619145b18b2684c707f40fb818d032e059c53f835f152a00f430981f90c4a2aa4592807b04c643fc23092b321410ee604a81f7031a065c0b38947129217342ec862f08e62c9c25083fb0bc5066e0f6819706be0674394874103fa07dc0c6816714fe07e40cd80c6833b07f40fb818d032e059c53f81f9033312cc57d4197831a00f40fe81f703da07e41e781fb13ea27cc58b8aa1150a065c1dc87c50cfe1c74293929d07922afc1cc819916b62aac2f6819d16ae18fc2f1419d83da06340fb8b1703fa2a140fd8aa10f8a19fc38e85270772065c0fc803d253a0f2455f839903322d6c2cc8613095a02740ce82a7167a18943b185750e8647420cec7290fce1d040ce80c695571c7430988870d6e2d7c43e8625227e0a9c59e47c5831a4b241dc819703fa2a140fd8aa103ee2c5c01e861303da07e494e83c9157e1c643e28b5b055e066489f85b90a42223c5ac86ed0d162d7a3e2c1f703f2063401e929d07921f1455f43b9832e07f454281fb154207dc0c6803d0c2607e41dc8325063a19fc5a6868d0d1e1d8c5ac80f916c2066e03e8afa832f063401e83b3076a0da40cd8365032e0db459e8b4d16be18945ad8aab03fa2a1425c81fb15424344290852716b21a3c33f4aab83fa2a140fd8aa113e627d41e683cf006e00fc0208b3516a618063008240954f0abc25c90e4951307e40fe8a7915ae063401e82a7055e2b1431288729203159c372411383ee07e40c6803d253a24043d98169151a07ec345868d02262c5407c8a888f6706344808a8d007a4a7430981f703f207ec1e48abf0f661a2c346811315aa2b2c07d8a89973e15342278b988f6707dc0fc8aaf073216340fe8a77151a175c1e681fb15ba4afc2b386e51106222c44888670e1218bc35f85ed1fd22b6430286030f662b02480c03d253a063430985d7079a07f40fb81f903f605bc0b98a7515160f2455f86cf0b160e344808abd06c21b9c441888b1122219c384862f0d7e17b47f48ab90c0a180c3d98aa6920307dc0fd81f915161a2c3468113156a2ab407d8b9e90e707dc0fc8aef02ce2caa37fc1f703f206342e683c30e262afc2eb83cd0d7e2a5401e81fd03f6199c302860300b621cc37f803f008a2a22439c1f703f22b0c0b38af88f8b175c1e686bf03fa2a140fd8aa1007a199c3028603166a1ece02d803f0dff2dfc5bd86ff16f119fe0c6867f16b91d8e0c681f703f2485a37dc167159919fe0fb81f92595192e2f290ee831b00f494e81f703f2063433f4641879e0f0c32082908bff0abc33045d395ea06922e0c2af097242a22dfc52722c50f262e683c30e25071690680ca82eb41248ea41718ace1b2c2a8416b86424b7201ec1f703f2063401e8bab0d062e9a08bc3250a4e425205dc0bb0d961b1c59840bb963e2c5a01ec1f703f20f242e98b6502d6045c0b9816f038a16fc317803d157e1b841c686fb0e122af444a856706c2445a01ec16b022e05cc0b785bf03f207dc0b88ab902ea00f40fc81f7038500f60fc81fd03ee29d425c82af03f62a2c2eb83cd0bca17a432586490d7e2aac05d8ab31576027c5c88b89171a2e142f785f1006a48f4901872b007a14422dfc1c503f205ac08b817303fa07dc0b78a7502e22ae425c82af0e3e23cc0fd8a8b11e22d940f685bf157a) (ReplayFast.packedGroup 6 0x38025abc25b1ee92b5656a844a96a713f417c875e969f11c41439020969b13f40954b4b8aba112a5a2c8710d652b467bb8ad11ee92cf600e82d704152cd674b8b318d063ada597c25b00d60d148194b2d8d063f6a595c2d718612ca612d9032964f3b3c592c6831df12c8e7a78b1f8d063e7258ec40b0ffe48641fa4b1b8f7e452258cc25b22912b3e2318ace95c300745704b1785ea479258ad05522dd2c4e01792aa96230d141254b0f8d023e02585c35f10fd2c2617b90f8960f3a6c0778e56960b1a047c24b03844a40ba57fce5701d637da57ec40b18b92bee76882271d7d2be63448af78d023d5a579c68915e31a0476a4adb80522b6a577c6891af1188631085f320312bae3418d9095d335fc572c6831b5d2b8616b914a95bb35f456bc6831b512ace34086891b09060e0c1808f011a0df45594183889e060c0464ac7819a113c56b923a908b13dc4a484d3158e211255ec40d09b22af2131c0cd04c52b6e20683f484c7483c131805695b313dc42244998b8a174424c41fd8816474c0fe4ad78af6023256ac0cd158a168405b4ad3856a0f42564c03115912b4632d825b0c412b3e13a901e959b13dc01983f8959701ac6e84ac98502469a563c40507cd2b16066901f016e2b0e1d481e6929315242688949104d2b0626c840b157f007c55ec3e1215e2ada55dcd8915731a046c84ab789ee443a55ac06b000d2ace0dc857b089d05760ae815f0a72015a558c5db08f21132557c45523252ab615e82c3011d2aae1bb826a9553096c0358ffe954f1d243d14aa1841a188c423879e953f44d41fa48458066211254ec39b07a12a5621080548df72a5437d8aad02de2c2a37dc1730df52a565658b4d02d22c1a549c3bf03d52a461b981b8951f0e9c32b4a8d8752195a545c3ed1a952a265a58b0502362a72542ca851612046454f4a85824604745484a7f88d2367a53ec2b501cd29e6133826507a129de25f84a0890f121c2264a758502459a4fac577089d252603687389233102c1fb487384ea16e2213c427080121be2a4806d2049211603690dc8fc70fb422447c5856e0a3a2dfc1f30b7d1f0e0f9915c833714840cd447383e611ca3d9c1f5154d045e0f9811682d707d40b5477d802e409a042c06301091dc603391728ec700c48eb475f80661dc2380c57323d51bfe0f9877c8dbb1c7483c41c3870e070a089c315022509ce0fa82728d9b07d4935469d80424a0233fc35b246500f601e911a8ccb149483542a386da2d820fcc2af03f10676151819c8c93006495d464186d648c2300c71b10dd024e29380928bff12e42ff45d98aea4a0a11ec4ed07cd08ee11e83cb0475175e29392688b9b166c8da45c184be47522dcc035042d0fee2f4918c879f15d442243cd8aea1d7a1e4c5a924e909c62f3827087870eb494843b9875a499a1dbc4c5244d0ebe19c9222860b0e8492c4297a47a17ea14ac01508220f82131c33502bd090625f80e483fb102c8fe41fb89760f920fcc4b9018e43cc2ff41f78a4617bc35a41ed85620a3a0e4c1f3063a1f7a0e1c35b06261ca20cec6350cc506361e583c705d1044e1cb851b023a1abc1078147060a1f443b940bb8cc6467c4324093864a1ad201ec1f703f206341208abf0126044c0b9816f017600f42c48ab3038617341e186490e2d02ee36083c8807b0634089834103ee07e40c680bb0126044c0b781fb02e62a2c293871d007a098c0f681c90b8500f60c68093022605bc0fb81f902e6098c0c681f903ee024c089817303da02ec38e816f03fa29d40fd8a8b064a09cc5548241157e149c01e86130b9a0f0c0ce8abd0c4a2ae496f85c084e70d74153913e833b02ec0c68093022605bc0fb81fb03f205cc545852703fa29d438e803d0c2607b41b086eb111a06743a142418226024c0c6816f03ee07e40b9824104c715945584241831a024c089816f02e607241c6858b0d9e02ec0fb81fb03f22a2c293871d03da1f8c44891f0839307e40fe81f714ea06762598ab08227024c0fb81f9031a00f494e811302d20f2455f858b03fa29f42b480bb151a149c38e81ed033a12cc34e419d81260634089816903ee2c420cdc0f90333052426f88290ee9044e04981f9022615945694113812606340fb81f9155e07f453b8a8d007a4a741e48abf0b1a02ec293871d03da066443d81130e8506662938272832f1ddc0a3411389662b4a05dc1990126063405d816903ee05bc58d8569007a184c0fc85d9079e4a741e48113157e2b742c592bf06da1bb44418891032e0ebc96887090c0a18bc33d419781760634049816f02d207dc58d811315ba0db42b4803d0c261bb44458867033207f453e85d7079a1afc2f68605032e199458c41998126063405d816903ee05bc58d81fb152607f453e803d03f22bdc01f929d0792044c55f92bf248a2dfa0cbc4b9096e2c643018b0e8177024c0c687b303ee07e456d81731575024e0c685d7079a07f40fc809315ae29e405d82ab055e2b0c43981970cfe181435f4197812602ec0c681f915ae07f453c82af10e6065c1db81f7156e07ec54783cd0786149c0cc819d028d066604980bb15121d8c0fc803d15ca15c41da86130eea22140cc86ea832f07e40fe8a7905562b0c0fd8a8f079a0f3c01b804115c2181c12040bb83ee07e40498ab703f62a3c0fe8a7915ae245c48c818d079a)) (q (ReplayFast.packedGroup 6 0x3aca30ec6811fda187480592270bd23c647c292d10d021a147c58f8925b64b760108ed4a5b72b2496cc24f25954b46037806725a1402e3408fed0c3a210403592cf01e6007c26c92270bd2179c7c48f191f0a3e0414a8c8720164b448c68ed4a5a33dbc8f38d84a0171a043428f8b0dde01ac0b285492016115c31686271a22093c15e8b1b0cf636142e8923aa023152480852cf8d024aba965c6ef0c594afe261843c9fdb3fb496492bf0d12489c2f392cb170a2cb2965c689164947ae3778aae9fdb4b2495f86890d06489c42385e90bce0d147ef8b2d1fda1edc3cd91eb1df146fe10e91bea57f489c2f492cb0d121a0c96492bf1fea3f7a965c68925671a0c95d529186520c22923c3ad0e2d2abe34d869513ea2aba91ec05900aa0afc11c51f78cb218e28d1c7352051463e39a9158a2bb1bbc34d514b85ee40a2094c02d248d0096012813f025142f6277869a9e6b01b40328d9a9d6b3fd464e4215842a09325b6c5491e692b4672486831c7d187630e849c955f14cc27747efa14608223a8c0652319187691385e70bd21874948802104b61d445578ad116da2c6c0188eb500d61fba75acd7d1eee1224140844b16de157475a4b6da522489c2f485e70ea2008412d8aaf1e222b4612d80210d023c640188f8905022dbc7c04aaf8d061a249648fdf16da3f6a3a8d29104b6489c2f385e90042211c03590c316362abc3a88f73044a08243cf8ff7258a3dda3a8d2272186211c2f3861d087e1a0495784d90ea23e0414a92b2955f1a0c3448b2f05ae4aea423c841247a2e32420c6892595201e15d8aaa8c430334625461da5222b4430e8841108e17a42f38f6708aa188478847ef959236447ec462184b63dcc31087b7100e4b143f74847908218747b38ad125220084557806d07be1e9439d884704b6084610482110491211e30e8f1110831874568929100421a047b7845523e221bc26c92af00623c6230ecad1252200843418689229617a42f38f391f9a3f7c7ed845500da196c112876325760b5c59e90bd0f3a1e7c2698841108e18728a5c6890d063f34568918f25212b4694890c322ba468c7b38455229617a42f3861323ee3dcc3d3885115a1452e22a92910042452c5c651a3a2ba430c94880210d024b2c01884d71ede13648d152cb8d024aaa8aed0c325221a0c34492cb22ba179c95f8b851fb5457686192cb0d121a0c7e68031252200848ae52cb8d1248f6341923ca1874b248618f10a5931a0c963c6891e711fbe7b687ef1eed4b16140825b00d609221efc7f3101e0f7a8fbcb8d00623de47b982ff23ed48ce17c9232a47b48f473852c185ea0be479c52bf9d6e03b471052bb9ce203ac710476d80ca00ac0e0876d0e612c6e0338b1aa567127472c8f6f179a34446c28c871562109490d52af9bf203ac72c52ab9d3a03bc72c52998d124a0634084d7a5023a7226ac4d709aa1f9a94bc6811f111db63b6812a98c70d1c631529195e62c9a945c1d325071d1444e528181da37e293ac689215d49ae3418c9ea4cf1a6434a86f109dd49668dc8f66a29700c48a552459efe1a0c7f25195892a09c21efc45500da0f7a30ec61d0bee1b8c8ca523d81de3ada871c33324690f7e87183dea46738c417a8e8ca4633ddc3418fdea44f002400585e29feb00c41a282f51fe944b6140803105ea44b2911c6891c99485e344920d8d063eda900c6891f5147c62a4806d08aa402a14ac4d9052a450c3f9518d844a00b48c64b1b805a2c6a8f5c2251679475e0358345005a412482851d38d122b5a8e8c68923731a0c7e651b5862a09ca810c27f2041469e3418c60a16b1ad485a8414a343096c1245009a3b240247fe519f90021e1a8cdc6831b6545de94c9176a31f01b422a911b231d35d63418d74a3271a0c6da482d97260eea3c6c78d1059463e3df8e54a31b1cd48f14aaf80da2aba8b9c4930902176a8b1c6831fb9457622a914b80de464a88fc2cd2065446e3f8880d21c647f288bcb7f221f1a0c7105101878209aa872c27f22cd435e2ae844ea1a71a247ad50c38d023c62857c6811edd42a61308751803e11740ca875107c5428639a916696371cdc58d509d81e603c284ac031230941ae344906a8c431fac8fe88510f36188283cc6811b0941ae3408e9ca04f1a047b25025819a0232558c44f0ab2154c5584d9180623642809c6811c312db6018822505022db2708c6811c2140361a28fec9d7f0e8c1474e9b85ea40a272ac25b16211fbe036854920250fce3f687f30fde202c41284d900da152439c84d107e61122717c55f0dc12c4e036846b16264a5a6e8ce4f01d637ca6e6c39f03cd3646112918e9aff11ac8064beb8d023e525f4c0ef1cb92f9672e80eb1c010b3e1a282ce97c739b40758e1c962301ac5884baf812643340a34bab88162ada5d3c82b09b91fde01987f7156d2e7e40791b8969b07045a64b999ca203ac6fa47518ea2021a5c8c01900c209647ff4b8d9ca203bc74b4b8b971603b40758e2e971737040778dcc9713118c88f4b85962e08943d3879b16792dfe6fa80ed1d2d2dee112864896f3006400b8dd896e31a0468e4b6f844a2db6945916696d71a245874b659d3203bc72a4abf89b22afa5adcb5b0dd52d8e90c92bc96c342744474b5f8e462d7611787b510d92d6e44188330aa1017602e8736840f1e6c1034b59803a) (q (ReplayFast.packedGroup 6 0x42623f4cbc10fd1176e5e085da87a32f041e8516fa2de47d48b4504388d6410a9a9c4ed22e14d4627b9124a317018412c918b0c914126824824ca69f09fc4bb534d868a091a9a5c3d5237d453602f914ca6931a7400347b19fd600d43d85347806a1cd42dc534588de40427f9c27f1fe641423eac7d50605456600f873897bb45648284bcd8042082a5e0cbdd17821a045e6472f8e5e02a29a1c0130446400a9a0c5f110a52f76341868917b92d4627890dc9643096416b8978961b2c845a8811b16192c8608e8119164145667f89158a67f1b541a9533d83160d4282fc3d520bd4cee8a1880ea02f405c124533984fe2dba834c02f20d11876013861c94e70114539533784fe16e299ac28108d21112999c4e502194cc627184e90bb54cbe2c081bca65b16b438b51198a664462083c535020d4cae83e8434a65335b46b984691ad54a1e0f78119062e4a1c0a04e7d86920d1c73e53278a5215f42ed5325877e0ef41744fb9874a04e40f24b3b86d20d7c59d4fb18272079a757c3310206057a1e1c6d307853aae18982c705c13aa67558ea91f623ea2755ceaf1f7215347554eaf8a92151c7575323888215943f29321906a154298fc3ed08294c761f68476a6371bbc34a41b582fe06d2469c8db119f233c469800c845f08bc3dac7b510f90c2e1d2832b0615234e466824311a1233e467824311a5236e46c88db00192b4e1d18ad2a6330aec134531786fa09a2494c92712520032499c9311266003298ac3e509dd429e15a828e97b30dcc1a84bd5811242fa0dac1b52396043a41cc839214e1ada0bcc54902f10c2e096830a97472f545d184f717b14c4e0ff8e7ea623160434d405d805a0172920c37d07a20ae415d8052a09f00843954f9f883a08f2350c379037907f601a82250042102c0fe92411f3e0fd489984b10fea1ffc41f90470bf6086410b83190a3e217443c86a10d652176433828110b93e7e0fe861924813cee1ca81d0953b0c9c54e4f2f805a463a796c281042d3c6e377929d0db6167c2bb855e8e931d243f8804907c204f4269810e9613042c087857f03752a2627a8b08950b2a145444ef38aee167c2ed4eed8026088c1058e8ba09e16e2083c10702bd3a067408e8b0a92152c7cb4e8b9f3e15347c84e819d4e3a8c2a38ea09cff3a247428e810a8e39fa744cef30a9a152c7764cf79e5e3c6c22e8cf696db2db479d8e8b0a9a3cb25b6cb6d0a96151c7444b6d96da3a3a987c50d0a1614ac1ff46558cae19542f29082a61b131433d530b8b0206ea984c10303714c1e2d580af03c91a7600f874704461a74024530587460adc1e853038d361a4c29b83330d7d4c06281816302694bfe2bb85290b36176a97ec4bf07fd4bee349837b05d14be60318457088d4bde0d98582a5eb1844979c60b058208da978c6bd0a7604e4976c13725d70e9418452e186aa0d4c1cf818aa5bb169437052d18bbe0cbc1998610a51f26dc4dd83ed137d3cde13f82831e6d47de4d589770c2e26ba8f5c68519c146fe2f385e2a153096458d47c387221f0a6bfc0691afd2af600f8abc833715bc0cd47b38e3e1eca042c01b01091d4e0348752a12b0f5c2f14be997d23a8a151c71b05452de600d8b78833b12ac0ce44278bce109a80fc0cd00ad2d8e0d481889587033489d8495016e407c2d38ac284df0ae41bf826e958f171c2af4a7786e20d423f7c6ef0db11d9611287ee8c3b400488144d588a213521f8c3d70019060e8fb84d6800b060c002884087df199c30541838d021a24002818309b24aba0c1c1830d020fbc34483f1003e47c47b741838d020fbc344849d0c3a0fc426c92eb01e60594078806b003e002400585e31daa096c8548d112186060c5b18b1b0bca102c3b28dae904710cc90d418396c610340c18c868fc70cbc34c4765881a4b846404183889a113c0c18ac70ab229da1f9c689259d0fbe97587650d121a041f8801f1ede0fcc26c854900d60fba1f8c689000a4b3a1f7c3e10fc64a9c1f783f12022208c26847e3904e203c3f184d08ecb001434492eb0d024abc7c284d90012127400585e30d021a2430e92ed003e03cc0358165001600248d690c30eca2d8c227844d03061bbc20685590aa6189c2628c87247612823b2c01f01e60f648618d11006a017c0ca91eb000e0b443b248219c9a03ac6f847f78dde18a226bc0351ff21ea41fa91bf0b7100163fb8005003e4a62002d2eb0fee20843fb929909b2002400585e325d600cc27b84d70d021a247b78f810bca3e2478c8fef08d242543fa80050fd64a3a410cac12531135e34086890fee045426b80f301e2435c24e47f78d121a0496e86810d12208497580330fee3dbc56c83db10dd1fde96886810d124bac7c0840b0fed4b4634086891daa1a0434480090016178c78c92eb0bca3e2427b92d10fef01ac3fb52d1881a321c0358b4f1b0a00cc0b28115224a118c56a92d11a212bce17f91589043208457952ef881642c45d54821a5d62084340868909ee00cc01089491edd208627b882109a214fc227482190423fe490c8acca5db113437786270c5a0af431f52eb8c3a4ba63449026a12b00cc27b8739224a4254413844109a14b9e205822521f13a4e74980ef1c994b961608678a5c303ac5634fb18a963ec296fc7af23c54b6e3778626a5a30964564501da03a1caa805c06b00de) (ReplayFast.packedGroup 6 0x32e6041845708ba233407c8e1497e7261c0418a1c90eb21d45f989ef02de47ac66d4bf3801203e426c88db02de336a5d3cb6d1cfe014c5d388a9116a22e444f88a706d2020c111887e974f41f47408b6d1cfe240443a8ba713de238c4b4816f007e2fca5d3c0f909b2232c1118c009653287407c88de920301ec03e898090eb3314667854d197105b60b685810dee3c7a0b6c37700ea1a4c19982e902da14fc97b80f49027183c35f477d80422a821e6c5f31941084e2e786be82db084c1bb80750d260ccc17480f302da1584004907d01ea06cc3b4808d021a243c48386130c4e0f343be890284270ddc03a869306660ba4079816d0ac200240c9810d042629845248875145203d43b4808d0c26189c1e68a130efb14741ed884909be20ac40943cd8ba2173c0268603087903d607a826c8427064c0b682a30c263c7a0b6c37700e209b413482bd0dee189a040c587099214545d3883a80eb15f417e807500e20204136837701eb189c15e826880eb01d42bb82fd0afe15f44fa82d10ba2173c2e2877d0c5a189c275868f049e4a841bb82bd077e0c441978331064e09a404680f5122e247c46388f5123a23f459485271202222439f87770bae1adc35385ed0bea244c481850b087a045401b814681eb17442e28561001207c4864821314522984535871d079a149c07a816d06a20d4c0b2818b0d823e4c36c416d93c625cc53081f10ac2002487a818f13f605b473f8b6d06be0e1c0d2821f20cd084e2e2856106da0a8c37680f51112223439f878b034a05941a890f502da277452f85d70d4a1c4c531416d82ca05bc0b68e8916da272c4ae82131ffd432600488e711da0db4376888d0f1606940b2816f06a2236a03ac57f0c2601d478fc76904d90f360f885d10b8a1584004871d0a4e0f345148a6112e63c7c36086d90dbe0d440b2818b1f27347c7778a3a9e3f29840048353031e27ec73f8b6d06be088c86443cd8b8a1584004836d079a43243c3878b0eee22340a283cf022a1b041a9818f03ce3c7c4ee8119128d3c7e36086cb1cfe2db4111895c9ddf02bc321849e9a3f1624253932296531b04365835311fd201e32382908efb15fc9b18769811a201c04842fd8ba2171493c408185fa15fc47b898100fa22a403a8577131615f431680910012020422b84411e3e261492d897704fe36340578927031605a4752408193ea15f4316807505fa26043be857f11ee020426982d11f2608343d187690fe20f842be862d13ea01d47b5857f05fa23dc4c8836d09a60b442b084eb0d1e1bb470a898f111203fc29186830e7e49a203ac57f05fa23dc2be8991130218b4048857713ea0b442e880090c2a2634275818d25da19e468f8b7900ea117422c8dff1db206545948ea1067a063a68fcedd132218544c6898b08aa110468b89850a8e190c36c8d1e9dbb349c3448d0699b309643becedd08ae3bba17ec57d0c5a15fc048857713ea134c168800909d6336417e836f21ea063c3be93630106426e51182591cfd1df6004818f122e247c47f8e7f0d96389c69f877d1d750bf666c868f09d615f4316857f0ac20ba4188832f06620c9c84d891f123a23d446388fd0e360dac37682a503e62224447913f0e7e175c17e82f31e29426e27582e9065e33640c6868f0afa18b42bf80910aee17442b0836921364d8c0418a23144e4d9c4b185ed0be2420c512509b9452020c9b14cd989d6063434792ed0afa18b42bf80910ba215849b2836926d228a453580830c32299c84185ed19b20dbc17483bf06220cc41a888ed02ca149c0d2909b0d6d33662bb857d14c228a42bf89f5001243d40c789fb1d0205bc22a8cd8a6d315f42bf936506d213ac0c6868f0c5a02442bb89f50ba21584004861b0c2e288c5138a25210617b49b3836f21ea063c4f58e7f0d9605bc1308ce0a6cf0ba41df83110662237c29381cb0d821b2c1a989eaa6cb247c30d8906a6c734bc3448d0ca5db17442e2927920f94a6e1cf9088a387177c2e785c724ca470c296852b0a5e140c4c7897f119a0c344bd93632492015415f87e30471470e2ef9265238600244c484010a6e109429c898f047623344aa869925da48944bd93650d4e04742f88e5f18964a6c71e52ed8bbe100429c8009064e4bb418653658a72233429b898f13120024912897b0d4e04747395363847625542fa804526c331bc65282f719014d7e19185f10d694d7615780c8a6b716742ed535983aa04da10dc18b06e60d4a095c03105ea086c82a812aa6af03ac0a58136a6ab16041c081b8a66310a41f251c78dee1a6a3ddc7bb0495431e2948506919f16ac05784bf260e07a48e383bf07820e941cf80e7119e431a75cceb9068e3a5a97ec02d04fe1dc2467c4bf01ce039497e84bf01ca03ac073814b022a03cc24d83d7089e40ac954810d17aa06cc6e392490a5a08e42f688cf11b6214c4fc48cfa662233c1218853131d4bf60a580eb25fa06cc275810ca663234442989aca5fb052c075850320c6176c2ef842125fa2a525e0d0450b71280e5008a030bc52b4e5e08ad2a64f2f04998530597824c9a97fcbc126093bce5e08ef2a5532f0497f4a9d97822a72920cbc1248145ce5e0917295632f045584a79978229e293ccbc125510fa65e083e8a4932f0493c51f5978249225e2cbc1178944265e09108a10f2f0484350999782))))) (q (q (q (ReplayFast.packedGroup 6 0x378c361c6891bcd160e03a80090aab13ac088436b86e203d20d9ccf90d1233d20d6c051047505b64b9860111e9045e3448ef480eb06b408b816d00ea174483e8583012218b40d9836b1302264447b897d0d8601f445488770aaa18544c682c3197219e22aac877174e115c66b8f871ed60d242aa8e9899af0d1c1a28ebb0aaa3f5243bc5530aae21dc66783451d4a115c7584ccf9ea6115c7b5487788ba11647a683451d411b0e0b6811706d626440d688f706da06cc4be8075130e260431680910b0641f434983330ba2173c2b086c30d821b6c2ec8889111a20043c581a5034e059c69f80f301f2249c30a818d119a26348418679075e058c09786030c8600dc4c4897f130a0fb420946c386da158459d86c302ca15540d2878b111a1ba41a3924e8d871354689834519c113561a4834719ad0dae0d9816d022e18b40d6809100ea160c83e836b123e28a44fd808309aa1b242aa85530d860d2467946c984b6339422a8ce88d87336c66a44d5967634fc2ab887686d706cc0b681170c5a06b40488ccf13d60dac36186c909a91b0e1b581b3199e06b40b6809104be27ac7448cf286d706cc66789eb035a241c2b08075022e05b4048862d0b061b0c1b585d10d82155c2ec888d0f163c1c30b8a2504be069c079818d0cf2191476e4f0790ee059c49c925f1a7e240445a80ad1dbb090c4cf4d3f868a3432667c16d022e18b40d6809100ea160c83e861b199e154c66c9362999f186c03a8117035a05b4048862d0b0606cc83e882b199e23fc04186871a19333e59d8cd90aaa0d2443b46c38db61b1c30d882b0d86248c4ff8083167520ae26a8d3f010623fa363c9eb145a1b1c26a825f19e5135659d82591e0d06ce0b681170c5a06b404880750b0641f41b781b306aa0d4c2aa8187070a0e841cd839d1056333c48f890f120e248c47e88f111f24d9438d836b0b3207bc14e8cd91a36343467e8d291a5e0bb426a4ccf90560dbc0d98353073a0e841e0811700ea06b42c18355030e0594349833305d203cc0b680910ba215841b481a30f061e3c6678edd14de253c4d79285012a026c07288c29dbb186c3004ccf945a24e44cf9285012a026c07288b490570dbc0d9835307360e841c2811700ea06b42c18355030e0594349833305d203cc0b685cf0b8a15844c888f712f6264c493836d0b324a2408a81230a1626220d9c36f02da045c3168075035a160c2e886c10dae155c1a883c1073e0e740d9899111ee264c49389770bb2220c448823f0c5e18cc33c898c83670dbc08b8075035a160c2ab8351073a0f041c290650aa61b04004869306660ba4086816d0c5a024483e85d10366097c66c8907145227444cf81f106d20f3c480871b053a223c45a913f01d20c54025896283670dbc08b8075035a160c2ab8351073e0f041c286d70d821a4c19982e901e605b431680910ba215849b1936506d2069c3c1878b112222340d985d9145106ce30c861b14ce29bc4a786790b3218bc38441ad822e01d4349833302da15841bc857b05d203cc0d681b3020620ac1a8835507421b62415c44f0c5a41f436f882b13e625f44f58f1f10ee3364694854d1a7d20ae316907d105626447d28edc905718b4227907d10563b747cb8cd9213520ae1b0898b119a261c36585210dd222244158cce9f4b113c5148a6119b2098473f4edd889e2cec6798fa51452298474084551db93e9630d86cb14453e5e22782610c3639fc5114f938f16068a78fc9fb0c3627aa744c25b068e338a679c25b19e532e64c0807d08ba116445480e524c61b247cb4ba79f4a0d1c7a94b3b9a7e0d1c686487799b63a0a08bc579089e01d4004858106f605b416885d10ac21a3437b86f1022e0ba4079810d10ee2e9c59d818b073e063a59dc3c1012241f41aa8e7f16da3a0465c8cdb1d1223fc5ed8173120623c459d83a5075223d447e820f11f13a261b4816f13d627e44f780830a3e0f6c74481a69973260447b8987131e25f41ed8f1e974f158403a816d06f615e42c0868d0de2174437b811705d203cc004810d10ee0244227907d07a20d4c0c78e7f16da3a045d38bdb197226041ed898697b7243c1ed8906974f01d4004857920fa1bc42b0816d06f6160434685d10dee045c17480f3021a21dc2278353031e3a045b68e7f07a20a6c04882d10b8a3e4c47b891d121e23fc66d871d0a3e0d740b98ba711e2079c096812f11fa244c18c838709921a9c5ed90d49f2732e44c3898f12fa3c7e28f87991d132e9c3c34cb9997205bc66dc25904b633725d3c82b0e7e2e9c90a8ccf899a137265cc36913d627e44f780830a3e069c3c387890e7e2e9c4ae82bf05820acc45889f7133212cc30c885c974f0c8c11286b690ef262c52f8a431446245c1b4851f010607c40d387870f121e2c415886709be0f6c5068ba706a621dc4f94ba78e3a0e141e08b3b12da0a9419183ba9677014411b487787a20a6c43b832312da0afc02882c1056622f411d8a5d135212cc2f68619103921de38e83bb070e0c244ee41178122113c83e8009077e0f2c188832f06620c9c1728353031e045c4c588e71486288c48b80f901063314664887588aa330208bc0911cfe2db443a88f7123a23d446388fd11fe1c741528223044a0e1c1ae811705fe11ca43ad07d1d022e9c074803710ea2fcc65c8a2711be2cec4f5816f10ed) (ReplayFast.packedGroup 6 0x148c2aa46f781860d0418d80750582197e11c83370d29197607d81488aab0c7c41c43418636189c03a88fb0636247c1b3891b01861584483834109620ef41e383c5047217b43e8865d103a18bc14888f8868301d400485551236241c258807511f60c6c48f83670186158434d86950dda15dc19b888b06821b7c36c83a123ea0f4404888f70566096447c885d19f90d062bb89f50012201c0c787f105b10c6e03a88fb001215e42be844f122e0444487907d0de21bdc37c8807031e3a0416c82d709b23dd2061c0750012030c2bc844f02da23ec47a89170de207fc18d88f706fe201c0c788ff16da0d6c11283410c4a246c3d988a305761bdc135462586fe18942c1c2bd04d50d0619f834082db05b42bc86f10b060dd4403458380ea00242be81110de215e40c7857d0af2113c37b858286af0d5c4f9854d0a96384a2c1c2d905ae03f47c38e99069227ba16ccdcf1c2a389c2a6835713e505b62be907d00ea00240888579089e26f44e0816d031e26d40b786f11d023ae426c86f71b9d05b62bc83750de2201a061c0750ac2002416c830113ea15dc3cc833d02da271c47d8959137227041b681f1043e088411182250b06197c1aa880702ca062c1b881bf0c5a02444bc82591a520694220878925fa26ec3a080c3196602bc456465f80ea271c38d85610d821b6437583a11116223c433913f04fa2654148862f0c8a197c4e1458380ea23ec1e083c7100e0dae1a881650b0505b63cc83010aee27d416c856102da087c110822503fe0dac316899111ee26044c5871b06ce07c43ef83a10f060f1c40383510d820594375888d111e1e2c89f81a504fa01f44bb82b511511f7e4c5899113261b6436283551f0e059416b86008f070d9c38d85d10ac20e843c1862f0fbe2634322864312ee261413f827d0b12129c220913f103e11d23efc62f06ce197c3e8c86910c51e0e33c8291131a25dc258828121f50dae2e2856100120dc407a880700e2023436086d905760e8413583510c4e05940c5836b05ae0b543e881a505461e0c5148a61102e491c31786450c8626bc3ef8a3a8fa3189c2e885c50ac2247c48389170dd6220c40b87d10cf618bc322864311f2242c3efc27f174d1f46333924686d7189c2e8856106d6247c48389170e360d9c37588850fa2199c14888f9050209f45e387de8fa319ec7b486430882242a1b5c62703e20d940d2878b20b222341e78a2914c20dac33386431ed2110451d436b852226bc140827d17921f7a0b6c97311ea0d9c0b6836b0fa20dc440386c10db21bac1d0888d06a21e2c0b281a4900f002497047d18c5a0244686436b80e209641b589548f330c042bb82d900ea002436f818f0f3225644b988f512ba25b40b786cb1d3e05b616b816c8f3300242bb818f0dbe01d410f82210f3218b404887d103fe264447b897d131621dc0b786cb05ae3a7a3e8c9b512f2096459d47998442087c2bb80750ac21f445d489c711f626d41b68807067e1e625d4c7d10aee087c110887713f623fc4f989eb06ce07c438d85d10ac2002437682a30c02223c038807d02d244fc458893304fa42fc056899890ef00242bb818f0dbe15841ad8799068a0d1c2758dd28f3300240c786df06821e6438d880710ee245a403c71b03e21f7c4429059079e0d240d14799923e29840f8816f0f322ea483347d18aee087c11087d10012063c36f89f500ea201c4e3891f13f6298416b816f1d2a3a7c2a38e96900f088410f80090aee063c03a85610e361fc40f8836d100e26d44e0816f0d960f3c74f888f067e44fa403c71b044a088410f82d70dda220c445888f102e219c89f827d068227cc4f589990d8607b4158862f012a197c4fb880713da2e9e2c48343894e110423a434186820d0c74f47f1801215dc0c789f500ea23ec47f891705ae1b2c7b88e9f0a923dea3e8c6df00ea15841c283bd01ea01c43e887f10e362e9c47d88ff122e0d9c16b88778d962f4443b4ba78e3615840f8836d10ef1f7c434c8850dd91fc6004818f00ea15844e3891f13f629841b282d703e205bc5d4906703491f46004818f0dbe01d43e889c7123e27ec530836502de41b45d8834717511f46004818f00ea158438d886911f623fc48b83670d961bac447913f17a20d145d646c385620a420b6c97311ea05b41518165068a01c412c895d12aa0dc41a883c104d10b6603a869b00ea0b644ac897306ce23d42e885c50ac227d42bb896312da1bb4446878b0d860b5c78792791e163c4422b85490349160e03a89b9138e0db42b086c1069a19041e78979111a03d43c5807103490b662c1801d00ea17442e280090bbe0b6418084d313ea15dc3e881ff05ae3a1c78a8f0f0d2a49e40c7818b0c5a189c0378f0b067a0dc41cf82bd04960d4c1e887bf0db21aec3f8867b1e260f84321840b080a0ffc78647d180ea158400489c711f627041b686ed111a1e2c0d2807104b225e407a83710dbe26d40c786cb1d1d0c0603a869a85b3160c03a816505b20b5c1a288fb136a065434d83550aee1b641d0835106e202443168cfc85b303cc03a8561176e3c545da869b0d2a27d42bb8f111e1e18b43138549057a245c53089c106ca065416c80f70dda33d44738883111e02341d7922906721f4408a80cd14f20e1489f8301053e277475f89a88d871b0c2758de28d8713ac36145838b06)) (q (ReplayFast.packedGroup 6 0x1e2409d8657100f0cac1d3c3a706111fc617a89d48fdb01d42ef84012356168c23f85da8fa300242ef813702761e2419580bd06122a3c6da4789801204dc8de813a8c43392401a8e3d017a02dc13a81750e2a188466947158446004c9a3417584b200640ba46f99cb21bc63448e708d9700dc020803f136e2564304823a8ba312cc2b880c70dd622143ad45c5806e088c11d89588b032704220857fa4023d6a2bec0fd01f6231a2bcc44d097e02322bbc7d112f1152e19892fa89cf00244f98169126513566eb86891bb5117e004815902190dc611d85df0a720cd4979436b9baa37646128ddd0822089c4af4357886e0bf41ab8c5518ae102c180435785fa089c7608411060328442f88a0e85fb25bc4b885ef12bd05b651c83ed1421045e7dc81e8818700240ee818b017a06242ad839d06ea0d4a03ac30102da15f417e80750c5a030c273811706ae3b4a08bc16d0602139c2be82fd00ea18b4061811706af0bf403a816d13ea030c12f898108ba116476c430182da0bf403a857f0122030c671868919d501d60b689f50afe15f42bb80750ba217142b0800906360dc440386130c4e03d436086d900e202341d0835102ca062c1808eef06ae242c48f8907088216241b38b5a86af0c040b6857d00ea15841b281a50f121e2c40a888d079e28a451d8441094e117a180c16d0afe15f42bb80750ac2298448b8367245d0bf60b689f50afe15f42bb80c30012063c36f82fd06d627ca16cc0090a9505b600483010af2113c83e858101861bc40b686f905b2201c136818f1cfe245c511898b13e6020c36484d5105501d61ab80c300ea00242bc8581089e270437886f90a9739fc403818e86af01d41ab869a8837377c12f8cba86d739f476b83451d090d5e0618075001215dc2bf8357136a1b2c0c786df068a0d1c742435780ea15fc47d8577138e0d5c309836b0c590d5e03a857f11f626e4061831b12f2024430d808319d90c6e136837106350bf6004818f0dbe39fa061c0750ba20024061861305fa0d5c2a589c704b625e413687150aee15fc4fa89c11372023430a82bb138609ac8418371136a063c36f8345068e402c7598e8f08aa110475384e907ca106c6e984051d52007495e471580ea1a6c2a5c3570186184c03a883889d72bd40d143578186184c03a854b05b21a6c38a80c30c26152c16c807105fa0b5c16a856109a615dc2bf8091011a0aec13583710dbe0d5c22a87ed145248244834357801215fc2bb818f087e0bf416b84e709d6382c1ab8dc88e2b030c309854b05b20bf416b87150aee15fc048808d057609ac1b886df001215fc2bb818f13ea13ac6e583571c351c5606186130a960b64180454b8186096c17e82d70c2601d413692930fe2264430a898d0e2a1a6c309929313ea21741ec854a90bb184c136857f11ee27d494985d110ba240445482c3076e420c3f0854b89d6152a42ecd1509da331238ac0c30c2609b412d929305fa0b5c3f889910c2a263416a80750ac2153434d85770afe262c47b8441034e26143c5888d0bb21b041a386c512fa264c1d086430e291fc60618075001215e42be8581089e41f4088854b0a9a21d22a5ccc508ba37fa17ec0c30c2601d400482fd0fe2152c2bc857d0b020b64227811104da37cc12d87d08fe3030c30980750fe220e616c826d04b625e23f8c0751372030c30989c70c2a186c4e187f112f1207613f8d828fe30af4135837d06e21b2c2bb869a8d9726d447d89c7001227040c786df02de1b2c74f42fd8186184c17e825b25264bb48d2454d8c26098422c929285fb030c309800905b20bf4180801d09a615dc2bf8091011a0aec1358371031e139c36f854d1d221fb474f454d86923d648f88f7a869315341a442d98b020244046837f05b11f464c380fd11ed152e17e80f30186184c03a85d10b8a00243e887f1011a024415d826b06e21a6c93c8aaf0aee3d9c36f818f1ee23a542a58349869227ca3f8c0750afe1a6a3e8c2fd01e6030c30980750ba2171434d9279155e3d34683825b08ba4a4a17ec07505fa1a6a2a9c553089d0bf606184d313ea15dc3e884eb1be61fb417e8dee8fdb01bc12d84550fbe28a451187ed0d9646223e8c9f50fa213ac6f947d185fa15dc26980c309d637ec6f7825b0fa11f7e0108ffc8fa31b7c0378021067a092c85c8ffc8637023416cc2bb04d505b603a91c6818701d4061857f2621030e03a80c3063605b434d40c381860c6c0b6807505b215dc3e8836b12f2024412c93628fa327044e38009136a1b7c0c7816f0d963aea061c31b02da030c03a862705821a5419b860504710dae1b888070db20e841b546f78a420c94443465f85720d061b8826885b30c6c0b683410c4e002403a86f702160c6c0b680c30ba2171434d89f50aee1a5493c83370cbe0244046824f057209ac11b8371019a43d40c782d9003a0b5c78a8b1b1b01197e32f82d70fa11bde1a0831b02da030c03a85d10b8a1bdc34d84eb24f227d431387990fa3381470a8cc904b2115c9494799866a024404682b90f07012c11b46f781860cd41a085cf01e60b5c0b1804b063605b403a85d10b8a1a6c93c89f50c4e023432fcd0d04b2333c94945418ef615021a0c0c305820c6c0b680750cbe030c18d816d00ea181434a431b818601d42b088fb06820c6c48f86f70bda1814303891d1206) (q (ReplayFast.packedGroup 6 0x13544ad88cb12ae23d40f9852101f60e3c044814912aa1dd43bd8363053a1f341dd82e117260bdc5ce44d58392235c46388d1041e022446681ff1baa136476141c983e6148407d81490eea1dec3e681c906c608b416c820f1bc60b546ea41c985c607fc116829f03920b664bd808911f908b64bb808911f10726107838f1059030e0388009021e014c01b89d7137a25a44718a1d134a07cc14f820f071e030c4878089130e07fc1b18bb30459030e1b280f70ae6069c5c990590391021635d8339066e016402984c30d7a0cb4199907d086a002408780750bb61a6c01b85df06220f141e583bf215a09a40de91e709261f0420180c3015a166c2d2850506a21b8442884d5010a26f44c3896905b2290a26ac8f711f623d448b82d983fe0b62042c0370ade21a404288d50df6148407c90de810b21a402c840500a602fc01b80090afa21d442e84d5010a25ec49488cd023236fa43ac56f11962574492896d0a4205cc86f44d58afa07fc26a4851a0fa214474089dd1316270451189f31486245c15281ff010615f4440485d8ade21a443f885c90d30d7c1b48365166d217646a88cd0afa07fc449485192d2232c0cd88f49057169c3f8c1350a191f0620185a701791a1e19f85990d0d1c2e19483a68d0f0d141a3861f839e4a0c38345478b26166452c41e182060ba20a8c075001217242e381510b3a42642d585a303c2151c30f813b0de1187e0a88687092e16742e480750b8e42642d585a303c2151c30f82810d9f1a247ef468782a216742e480750b8e42642d585a303c2151c0048687027604dc30f832b04fe0c241cd81910dc21fc2343c1510b3a172403a85c7213216ac2d181e10de2151a30fc009061a04dc3c4832b06120e6c4cc81910dc20d141a38ebc8a8f00243438e5906ab04ec10dc137073646ea0f0c1510b4616ac2e480750b8e42642ce8463022a00c418681e10436151c1aa8d851eca1a1c248833d05261dc44d38123132d151e13f82811b3212446da421b83c2045418681510b4616742d585c900ea171c84c821b05ea0d544ec827f09ee36a210dc1e102a216742d585c900ea171c84c846300de36143438f7904fe0cf43e08acc83c305442ce85ab0b9201d42e3909908c601bc24b81e104361a1c7bc8f89067a2b3414087c0843707840a88497022a0c342d1859d0b56172403a85c721320bd41aa89d9050213dc7ef41e182a2125c2e3807522e616ac2e490990b3a3d947e1828106a905462ef81e302a2100c10d85470b4216b40f081dd061a187c17a89d913aa27743678ead0a923eda367c2f5006201bc2ef84f708d23adc7ef83450cae09d47fd461f83c6151c0f086f88a8f177c0a8840303c601bc05e87890a8e05440f180bd0f120c3413a80b7056a086c04a858500de002401882f5125e3fec1c5833d068a0d1c0e8879711361c1c4f3859f07560644148870d1d79086e2ef81510806078c0378ed51eca187c10d833d0d9e02dc01a81750e2a34440668c868d9f16842d681dd0dc2217230fc5df04ea0a0405e924b1f11086e2ef815108063d9401a8ed503c601bc004824d0f721ea42dc8feb043a088c1758c87043639640f0813a843701bc12687b91ff23b547bc8ab702ea101480f8d1082a3078c03785df0b36169c2d280b7017a0ad413a815100620d5476a8687067a0e7410d824d05221b643dc87b70c9e1b8c3d488510cb2459c7c086671f0a096c30f468780121b840c8885c86ab0454186803100de002417a89dd125e279c7fd833d0d9e05cc37081911d7905460f185a7017a09d405b82b50b4a166c03783550dc21b6419e839d06ea09342e587b90f521be4282815105d63fac310cf650d123eda2a3c6211cc905462d380090a0a04d40a886870d123b547b28547190d1a1e77c8fb7193e151e11185b886ab169c2cd8009043606442a3885d1d7a0d147f0854913e5086e0048355073a086a2a3c5a70b3600240c8834910ba0d1c4f985471d6d078e00485df0e16078c2cd85a70b4a20ac149864f056e3afc147839d0dc206443f8868710d20d2475685051c6121a67e285051cf51a1e37080090322217417a892f0d0e070475e485d9f160d2474e482b83c6169438585df0cae21746cc8d851b6a1414140882a90bb177c0f185a50cae1c2c13f89a308de3f0c7c4850510571be418682f5132d078e38585df0806366413f81e3134611bc7e186570e1a167c7e289a90a8e3eda0f1c70b0bbe100c6cc827f005a3d9477585c700de0024149908b03c60c3473282f502ea2764692882b0b3e1684327892f056e046c0e0828f11ae3ab41ce8b6302bd20ae4ec89dd099e3eda385c85d0e160a4c00485df09e2166c2d385a50c9e0adc147839d0dc206443f8846b1afe24f451e89ed0d9e05cc75e47f19b6e0d246ab470b90ba0a4c317908b04ea00d42ef886908d628c43858a350fe2151c2a484f703c639ec43a8e3083c70a4c2ef882b0b5a078c3e2864e8fe33de43f8882b037e07643b883451d6d1fc67bc830d0fe239c2385c46b04ea00d42c2806f0a7e167c2d09053089228f43c4893d0716202440787190e160c3482087a90e7622744ea80a90b7246d48a448758e1a1b8488482b70c9d217642e827f10d336143448da890bb177c4d1846b08d236d432b870d0b3e36dc4d485471b5120e60c69325052120ae00485df026e) (ReplayFast.packedGroup 6 0x281a4d4c1f3137626dc25485251382271c38d93231371247e1a9891f136625644da89b7008a21dc43f8347044a24a617b8ca4868f0d1c63b491f910e256c4af895d058e245c63c8c7b0816320248bcf5f081e10447a5489398a63b342078ed0910f221c4be89cb13d207fc0228c5318c20bdc6284887910e072402282c712fe07fc57d488790ee07fc4bd8881858e21fe6328225190121de6318c5290d3059c71647c192ae07fc4bb424185ea0bdc6e241c992b601144e6419b810a1aec35e80750012177c19b8333065a0ce418883c5077e07241f283ff262a1a6c12085bb0272066c46b88d511ba237c47188e511c20f6c1f687c11cb60bd47a545bb8b4e141a0cdc5df07fe0f940048139033621a42dd89b690d320dc43a804518d231ec6168c57170a324a0cdc5df07fe0f9403a928f0b76066c2b481bd01121bec42e886910eb256c08e896a90d301140ff8c5b06d631545608c5c90bb26141f689888b7727344af8a09140e047406180fb0b760daa120c5df07fe0f9403a8009026a143412081bd01120b6423b8581251e1bec4af8a07105725fc07d81ff06d51bee41583ed12ce1bec4c2482b92d6262437dc04503fe30ea2c0c50d08ee20dc415447790ba276408c894285b3002409a85df07fe0f9446b88dd11be238c47288e111920f6c1f681231cb509062ef83ff001204d4286847705b24cfc12042d98bbe0ffc00481350a1a0f9437d882b106e2a1442e858105b1217608d811d125d20de72d8e630822310a415c50d161a257c50480c31c6e088c62146fb8bbe0ffc28683e5251e15a426a819b06d62c344af8a09018616ee1118c2088ef002409a818b06a2090423b928f09aa15a40cd89cd13d22c341638dba833716041f689671436066c517458192d628fc50f819b808a0f6c0cd45699206244c1f6890a89ab03ec07b890e88ef177c1ff844d08ee13544dd85811371135607b82d888ef384470642d987ca240c5ed890f0afa37f2120c00911ae235446f88e311ca232446d88c70ad615f41c8812306be059c94441c9810a1aec35e80750012177c199832d06720f141e583bf0986176c07480e7087610f4038809507d6100c1ec907d0b36169c2d2868b0db202f41a98291032218bc92b81b90c26072416c824111ce232487488da85b3270449690e9136909061b3824110320b64376888b111a20543c590db120e242c253846085b316ec2b88477143509061b3888520b21bb486d8571120d07264f189c711da29844a789fb123e15a41c8811906be059c07b9288810b1aec35e807500120cdc199832d06720c441e283cb006e014c02c84c30bb61614042868b0392090421a83d909da20ac09c82d909aa1bec52a88ed12e6047428d80c3028e083c3b989af0f1e422c0568095129e0e440e946fb80b2014c1e283cb06ce20dc37d88df11c215c4253885110ba1bb423088151115217630986150c3619f41358a9890a301d40388269037a233404188c6906f01d41e283cb1462287c2b884a7106e1bb4445881508c201c413481bd1312020c4894837878a0f2c30986150c3619f41358b408df707cc01b8311078a0f2c08e851b0186051c3ba8777110a1bec2b885670aea258c5118907041e49ec4cf80cd21151bee38d883b0dda184c33e86fb143612ac51246fb894e12c451b44d591ae27444f189d913aa07cc2b884a70e360d9c28d87e5110a1bb430986150c3619f41358b3885b3161403a8009078a0efc2ce85ab0b521b642278353032206e436284d511ae265c4e888fd13c627644ee892f0ae20db407b839502360b6226ac00903221bec26a46c58162422a26ac8d111f226bc4d389a912560db42ba80f7023a0e4416cc1692511090603a805900a6130c2ed80370012177c1e283cb077e2b7c26a84ef01e6042c0c982d912ae265c46889af0e360d9c36284030b56124c120892b045a0e4415292868d8b26bc2ef85a30b36169c2d285050cae1b644d480bd125626c433d86c517aa04648fb862d1ced0b660c9800910a2168c2cd85a70b4a1b6422580bd06a603945ea819105b22174107883690bb2db44c5824313e521460c985df080616742d585a90926090424286d917aa47ec1a986fb05b3256c16c931313b91bee36c86fb106f25cc4b68925106e257237dc20f16da298c4738113149d072603a805900a6130c2ed80370bbe0c444d988d512b2271c0e4843509aa265410786fb080626fc2d4811313911bee4ca89c70bbe168c2cd85a50cae26ec36c89c1139218dc3628f4889ab130c2ef83c507960efc84582910162033489d82690b4a18b492b41c98e3623540f989b30b0a00dc004841d137220ac2b88139137e047428d81470eee030c41d820f094e12c44ca89bb2486270a061ce411c9213d4721408586720cdc02980370d760024199832d06220f141e583bf0d36043c83e8085019a422c06186fb09aa07244d9899512b2083c79186831e150726029803710a2235c0e4895a90a31f0441680fb1c120bdc6f7482d9196083c46847c19d82379416b8f0a8df701c400481930ade024413586ef06a61bec07e8365034e21fc3c388d711b641bc75546fb91aa2c2c4da44d580b2014c03a80090bbe13544d9899511aa256447d820f011206e44bc8243136a0d4c0bf92cb0da604d4496867d0ca2272408c89c30c66391a26ac053006e)))) (q (q (ReplayFast.packedGroup 6 0x1aec042819b0b6600241e283cb01e6043c34586270a0e09ac5178a088ddb011401f82290cfa16542c486c70986072450b8a0d058e0c144f446c7915e231445e82c7060a22c233eca05098622da230c22705ee3c02114cafb044608ac789419b8b6e16d42d785850012235c46a88cb11c216542c488ef11ce1c4c18286d10d82236c47682c7070e0d6c34286e915f6223c114913e82830ce40cd8141113e238425682dd85ba237a21ec04311b90f361e6868487b337541138ddc85bb0ce444f833711960ccc46a832d11ae021435d807500120c441e283cb077e0b74345810f11c621441ec88cd011e07fc0de857d19750f66004826b0c4a184c37788e906a6236c163838706b61a143d9822b15f50b7644f82ab03ea0c441e283cb11da1c6c1b3857102e2233413582690c2601c4376888b111e1d0489f80c7071e025484588d082e3093c0ff807f0c36023c3168cec8283066c04286bb0d7a0cdc199832d06720f141e582dd0282256c4ac8967114e12b41ec826912aa0d8c4b1807f087a1a2c4b981710c3633f468682f71a7910f64ac80750012043c4b481bd0a4203ec2b588f5170241c21ecc3370282259c0cd88a7095a0b744b18071066e229c1998959065a256c0f980850d761af418883c507960efc047826b02e21a2c377862512d20d4c4b785210ad6257438f82af0cf905c6309862707b225ca0a0c14105ba066c04286bb0d7a0ccc1968311078a0f2c1df803f115e22b445b817100e222d404784a704d6184c363868b1186189c1ecc3670ae21304376843d11160f6440a84608d8f22b40f9869b11721bbc31285210ad60d4c45f88b10e3e0ab433ec38722d905c64568269115207fc57d82c711620d4c45a88a9259619f445f86191dfa089c763414185ba066c04286bb0d7a00242ef833706660cb419c8311078a0f2c1df834701e6043c08584ed0d1610f421b85c909824a8c987844d0c4e045409a826b0282023c3b98b09256220cc0b2817f0dbe1c4c0b88685123e1b1c44989d513760b1c4f646c793021b1c51448938882224a48fc9dd13820b1c4f9489399ee32641a4c22518b105c64b3897312c625b44ae844102e10d1e04286bb0d7a0cdc199832d06220f141df83470d160d244ad895912d20f3407d8c2886931a1444983cd0692275c07d8c31044a3092449c68500ea26cc45689bb112626f425682ab18ea309c29082f901f2051c47d8779037a1d0497143478d360d1c4ad8959151e0f361a482f7123e31821a4cc5105ae309a1a3c07509de11343428347087626a42e48c7518d231446138c6d0a0e0b5c27a89be868f1a1403a80090bbe100c8b092a90bb6169c2d285050db20d4c0c883470692272c08c893085bb066c04286bb066e0ccc19682dd07ce13b454c89cd12be27ec1e69361135208946294a999532011402088a695330f344d48a8f990e1a0463f49a99126469c48f82d712b608946184893936625649b082f7044a31821e6d2c918c90b762ef83ff0336021435d833706660cb416e83cd112621dc4ad88a700821bec9b0892905ae247c613492998f2102c63d491f85ae0bdc61b4893936625644fd888191261bec43f892918dd21fe1128c67081631a243bc9fb11261bec16b8c311057089461346fb98ae2bf462a43cd810a1aec19b8333065a27344af89b713f60f344f482c70d0b21fc62943cd866626dc19b895f010a1aec35e83c507960efc1a983cd0d161bbc503826b10550f3603a90bc85bb177c1ff81f30336021435d86bd00120cdc199832d06720c441e283cb077e03cc087810b0d16290c54789fb0d0a27344db8a05142622cc38d84ad05560b744f48351035205fc13481350a1a0f3216ec88105b91a164fd80750bb60024085810f01e6177c1ff852511261bec48f81bb00e21a1436f8347116227b425690d8868f0d1c1a28877044a313a342c0750bb600249548ef30b4204e423b86db189a1a14623491f835209a448f855b0dbd1bee004810b0bbe0ffc1a8835302ca06a40bf81850d8209a409a85811352143423b86fa951f07cc4ad895912ce257c4b988a70a4a12a438d8367008205243ba87770f9a20ec755856712ba484c4b64a438012043c08580f30bbe0ffc03a84a50b92141c09c83cd04d609a422681a906a23ec42af8f1b08ee16041a489fb12ce257c1f6896a93f700fc02288b286933134622834918710f362ef83ff079a290c4db928f13f5290e2ef83ff145e27344bf8a09116607fc08e803f187528be292804502921dd43e689fb10ba07fc1b182e293f7011462b8c69044a1bfa1e6c5df07fe290a0cdc0850d761af400485df066e0ccc1968339078a0f2c1df819b021e042c276868b257e0ffc4fd8a2f0b9213142838627027209ac1e68a4392b2257c43a86fb106d0f362ef83ff0c4e09ac48f8a8f148627444e6897b13be072430c83cc951f177c1ff89b712f226e494789c3008a186464a4a438bbe0ffc54786df06a247ec0bf8a42951f11342ef83ff00ea157c8fd81811487038423b8581012a1bec4bf8a13126a0d8c152871b0f8528be95f80e9035202241a8891f0dbe3bcc36d49fb8012042c46b88d5119600242ef83ff11ba224c4fd82c701d2236c0d48350943b169436c48939126245c43f49fb91da131447488df0c4e18542f98fe31efa0bdc79e419f86ca067a4f7c5210a4a) (ReplayFast.packedGroup 6 0x2ede44285d8976712dc57e404d809a058254cc4a915312ec605783b8845f17c4117935e96bb43c402185f316b92eb619a823690c312ac430458b8b160e4c352870722b61ad25d4c57506da06925d3c3910b2e074a5c9c041062e14940a348938482224c6dc4b778c4e4a7c3154b6d896e1494020831d01ee43425add27721e62a125a0c1f10aea47741e74b3b8a3a0f6c4214b398c061c92216c42d07cd2cde18f86b6965717b435f4b0d8d72176a585c6a30e0d2c2666d8cd504be3a0a57ec09b05420322400c51f24591a5e16886b109a61a5a366c3390a764182209c6cd1002104a57dc39f03d52bd62d681e695bf44e41be808c955f1abc38346618962198254cc58f26392a3e2c9812325112a1625c935c948728d4773825f19cd28d612d82591a45197618e865c945f03ec506411b8236051a506c4b7063a2f3a48fc22b22ee444246dc5370976176a469c20f132910f64fd843d113d224e17c8dec8927124c34248899066460c6254887855a0a944c64877934628dc3198a3c90a30024469483389260bfc643482d93aa083c4d147c1905a235a3bcc89b0f2e4a12391c64505211c4e1e583bf21160a4404a862f24091bfe02984c300b11bf62ef866b0c1d1bb6470804514091b1e468803f11551aee79f822b1d91171646b81c9007e130c45745b78502265a2dac9df23b622ba1a9c5df0cd6194a19bc5df0cd6193a196c8a700a6259c465895b001204d449280b70232027460542dd86a20d4c36b81650d82347c4b6419b85ee050672684f51ca1021603a8009066e0cb419c83c5077e1af40a0819b0dfa0b744ad88cb010a10ec2ed859d0b56168c4b68135124a11dc4b586af1cb239c434384c912ba25a41a9868b0db110ee25f84bb079b229c182c04112bd021619b833905ba232c0cd8141010a1af403a832d079a176c25284bf060a12ec292895e879b232c4ad80090b56168c09a847712d61abc625430585ba0cdc453833312b20ce44658141010a0c441e283cb097a25bc15782e304d609a431380710d16434407d896885c7258c4b788a7011e2554315807f0c32301216ec19b0dfa050404286bb0d7a01d4004833706660cb419c8311078a0f2c1df8305087612942e484bf097612f416e89fb05c616d42d881350b6e0f34087810b0d16189c283826b22e6023c0f492b102fe1b6444345b793f61a1445789cd13be0aac29285f318ba07fc16b897b21a201c413445b58d0a0454249850f139a277c1f585f30dfe16ce16b8c5c85c712fc25d89fb0d0a0f9425e85c90012177c9518139068e16c416b82d508ee07ac059849313b2277c4cb851b0c660b8a249c2f905ea31d221dc0750012176c2d585a3026a10ec46b88c911ca048c236443b80ea176c2d185ab08ee11b42d8803f039222bc21d849301cd16c62d88c4888db11b49b085b19876089461e446d845211b471985af84563912236c22308c10c1603a80091366235418285db0b56168c09a8a85137e1abc7248e3d0b8a312a182c4bf097612f44fd89b708da270a0cdc141010a1aec35e833706660cb419c8311077e066c2d784bf097612f416e830513f626dc4e1846d136516be03a80090bb642642d585a311de279c09a847714b216bc21d80c3142e011434282f7189516be2d5895307960efc24884930522039c4d888c5041e026c01f8c0e860b0efc1888339065a0ccc19b86bd0d7602140a0819b0b9212fc25d84bd05ba27ec18287ed0e2e285c53489e708db17cc9b043058d7602141df831106720cb419983370d7a05040cd84bf09760b744fd868507ca0d1c16a8305142e279c43f9360868f318462886fb05ee273216ec141097e129419c82dc860b0efc2e487170c5e05048e784bb07ca12f425f80850d760cb418889fb060a0b8c07983cd10ee2732182c14109761af428d8525222a2822171c9fb02921dd43bc87cd10ce0b8c18289cd0e46277a182c9fb26c221fc11288b313362ddc1c7816a833701d44ad88cb12b225d40f990990b52473c38b84bf097611fc25e8957114e257c4b783e5071e0a8429280410df61c7c9b0892905ae0b5496b4141810a1aec35e80750bbe0cdc199832d06720c441df81410b0a16bc2d885db03360d1c4ac89670b2a163c2c4897512d625b438983050da21b044ae869b12e60d6c2e686e90a0e045444491610eee13bc0798144868f1af403a81410b0a176c2db85b50b5e177c199832d06220efc1a389b3137616542c78589139226fc4e08713060a1b4436089b5138e0e1c1b086e90a0e223c1ff913f09860aac4564347877e0c4419c832d06660cdc35d80850282066c35e80750b0a176c1e286ed08da16541a3446d8d0a00244ea82c7079a27b40858351030a05fc51a858d12790d1e35d8085065a0cdc0a086bd00ea16142ed83bf06220ce4199819b0dda1a142d985b1078a0f2c2c4883309861b1c1a3844d055603cc868814900e21de4134874101920254236809f21161f0462c48338282163c19683370d761af403a85850bb60efc1888339066602140cd86ed0012177c1e283cb07fe20cc42883cd021e13b452148518a0e2762419c5df07fe1aec042832d066e050435e80750b0a176c1df831106720ccc0cd86ed0d0a13141f28833079a27344ef86fb0be62caa419c6bd00ea05042c285db098a177c1ff83bf06220ce41968333066e)) (q (ReplayFast.packedGroup 6 0x248c47e891317b612a428e863717a50a8e0f882a31492284c51d8a29102a29ba301c6ef0d264b6c301930285b34b2c96d915d06ee1bbc3498333057a0f4402d89a107421fbc48882d913a6259635f85cf12c9273e2f189cf04d1274e8ae92cb06ee1bbc349833325b60af41e8805b13420e8430985fd0c0a178c1348905139f258c4b3896912be25d4038881493431bbc36d89090e1e251435c85fd0cde34524cec3ab073a1b6a16cc6ef0d264b6c16c866722ba4b2c1bb8333057a0f4438789110d7e173c3f789658b8e24ea4a8cc1f0d06304216cc6ef0d26457419992cb06ee25442ef800901ea0ffc04681e1026a143416c432d90fe1bea16cc009026a087402b832d05b1254696592db22ba1bbc3498333057a016c2f185fd128b19ec4a0c5d50d7d24ee226855e926f12dc25c84ad16cd24862d0839f030e07a248ac38f07262d22484c6df0b3e1b6a482c1ef03ea29ea479c39b061122866528681193506566018195189d20ae2c78b408fcb361c0028d9a87b320ac5b083d88e43026c6d646e5837e13c423b812311ad084e2b686e480b7457496583770dde1a4c19983d7122a016c1098721057a189a390c33307a20e843f786bf0b9e2b1a109c6df0db6167c109855e8af70af433d45618b324a2c38243c98b322a6a02dc6ef22ba1a4c19992cb07aa0ddc30986c10d724b6c15e86050c060f4413483c907420e7c54e839d0fde4a84079805b0ac2166c283405b81e615ec00584f10276016a2bdc94112a224ec49b851d07b636ea02dc05b133a258450c89cf0d5e083c0918e4880b7164c0f780f300b6292c5388b471455016e28b859303de03cc03882a30af62684484896513a6040c04488a1041e048c02d8c3c8af71c6c25785710fca22143724561928a288452b8a411416296c0f7859912090f268ae92cb06ee4b6c15e86ef0d260ccc134807107a20e14301866f0cce1ae41ea86130d821b7c36d87210b3e0f2488a9247121a4a842b0857b01e6285447989451442295c5208a3303de165c482c71b153523ce50a8517124223cc0f7890492430a8c4fe89e512a20d7c0b38a8e922b457496583770dde1a4c199862712231bbc15e910907a21b7c36d870f0e22155c48685d50cde1afa486cb0d0cf524164888921122a2414486871b0ada1b942c784a923b9370602181c49b7f197443f8c6e9b7b13e417f89d8865b11dc196843d187e1a0c6254dbb8ada137c84f86e49a2b34542ed4db99e72078c7e64db79cca39ac2358d52968312a45a04d5789fa34a63418f5c9a470dbc1744d1580ea178a633c045028b2ccc645822518cd024e0498527219a05121fbc40d07ed32a6654825f1ac1344e1f2853120f933e6226903d20fa0f9425d9326820f0cc40834cf78052103423491c096bf17cc5af4c49806a312267ac1a90115315603391e31fe2457a624cf2d1fe22a9a42dc2f704311d1e03391a0841711c48f182870f56216c31c40478026089c207802909ee2adc87c87f505f60bbc3a3879b107e011c882820b0bf20a9c840836325850f8e2428479264e41f2011c0130045064e3a687eb010e0f8c0c9929496d30ea49264b61844608ac6f44ae79b7a2b9c6e24aed87da02746cc483787da20da573c4f51b81180671086891bf114862908b61209903f607e860095c72bb4571856d0ade2b9a571caed15c615d45b44aed8ad615c42b98aec98870d3436d4c41815a494a50ac90505462852450c043008a2282618c719211d2d1e38c8a9a968707fc32e43cd81ee03e44de432d827a0f341964b3b858208e2120c2411b75281e1868a17140e26dc4e688dd141203ec08e86af1b89205625487190b2a205232ecb330df610442068ee48a43148432e4b3398aa3b6c1138ec0905730c44158c2496030f6c2b5819895472fd4601822517ed2a6e257856b16752a5e38c9196950f14742928a96867314ec19c86be8c7b18f438b47e7895e14742b58b3b05b61f9a40ac56b0a3a20f440a884894e72a6c5398a869537010c01f8aa29507016c5a38b3315362d0c5808a83008604646218c4908163102679cca30d7631ca651c223044a328a674cd2904b633a25e9c5910e320e4c3578bd3211d1c1e1cc870699cf0b2488f4ce58a5614b41f74c59889a0f9481b84bb18b1338e1128c4499c306a408541c5854e071266dc08d2472023a66bc40b216224620ccc5210331335625d84c3016d2c4e2a48b12998b11f42264cc1829604d265dc405047905e60f881ef02f129f62ef807508024a8c91285da8f6b12fc53e42318bea148c59b87b504612e263448c86803f1a04643401b9802005e3408c08802b448c5c49128801f003c00f801b002a2fba007c0171856003c6604017802e00445fd4cb995de364a64ac5d51df531de1ad82c70cfe1f641a54c69862e04740a24c65854e15d40e24c63873a47d254ec36f1539316e38d84a720f5316693c8559089d315e1de83c7051d31361eb902a8d7b1af4272917c94fb02c453e4aa78502475254fc40f153e44123a5caa7008d01263a58048988b428c1054c3b844a0bdc8518bcc987311741308aa0985b062c57d818e9843103411190c0981708945e64bd5a39a04325e8c52f02192f3e06a80b69793100c951909895eb0eb457a4b0b8b222c2a557c591155d1e1607c856f0f0a068a0e2d0ff00f607125e3c08f0375) (q (ReplayFast.packedGroup 6 0x13dc7bc42cb82423c6408180090d820c3408a8789026e0cac47983090db61b841c282cb02ca01ac2b08167001204dc28a8f650f12045476a8f190a8e0b4c383889b0f2e074c13f871511f2321c9ab935485a7002409b87891e3226c4491828104fe4d547c487d11b0a053c2418dc685970024186813706560c241de838511e604542a38e9d0c3e073c0c489ff0f2207843ec89c906b60d2a090c10300120b4c165838d06aa0cf42a386c1061a0e4c4f389d713b20484372870711361e5c2eb92850d0e13dc26489dd0a2a3fcc79545158bbe1452343cff31e71175e2a386c1061a279c1cc89d907261b94090833d03de01d42ef816500d607043448f391df236a47fa8ffb1fbe09d413b8657072e123c24b89b30abe0dbc98489dd02d223f21c6c009071910fe360843f0aba293c2b1855089bf0544735445b82460d144f842cb80120b2c1c6c2eb02761a2422d42cb8dc214fc36d86e300120b4c08186c10d124b2477c805b1fba096c2eb8eb7071a06247e684df20fa3e7422a873d05962a822ebc345139627fc1868399022a1e242eb4515880214e427f44df8032008400e84df035241f470444dfa0fa34721c6c6e10aba1a2475b42d38206151c00486c1071a0b4c36d84df0276279c4ec8707112e1cfc4e586870dca041c4d9868b13c2146491644df85a61b6c08180090d820c3408a8789026e0cac184868b070a0ef41e084df0a2a175e1a2856193fe2664140827f0ac1145676583450dde3d14135825b12f9137e2a3861f039e296453687930a3220c448842d380120d5419e838d0206151c0f786c1061a279c4ec871907321c1c44d889d0f2e0e4c09086e5020e26cc26f92851fe602547658e8d05a60b541a7913f053609e4147899689bf0e34186810313b21b9408389b3258e040c18689d90242279c1cc854703de1b040358ff51ff609dc3448ef9072f0b4c16a8a968727151c18689e70e0e226c3cb83991c92187c0e98165012a09fc1c98996871b040c00482eb02760e3452c81230de10e362a386c10e0e225c39f83971c920e3417686870db627c434589f90a321aca1cbc1190246239408382c9137d0e3619e85470e0e226c3cb88970eee227438c839103de392471e861f03a60bb40b2806b012a09fc016838d0726265416b82d5112644fc27682511cbe47cc1234393873a315c1a8438d86de041c1a883bf073a0ba44d388d101e6212a081c6c11286254c081893f071a0c3449783930d5e2abc44b8777072e145426f88c908ee146c18b8c69028e392471e80f304460b5c492892d065e348a26fc953020624fc1c683970a2a250c360830d125e0e4c557889d0d5e1c6429a8107125a0c4c2eb82f509be3b2c5dc8f2b05aa13fc89f86d90fde0a6c12883752301175e186892f06262e947248e3d05aa44fc13b8251043e24ac4938925066a318a26fc943061a137a28ac943061a24bc3578e5908ee232429a84851eca137e27b84de890b3c6403a85df2546100c2ed8151090a3dba1cbc9430d82254c1c6830d125e0e4c557889d0d5e040c49f871900121b6c499839708ee2324083892d06b60c4c1638bcb1e323b5489f829b04a2087c49389250c4a2eb4025894b055e229227fc0750bbe4a8c9ad8402872f0024499830d125e3964163869112590e36081893f12a6250c2c880090bbe1b0408a8789027604dc495832b072e23cc36d89330d16253435185191616225c41884ff0d123c6414082431f12249c10dc6250ca1040e4a989430012040c1c686e1128e132426f821b0619137e4a18009027624bc3578f7908b73ce417a8e708207254c4a186c10db643ac04288f3125e0e4c5578895112e22143bb88f3125e253c28a84d30d360dbc2ec82e911e203cc0818c6911910e3600489430a2a254c38c85910d821b54499838d13a625343518b0b112a225c44d905910521cfc400892d08b6175c464445b89a6152c079810311e207c41af856f0e86069c26f845b1271274e4a980090daa24cc4a1808513ca1abc4e9892e93cb1a3449680090daa24cc4a189e5027624bc1638e591ef211dc27b88c91eca27f619c84270d99279600486d5126602144e9c30d06121e241de83c112561bbc1358243124d26861ed811292cb1a2c08849118d1213fa0c2c18517b1187e2a383990c3d186e30c861b14cd242e4b78a0f131a2d0c4e1487790ee477c31b863514d1220624185da902b11743648aa3008622a2273c4e702de059c4a346038d123d52199ca291302319448342d98e3e1c7453242a3a0fa044c5ed8573095e0f6c4c38dc11171044e32e81130456088c78e4113865a322a02dc6c10c261bbc8ae869306664b2c1bb805b25b60af41e88385133a26841d087ef073e2a74151859d097a0b6491385e305d209a483e807500e224342ed88db0c5e199c29d852d25e208e408680590802022408989cd12be282446e8213823a11b2089c8150c0622541098969150628fc4eb88e314e6044a40ac97513ce10f444046038e1208fc2c88942842722144088213109228a216cc5fd0c7d0a8e8ae92cb25b60af437786930666016c1bb83d113420e843f78911054617f44b242a3a5b6457496582bd0dde1a4c199805b06ee0f444d08a9d073e180c16c84c507ce0e843f7899d0c26178c174865704d201d4079807101122434571859b0546240c48788f91216) (ReplayFast.packedGroup 6 0x1ac434a8943061a276408c88e50d62041c34941698d6205a407d89f11286013400482890da209e418182ed031221a448943038d621a5213cc30d13b227c44a18009058e26fc17681891226059c13c42ed86f243141744289861a27644f889430012293c0c8810302e609e671582f71c6105a64a180fb13e20e2c0f7804d0bbe0efc1e583c506220214529827911ca05a44df8327065e276423b896b054a0a241af835d06c2244c4c48a5504d2022431280530c1a11b2152c29f055a269c3918a508513149c38e913f08e621f401b828908d905a618682d1010a03ec4f8804d02d2276213cc08501f627c4026832b066227644df8169858e040c08fc6d10d29040e4f889430012293c0c881731d3a38b417f8e8681f7040c4a1804d07421b5c52781690b1a1b4c52a85670d82047c5298085060e276423b839111ca09e44df8367062603ea13cc00906de078499e411f8206250c02683a10dae293c0b4858d0da629542b386c1061a276423b83910632239408f80fb06b20d9c1b689bf03c2244a07dc71b03de1ba4441888f0f1e44fc0e8829b012a09e407d411f8e3607bc1988335137e25ac1b386e91106223c3c7913f03a20a7c1528095134e07b44c44103928601341d086d7149e05a43698a550ace1b0418689d90722040c08f854e82d305940b4835106e6244a08fc3910b1a159c36081cf0f221e4c44287d30dd20ecc340830282071b5c52783a10da61b041c886891c860bb42c68a550ace040c4df836f06a20594344854e8207295438d81ef05a20d9c34a86e9010a220c447878f227e074c14d8277012a03ee1e88c57134d013608f86830099028e4d886a3135901e618689d71366002437288d7021e03ec573404d823e013403c80a3001204dc09d832b11e60c241de83c10db613d43778f7504d63b3c12d86a91325028e27a84fd1ca101e6026811f020601e418680a30436054c4fe86e505971a04728421b8d461a9c4f3415394da1abc4f040a39c9a13e47ae407980121e2409d8137065623cc18486db0dc20ef41e0853f0a2a3b3403c86ef1ec209ac12d897680f33c3403a85df050209fc7b18d790cae125c2418463091e176c7ad814f02a601bc2248df1267631ea026c11f020600242ef804d00f21e2409d8137134e0cac47986db0dc227c428a8f0d04860a044c4821b1ec501e652c80750012177c18689d90d4a028c5298401080601e4042853716721c9446d86d90d1645cc528842709221a3451f829320c226fc4d388e5021e18cc08c80fb1b85028e72682ff1e1901e62ef84010a6e13fa026c10314b2047c03a80090bbe013403c80a30f1204ec09b89a7065623cc36d86e113e215642ed8243131218943288a51089a18cc23e881d1e2d028e18680a313b10486079868b0d1e041452a89bf12260c4c1b387cf0bb1028e3558a5880f301e418689d90d4a294c299853b0a6e239450483e70232392c20586b91ca501e600480a2809b296408f8009009a01e4051c1370143053c039c5350a76152c34c404d8242013452c811f0206151c36089a70146028403940a38732359c140823f11361e5c0e9811505fe0c3a039c103023e01344d383eb00ea002405180a5013628c489288bb053212fc2ed859d0dc20d542ef865114b20c344ec86a514a6021459c82ca809b013404a810314b20e6408f85470d8201ac94287910f2a1e5c3ec874111361c24317838d0f120c344ec86a514a601cc148839d133a27c4346834b06b626fa039c2b505620adc45d898914a201cc840438d820629642a386c1012a4a143c8883500ea02f405a84bf0bb616745278a1f0aca110c2a8404d809a01d40048121017a02d423184bf224a176c01a80330b3a38fc1aa86e08243296408f878900f30c3435589d8809b047c52c810300ea04842ed804d1462125c2ce86d90dc20dd403c80b5134e0e341c98a510dde45e21c9c6330d023dda1c6c3cb05760b0c15f88f3131229444b589d90c6608041078ec880f30254058839d11760d44361829102ca262415b928500f229443ca87412101013608f8a590206177c23180bd016e1e2418689d90d4a294c04282cb009a2ce4472923714a204643188e56859728241f28a1f07ba392c7858dbd1e9d048652c85df19aa28240908463016e13141f28a1f246e29441ee86311ea9048666a8a09000228c41fc84bf0ffe0f9450f80b5208e0f7413a87891c9645a4785411f8206151c03a80090d82048478c8ed5059604ec72c8477071a047c09182ef11ca296438388970e7e0e4c2428f65087e01ac0e08d850ac2187c7b781510bb61b542eb91248dab177c2318469016e3e24343c4c50c9d187e30f92192249187e76a85d780420f947ab45619e323b5403a840519aa43742ed802102a23d5c62c8f6e887f048478c8103071a0024165813b1cb2048c177847711ca151c3608a590e0e225c39f8393090a3d9444d8797112a20d474e92851ef2158451f843f1ede13346bf456185960484004813b1cb211dc081838d024623942a386c114b21c1c44d8797250a025478c827f134e422c17788970e7e0e4c0af82930c5e3a7417d81ef020e04144df818912260d94884829b152d0e4e2ef85130a6a14e429d840107ce28245298f651eae102c35a438d82420024165813b1cb2040c2ef89d90dca3de427b8f65080214e424242d39eca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7360b4811b00f201340e683ab05260a3c32682b3056a38f47248d5302ce39cc112892512ce027445341cd839a05a408d85df00f24a8c2ea80fb00120c3472c8e3d1cca39246a9830f00ce265c4cc892b135a0e4418c82c7068a164c28c8715132a38c40e781890f263abc3bb814711a10c3e724827f1aa50c0e05a84bf0179074e3298716839b03ec0e681690236133c73841cd809a1b5c1d086d3023601e425280fb0012251c52f8a6103de164c38e8519144615c42e1883b0e8a1cfc91689c106de0d440b2818b039e0734176839507220254193908b132d05a6026800902d1065e0218aa2826f146428b8a10823701340048169061a177c03c92a301f601340618141125e04dc08d84f5032e27540e980b7017a13140688b77148609b44bd41d39a9609fc04e8997115e0eac8534197861a473c25f8997016a09fc6a5411b81860c34730811b139a0fb44ea91cf097e265c05a827f1a9d046e4978cd5098612ec08d8d4e826f177c03c92a301f636f46ab411b915e02744ea407981f600242ef8137027601e40cb8401023614ec061815102821a7c4f041518bbe100406186f90c4214d41f3853b09ee3de47ce82f5139a103464f869902b2152a061c0c303a63cac27b8f388237177c0cb8401001204dc09d80fb009a01d42ed90990b3e1c44386844f059602f40a880c30236074e27c84fd1e49046e08d8db882a301d402690990bb61c4438682cb017a167c22780090bbe065c2008137027603ec0e984df02a236e427b8fae83a7002402680752132177c0cb8401026e04ec07d8141125e074c4ea414185ee0bfc0a041d380ea013484c85db0e221c3416580bd0b3e113c00485df032e100409b813b01f6497417b89cd132e0d7c1f680a51b7a364a0cbc079001204dc09d80fb009a01d42ef85391792176c84c859f0e221c3422782cb017a065c49789d5132e0294994835f033636f427e8d92833705446d141978126048c49e925d05ea0be4960811b89ee3caa049c0c303361be203cc04d00ea177c08d80790802108c5e4407986aa013409b811b0bda03ec13c80090276177c03c86110c160b040cb81d30a32024a0e9c19706aa046c2ef80790c16013409b80fb04f2002409d830303a6030a181c13701f609e4004813b028239620e9c2f71cca05b48e78643135a0a0473c4093843a1a9c18c8e591c9238f473286b505e200d4438878f0126232446e859307da074c181806704fe1cba049c6b510f61dec4388093028e0b5c01b830f046e0cbc4964197826e235c1aa89e1064a03ec28d892f0b2601e44e6811b0bbe184430582c1009a09e4004813b01860d7c2e3838b13aa473c32189970e2e12841ca83bf012a08dc0e98037032e1e4a1c5c3ed244639821afc0750bb642641af407986aa013403a80790da2167c2ed85310d2501e607d813704f2013408d800902760d5422780c300ea177c37c814105ee24bc4ee838b2132473c2d491b70c86126c29884330c1a02d403c832f071b0afc11b438b818601d449789d506be176c298842d0866275c03c84c905a238e47338e611cba311c220802118410d7e4ea892f0e221c341658997017a02941408d5086ab013409b811b01f609e4004813b00ea177c35c8bc90bb6167c22780c309be1a0c0a042cb85220a4c15a80b6823703ec09b811b010a09e4004813b0bbe1c9435f84010a66030c1f3923d04760a24165895f122e30fa165c23b0512256c465895f11120bdc2c0840d1cbd046e07d813704f2002409d82cb023608ec4ad892512e20e4428c86a70632312c7248e3d168a0c3e2c9878f105e074c280806704fe1c5208dc13701f609e4004813b15a204dc004813b01f609e408d86f88607074c936809d11a2473c470411b806e0b2c09b80fb04f2002409d804d061e0d540a082f7125e235c4f0895b0b26146c192811b009e43f4181435580ea177c2128bc8861f04dc165830f01f609e4004813b009a177c200805900aa0afc11c832f02820bdc49788d713c227344d982d710a617bc4ef930d0c8a190c4cb80bd13aa0294545430f806e177c07d8279001204ec0268e3d1c6a0bdc49788d713c2256c2c9851b064a046c3b9878f0606013c200910d1c710c0e49788af24da265c1d591cf056602dc14742cb826e03ec13c80090276013410e828900a6016416583031c7a38d471d82f713c217c44ef82c324a2190c3228997017a09fc6a44303801204ec13c8289006e08941108e731ca60bdc49788d713c2146c2a0811a8597002409b813b01f6013403a85df05962f2406142cb884a030a144c5b105960a2213cc6e508ee232209bc00904f20cac09b830c8597088c2d742898b6238cc1138e3a84f30e9c02640fb809a002407d81698276201c09b41678bbe184426092208243041c13f82830d75041e083822704563562083cd5f044635ba081c1070206359a083c27f05063c5a081c2811b0503ee07d89f1061a276416686c101f6041c529804d02061b4409082cb1cb104864f88a5506c20c344ec89430232239429d83af01e605a40908a3f0d3615b475786e9122622340b38f9282d3250c18689d9023223944f8800905ea0be4163845b1d1a26fc757818882070c344ec89f1128600245278191020609e41444107861a276407d89f1128601340048169020e1b445278191020609e60b99232820f) (ReplayFast.packedGroup 6 0x2304513808f0c5607ee03f8619148606b669e84f51a5d057e2ef84bf214e194a028c5d50d7e0c242ef80510be217bc0af86a7035a0bf411d823902960acc0c6865303f6499a0d6c5df0976194c14781ed05662554047862b114e258c03f86191a79057e4ad81ad13990146184862f094a0144457927710ca1cfc0af831f064626cc4ad823b0472052c0c6415f8a321ada028c51906321a9c6d78f410d6a09fc43c886724ee198c455829b051d012e16c8009009a0ee409c862f13b2294c528831902be25ac11d82390572052c028804b05360acc4c4818d141222ec4d389bf0bde07d493b838f06c640520afc31914a218bc25285df0be20ab4331815f0ca6269c25d84bf041e282445d82b580862d7a0afc863110a21b4026925f075a0a3c0f682b5131222ec0af89f104e70e1c139415f809a1b04369817f14aa244c30b83ce80f3175435f8079009a0eb418485c9248e18bc25281bf012a120c14c823907a20d6417d827524e602b40af835513b2294c4b58a5111760c6415285f1084607d4179435585b20d5421389e114ca230435683a685e7415c5ad82f3045110fe3a0881b10ce031c23a84590bfd0e9e51c83a7089a289c21f8f191e663a340358441068a1cca21fc1f5055a0c5411282271daa2a14216c2f12585109e252843f085a27542138a36887f0c8c45788bf0d4e17c41568be11e8242ec7c0442d889a10b44e88427144910b60fa858f0a3217242528075069a157c4ee8a5d084f1a9c211c5f1074f3d04780838b84462d6a1aac2d9094a1b044b8896712de229c28c858f03ea258c1d38973069a1b444b6434d868615948ab415f812a175435f85df254601340ea833f02be024c4ad415f8baa0a241c586ff02be1be404981ab15be274427a88af11fa01f4668433f94a625ac52888bb051217c401b8b5a85f7120c2ef80b9098a194a14cc483053101e62e4804d248e0eb42ef92a30baa04540f383b9090601e435f823307a20a6614580d7017108ce0268165075a0c2436083c706b20d3411c823313b227c4529896b06320e1c38e82a505320bfc17c834b176a455214cc27925923c6213cc2f51daa08947c04233822a030c0e6907505a60bd44f089cb12b61c7428c8323067e089410f86b51746424a0e6c1151b7a13f40a08ee31f6608944ad40798906025402685c9022a079c184862f0bbe4a8c36085ed0cd60d4c056828b07a2046c5e286f3030205a40618079028213f427d89df115e2754157886082d3294445d8a5524ee244c5db8862823719ac2ef90f70c1610c411b40798bbe4a8c08a80c306b2442433585ed02ca18bc02686c1178a1bcc0c080790862189c04686cd04da0e0c3478ae302361ba4441888b0fae219c0b489df24ee22ba0b4c11d05ea0bec1a588d88237278c08e88ec80f30d642f685df0c1e08dc01b8055075e03cc173807901f6299c5ad88c281f717642ba84ea80f323fc47d88fd0ad20b1c7b2404d8bbe013407d80790baa4a8c08d8169039a021418686bf0df209e436683af006e0d54218860f009608cc14c83ab239e0f7214cc0f3094a1b0418182990e1e0f441ac86f305ce189c34d8105011a09b421188a5129e23c46328926884707bc2c9812313be27344e889e30a2e0e9a1eec2b3046e2f3c14743b385660a421d3c5710e3e18548ee86ea87430e84495809f11490e86052809d11550e2e7208e37044a398a1afc95f106e259a187c085061d0d562628085039e441c59d430f8c0a2cea14cc30f125624d4452894b053224f431a83ed013e365a14cc2a1094a002436082991272113c36886d7129e24cc2b8861506c21bac445874110ce03241418660861f12940f785930246265c4ef89cd115e1c7c28b809b17661d643a08817107a0c3c4ea829913a2113c2b886d113c50c3e31a8a98845f08946b141cf898a130402b41cd861e07340b4811b0bbe01e495185d501f601341868279039e0cd4830803700a2012c1178123139a22bc1aa84bd15da27521aac9cd13c2177c30589df047217bc1598f411b5e09fc4cb422f826e177c497894d126a0c64117860b129617bc1c58f40845f129425e8b3b127a17b41f690b4839f0c340b381cf06aa00dc1af892f129a0c6428c83a11256083c14f822f1e82252c2fa84c112690e8618c83ab05260a3c322829b129617c4117838b85ea3e021afc03702ce048c4f0851906be0e2c4cb83ab05260a3c8e7862f0c8a0ad44ea89df115e17c404e8b5a87170c8c01b85c904ea0a7c1c5835907261c5c1e0925113be17c4117827f1b5d0e4e2ef870f07a219b406f86530976015a1c5c29f072a0c8c38e81ef094a1ca489f874110fa2bf49af88af098a277a1afc1ef0b920efc1e583c50662422c38b89b306be265a1aac30d039e059c2ea85c920c20efc1e583c50662422c38b835503de048c4cb89e113660d7e1ca835f12f607fc765827f1ac90d7e252826b0c2619a431389df0da61b741ad89ca86ab24bc4958493041e3b2c1158f40861f07340b485df00f24a8c2ea85c901f6013466a830307561c5c241828b0c8a0c3405b860b04f20354068906104760f945bb83c504d6073c1aa8123126a24f4187892686ab27544e6897b061f0fb451a865c839f256c0918924839b05a408d80790b9201342ef81cd19aa0c0c1d587170906191405b860b01aa39cc144823b05f9)) (q (ReplayFast.packedGroup 6 0x12f405c84c107ca11342ef92a3155a0af433882c10ce6084c0e7834b04c225fc5018a05013e266a130c0430226197443f8aa319e6324c6508c6f1932098422e933486b717d432e835584b632821a5c96b12aa259c0b8895e867f0ddc34a4333856e0a42017c04d075a17249238169005d0b9e03f861903f10536004814d02720c9c08742df9412010c4b542b582fe1b7a139c33504a7015411d41ad931a18544c84169898a0cca017c02f010a0f142e4804d248e177c9518169097a130493986690b06113404783e50172084c0d68989143e28c44d3809f80fe027c3648cb2835b06b44bf898f130a25dc42e809f0d3e36620d6c3e5089a177c52181ad14060fb450d41ad80fe1b240d64213917622a445b88b302e30fb45214169805e021418883c50796172402692470c5e177c95184a5001205a4377826b02e222ec45f88c11152146415480bb0be2229c1948335115e04e444f81cd823a024a0b8c02f078a0f2c0b486ef04d61b4402683c3010a0b6418885c9248e18bc2ea85df02e217b487b860b06520cd41978429056a499c079821314a227c44c489d9039a26fa109c5190d6e21e443d88670ef649dc4ef8c6911d105c601783c5079609ac00480850b920134923862f075a177c951817104260c9c198832f02721bfc1dc80950235084e360862f078a0f2c135817103ea021416c8311009a084c15a851904a609cc4ef89f7131a270c353835b070e0a9c966427382e20c4404282b50a3207d416c82af05be1a9c359887910fa219c2ff82e712f209cc4da42e7855e07d4173897d06b60e1c89f42e7839a18644f542df810a0b642e4800913ba256c19a823b1f6201540b284bb0356347c4e842b585b2278453289f9131e07344e2425383f6277c4fb898d13860b1c35381ff1da9084e1e283cb04d60214194832b0dfe084c532896f131a270c47481ff007e094a109c32b06520f141e5826b010a0c4431782b503f627144c781ff042507ee28c85f103f61ada15ac6ff010a25c44b688cb0a32161c17181f5010a0b6431784a50bbe0ad2109c32906561bfc0fa808505b218bc25285df042625c44b688cb0a32161c12982b58876194c4b3908b012a0d344b142538d3e3182109c21311d600fc8d38684842714642f88b3703f7481c93b417183ea021416c8311094a294c52889f113120abc1ae8171137e07344ec8329065625ac37f88e50be207fc01f8c5c839b0d7415781f5058e070c33f88670f9a17fc12d82de82e302145298311064e0cbc4ec896b070e17c482b4169805e02142e4804d248e18bc2ef92a300121a541938331065e04e437f81670772025401e811b13b20cfc4b588e5007e124a08dc0090272012c4b8895b11961a9c08e86f88097030c14481cd04f2278421189de807b002409c88bb115e229c109889e805f172402692470c5e0eb42ef92a300ea00243608309009617b43358333005e497c7d8848305320f4408d83590de6498c26386270c1210c491482e70d36157c082803d011a05a453b81fb02e222d445188b7117a22a4220808319d105c60b8927710c6221437385d90c2a241a0b8ca2512de26340b889c2805f1724026924700960eb43358333005e02041e886f306fa189c046826c81030ac415c835309761bf2017d0d702ca1724026924700960eb433583330d82023c129818102fe2f142e492470cd618ac1d683330612177c95184a500ea002414d83c705320ee409c82b503c20d2c0de8463239e4cc40798105058a087415181f500f20204521807f0d9234f46978cb319fa13d4017827f17810d2e2638431245203cc082834b054722bc45688b106b60a8a1a5c62b0bbe4a8c25281f5035601e4040807f069633a42208a4e810302044c4407993a228944f58079137102064c6898b1302261c38f856501010d2e5218ce908d632dc27a8cb084a71724026924700960eb41918252856b19ac2ef90f70c160acc25d835284a70244335862b02ca013419985ed0c5e177c95184a50d8205a40fd82530696241c45188f726ca0ad21a5d20b0bb224044459141117d094e0b2866b0bda18bc360829b076a0f44884811b07061a3c57186e911162234433878b06962ea4480825311510d2e48d927711450cce2ef84bf02be02b4329432380120f0c368818e83f718ac53388c3145207ec4c842b5948601fc0d642a3870e3aac16387cb0fae0d2a0d5c9d5146e27b44dd80798e3e01461c38c76809701341d683090b92491c2ea80090d7e01e492f83b902ca04e402584bd098a1304334866d1676015c1e8910902c606ac0c780f3011a1b441368383256e2b8c0288a53118228e4513891d14d604dc0fa858f18b5014602b85df2546129438e82b50a46014419182a3116901464b5896712c623d40288954856b282409b82b48647010c1518332856b2814500890312fe01462c787008097002402683ad061201e41dc813924be05942ea86bf0b92491c2ef92a3094a1b0416c804b02be01444ef8a65117e1a9c28c81f5056a473c0f68a37131a163c5128d1f0e0229740c0891a856b175435f8a650bbe194c4d584bb141e0ad44b7820f063f17d47a042b589760f942ea823b0472052c0c6926680a3057c2ea86bf061218bc2ef805113c2230418f8653135a12ec1798a11056a25c415c8238856b0abc107831505690c7e0f682f3931e) (q (ReplayFast.packedGroup 6 0x16442bb45af8db61b640c38921235e02e41e382908b2747d415c86db06fe0f4225dc3bd220112468d78e2e8877013401780a305e602142ea86c108761afc96d859304da16c423a849109761646677825b1a7512ee2ef92a304da11d42488a43094a16bc43b84bb0b6e175c5348a51117e283c51289df122a246c38c859103ea145c557857321cd175e30c8a2d0c66267a2dbcd3d19fa343417b85b68b5f0a4c2eb8095089a33a423488b7146e286c30c91da8923264c4c4898d12f61abc6a085af0c62175c4c24475892211d44c045b180ea14440dd86f306e61b6a2c9c5c90bbe023c046837d0a2209ac1e082b9056207a430784bb017114460c0817f0dc110ee02680a3010a4baa173c4bb00aa18ac047823b02c210f4173832085e702142ef85d50ca2193c24183a909760a3c159881285cf3174601854d1941058625d84bf00ae10ec46540a3805e177c951804d01460c2c0a981610ca2193c241847b075212ec25f828f03da0f9430582b300ae0b9c17e851114ca0bcc52942e7811e3c046528d391fa236bc5408fa082c300bc02685df01460c2c0a992a30d82164c17385b110ee0ea414882930d8603241e383cb244217fc226808f0c56058421585d91e0234e47e8854d1fc51766315808f0bb2196c45f8a25131a01fc36445d99e0a3d1469e8fc1044a17620b0c02f0b9201d40b0912906a238ba2ffc04d005e028c2c986c10b62131a2f7cfbd1e823c046528d390446176612c8c488b63177c18581530b260b9c9518463097616c42ebc0b3052516c62ef860b07ca054c2d88f411e463cac2058a17141e170e319899a8b630f940a985c30b623b84775840b0502266a2e1c5df0c16054c7c082811362269c4d689ab132e266c2c8831905e247b40fb45b18bbe182c1f2822505fa0cd411c82b9011e18ac2d78a4303fa3e8c12f8d1c8b5f264c4c6863312ed0b9e2ef92a31e123f0c7a3803505ce086c23184bb07ca182c7d38fe50042102c0fe822507ea44d410442e79e8e3c241d482930d86032404a92211fca0894453896f12aa0b9c4b1421b8172177c9518db51f863d1c13f89a308d611347eb41538436054c52945a99f123c247e18e290b3f0b5c9474593897e13d443b8593066a109a2c9c4c30bbe182c09b858f248904de2ef860b0b25028e2ef802f2546013405184c3097e182c1f2864f026e1bfc27a859d90ee0ab42c9c97512e225ac17e86a31fc913d61d4916a855b33cc15643b3801204e42ef860b12e2232c17e821b10ea39ca156c3571dfd04de2e48009055a0afc11d81390472035454940a38bbe00bc2e4804d0012028c15681390766015421884bb0c9e032409b81eb077e0f0411c43b38b92177c11d860b0976193c064813703d60efc1e082368437086c52c86a513b10ab61d2929081930ea41d940a38bbe00bc95184a50d821bfc05184bb0c9e11342c980c912ea229c4b7896b12ce258c2c882af0d4618c43818fc31fae2264235843e819300bc37f80a30976164c91080c914d2294445f88e90d460aac01f84f518c2089463a40c9805e1bfc05184bb0b26177c327840524420ab42f8859f09ea23bc064859d11c113d601f84f48b3f231445d867d0d4616763188fe48b27177c327922114da299446088eb12e228e401f863104a5028e37f802f0692028c2c7c51114ca17cc50845118be217d450740a3805e1bfc1a4843d2442329405180c991ca23bc35188ea81473174637821f0bbe4a8c649802f194a4d84252804d09ea299452988c113c213f41d2830901921c4c13f80a289eb329401784f5118a1a8c45d44f598de32949b084a5009a13d452889d9074a0c3418481150e26144413f89a689eb177c9518c9309ea326a1a4d22112ea25c4453896b11960bf44af86a300823292190cc99069231aa129cc5f194631ca09bc5df017212ec305825281930c8415580c90a221d745298777026e051a21dc43b05c50d6e022835a82e3239446e81711199146e4b888a71196258c4b685270a35160600486d10da6063a2b3c23b0c5611d42a8856107b2159c2b6c8f712f203dc4664567889a2c242a08ce90c32110451b456192de18644aa455199ba121469f895c88eb124423a88f68a9f367c6c684571965152e4c6897b11ee25f4454897913161c7c157838703e205bc63b45478c56022c004818f1612124467485410a9234bc12d8cea8a83288c4f98a5d0c3234fa248c54100f612422a0c8a300fe241a20dc41b04b2096c664451b83ea347a0d5c8b703ea06aa28ac96f12b625744ac871f0385140683e88b51166268445c44ffa0fa287c50489a1147d13ee20682231e4d13ae3448c9a856b060415a44c98c4e177c1f2860f00ae132450789cd1426266c30a820f1e7a31c41158ec68993189c08984c909d622fc4d589df0086083c6df44eb8be6185426fcfbb081a3282264ca671186278c4d785f30086083c637449188ea22d20cbc21d00ae177c3078485035a2cfc0cb88b4835b186c0d6448599fa33b41118c0488ef11044c544759202020c45443a784da0e9c51d445b91ea25cc4aa890106da116a239cce908d234ea22dc2a70c361742221c8a900822332213c2bf0f05108e2ef92a301ae0354068823704da0d2a1e1c0cb055e0a844d543b591ee15a452143a794aa26440b88a128707177c4bf8a0312061904509409f898a) (ReplayFast.packedGroup 6 0x14c40a6816503021a641938139012608c447287c1018508c62ef840303e608c40ceca53149e28c40ce8a1e846307cc061882d039a27844ee89d1033b1c7468f4093801204e4049414d878a01d40dc814d15e905b605183c5077e0134004816d0652067428891af09aa3ec20cec085065e1a64004832902720f14017804d00ea177c2d683b90bb61af429881bd0c16483c11d416d81460f141e5826b077e00bc0268075001205b419382e5027206e4288817f0b5a1c5c1dc85db2276144c0ce80939196256c4b58875012506762d683bf010a1c5c16c8311110e012c52988e513b227c44c481970d6e07cc1ae83872125012e00481390772025489d862f244206745d88053009600f20cec095227618bc2ef92210ca602b4029811b0079065e52985f114a105b6042922101460f141e5826b0bbe1a5434c819708060d2402c82a90b1e221c042831102da08c40ce86b714a2283c51b88e910f201142548803263d08c628c8523141105b62ef840314a62844475816d008a324a0cec19d140a26ec4c286ed03fe08c20cec3110d6e21e4433880307960efc255819d017618bc148899b134e2344022931e8553021418888cb12ce25544b8896f05fa12ac1548527060202ea1a4c02f009a01d429884350bb613b42d685d686030f2c1df862f0c6a0a444ab4197810a1a6491080a3078a0f2c135802f009a01d42ef85ab0bb649e428986bd24ca14c40de80590afa01c44858137119625544ac82fd12be229c1548041141a1bec16b8c80826f0164910843d0d0a13ac910835710fe0c02051c3c5079609ac042802f009a01d42ef80a3032e0c9c09b85ab0bb613d434c853100b218442be908301160d2421e84751545167647488cd0c2e23b22bec0af255913d60178075009a04dc2d585db032e0c9c05183c5079609ac04283bf0bbe1a5434c85810da614c40f480590c2202bc841808b08ea154400d843d03f715844b141378012065c193810b01460f141e5826b010a0c441df802f009a01d42ef8403026e46bc34a869909aa176c0f492790a6201643089083121613d436887170c5e194c056808f0ace084c1a58a2703f6287a27ac3cb010a177c308908308060efc92b82910b3913562d085ad0dc1116e0428311121e29245238575039510ee2be84d511c50bce2c08694826f01340428197064e0f2c1df830d03aa0a3c04f802f00ea0134042819705e6176c5a585df08060024193810b01460f2c32b86790d3249e491088770a62182402c8cf3026d0bce0ec830c832f028c04283c507960efc017804d0012177c09c833b032e16ac2d085ad0dc2054c1a881dd05ca0a3c925843a832f028c1e283cb04d600bc03a85db032e0bcc2988059012203a2179c00902720efc02681eb032e02b47d882f3005e028c04285df07960434349832302a6195c21dc6f90cf221dc9108fe51f123d1c7848b851c51065e02683bf00123ec417985df080604e40f5802f00ea176c04280a3078a0f2c135808b00a602e41488475032e14c4086907d086e43dc939815319a633346998c091a3a2af46924197878a0f2c135802f011611d42ef8403010a0134308834b2106495c191819685e700bc03a85db0d7a028c0048139077e01340f580af00a60f141e5826b0116025401780750bb602142ef86c105e6108c34987170a62190c308803d08ea065c22d896285e7028c042800902720efc02681eb015e014c1e283cb04d6022c0598fb10646054c23a8d0119a63334604813f0f81086e2f78fe481470f141e5826b009a00bc004832f0216028c048821a856f26fc4d981410185086e2ef808506520cbc1e583bf01d2039411a804f015a02bc8418653265a082e2ef86530802054c43b85a8814700241978329027202141e283cb04d6013404584750146054c68886891a65028e57a809f86461a52017c04d0012175401780a3097a131426083e505e6082c04f83c5010a160c04785b108ea086c197810b24cd086e02a85df2546059c1a5843d1545027e05184c50982082c02a809f05e60f9425e844d005e177c951804d046e086c31286f3011e0f440b885b106960ea44fd8475090a195c5ff8bfb17fa2fdc5fa8c0704b6115499a421b8146027c25e844d005e172403a821a841710ec051809f097a113401785c900ea082c10dc6db0db244242af420b8876028c04f82f3098a00bc02686250de6082c04785b0813f19b415b809e841713142c18475011e12f432c85df25460f441d283a90cae02e433b84f5043a18140a9821b1a0234941058cb689eb175400481cf02ce058c346896488770bcc05184c1098a12f401785df254601341e583c5010a0cac19a826b02a6059c047834b0b6211d46788d01084f089469c4423878a0efc36d86d9030e0d42179c0a3097a1314017804d0cd21bbc137c6db073e16ba051c02f0bbe4a8c2e4804d0012028c04282f30876130c25f84f510ee108c34685ff0c1e109c15f823701aa036c08b851120fe1a2c137862b0dea09a2137c44d07ca09bc1da860902e20f347128e170a9a332a0b8c17111c118267648ee91e063bc476f8ef71bc200d403790068bff028c0428940884700bc02680a305e610ec27a84bf10ee130c04285df0db61b6431389210846035410e860f0bb333cc1298ec9044e3bfa21dc0a3010a1754595843a8baf14449aa45b79996)))) (q (q (ReplayFast.packedGroup 6 0x287a154c6f31885072e15285df009a04b40ed8093080600bc03a80a30bb6144c360871702ae44241e88bc506b21bcc0c086950d2614d429882a9047208dc2f6921f0c16483c0b883b5074e49cc2ba820b064a072a154c02f0146013409681db0126177c0ea871702ae0f44379869324f201d42ed85310a6a100c02c861104660a241af896a854b013409681db0126028c152871702ae0f441bf833e854b177c026812d03b6024c0ea8307012a100c0a9859304820b64327860d25b61b0c13680b910ee01c40668f471f8639e47848be71fbe3f940238ca68483189415e91090db5020e2ef84030186054c2898091054a090423a80ad0552263c48e8083144d0aa604885df0806030c12085130e3a0c64154898511ee25dc4c089930b2a07c41c78637094e15cc84742a98bbe100c52182a90ad214e40e688c6855307c41b480831436267c5168595071e18dc14e8a96854b27844ea89e711fa25ec4e8828b8e3a1654253870082830504120ccd305ea3442105c9ad13f2090c4c741578bbe0a2c8a7412d805e01d405185db009a055c1dc820b025a084a105c04d02ae0ee41d68093001207ae1848138833710ec1e688d482af066c0268511005e01d405185db01264bac10981eb15f60e141de83c107521b6c12082a50d2200bc03a80a30bb614c429985df0cae0134288907f02ae082a152c0750bb6002408682e9054a14dc34c42a5801204342ef8657080601d42ed853d0b52243443b42418a2614e429a8151141228fc4898a591462269c0f8856f0952165431b8c30842700240f1c0a10271066e0268511005e01d405185db0126066c0c386db25d601d42ed81d90bbe100c004813902a607ac346853322320f041d482b70cae10ec0f188771bd6370c6de8e1e83c701d448641d98a760c2c0a9419b8012063c61688f3027214ec0a940a38126013400485df0b5616842d684d50806112c36c833d073e0dd41a8817f0b9607740ec829b060e028c0a9868d0d161bbc15b8111075e10ec0ad8b3905861894503808b076a084c0b8847516d9056e2ef864f052621dc6f58d471bee046e17b8bdc8147177c051864f052621dc0aa40a38586189404584751a02078c6954093805e013403a85df077e0f2c042809306560cc4051811b0a72176c2d585ad03ba2d2c0a9828f2496055443b8157a63619e20aacf4703c63f5a08dc0a301260cd4198832b010a0f2c1df802f009a01d42ef8611023605540ad81570bb616ac2d681dd051e082c925867a82ab021419a85df0c220cc419583cb077e01d40aa85db0a6a1a620aac5df0b5616b40ee8153051e492c33d887719e63c2208dc5df0802028c042809306560cd41e583bf005e013403a895b12e225ac353811b0bb616ac0ee81d91696259c14780c3033636dc92582f524c1046e19a896b0656256c04289710d4e05540a840a381260f141df802f009a01d48d784d50bb605540f34093810a0f141df804d0012024c05191af09aa046c7d841b5887a229c18288ca833b1a0c7c7416d938a23544e389bd0dee23ea051c093005e013403a80a30dde016c21185310b5a176a0a6c8e312d200fc45c411d879a0f6207ec8d511c6231c07e88ec8147024c04280090146046c09c40a3810a024c051811b864e4c6a051c02f00ea013408e85ad0bb6144c1dc80850146177c308805902ca024c30983cb0d8205b437782b5033a046c0a680e900e206d447a920b12e506d6042831107b20a242498229027e0be447588c720b623b20cec09301460214377804d023a0ee42d683bf0bbe1c5c31780950c22016430983c5079606720b6c04d023a0ee42d683bf0bbe021438b862f01460cec01780750bb614f42698513012a184402c80930c260f141e586c1264e0424191816d033b2ec4321803d0c5209a403881f914a2012c4b7416d8bbe184402c8401029a05b4465896b12be259c43a883682db0a24249822905f24b0417a8f411e463b2c795915125dd05364f089cd13b223f44ea89e30e3a20aa08dc5ad077e177c04287170c5e0254308805908020f2c05c803d24e6046c49b896b054a065c52882df0e250476049811d0099028e049804d0146047637784228147024c017804d00ea16b42ed80a30a62016a051c04d0b5a0efc2ef808506521c5c0048139077244ec04a862f065e024c18883c507de08ec139920f015e02b498c80a311ca23ac46e88cd11aa238446b88d10e3a1a9c1f68a9906c60e3c14e8bd70fb5028e1e28085009a16b41df85df06521c5c04983ef04e6002409c83b90476483c98c80ad015e00bc03a85db0a2644ec04a862f065e059418886c103e6028c061811d13c227344bd89971366275438e8a9906c60a7440f827d227d047602685ad005e01d42ed86bd0239028e0f98037065e0ca40428311078a002452989d9137e26244d3871d06c60e3c14e83bb00a21dec4f88149036a03dc4894093810a0f141e583bf005e013403a80090d8209ac051816d0cf2420c0a685ad24e6190c04985db06520cbc303851302723ec40b2818102fe1af442881f3046204740ce423193c227744e8871d1a3e275208ec5df0806030c0a0811d1cca38f472c859f048105361e2802f009a01d421185110bae46bc35e84d50bb5024e0178085079605b484185df0c2219e4051804d00ea002436085ad24e6190c2ed84030a26) (ReplayFast.packedGroup 6 0x1d40048117027201ca09bc04b007a00bc03a80a30bb601340048539244a045c039caf51b9a01cc2478e2e823b0134049804b25d600f401780750146176c004811d026e1bcc8d782e90d3214d408b8139091e2bd4717413780121a4c34a853505d20ef47d8411d842601ce2ef8af5151a079a025c04d0126028c01780750bb601cc025411180120d441b9836f021502862d986848117177c11b823b0582182a041c037008a01044ac838d115901ce00492eb03c5012e01e802f00ea028c2ed804d15ea079c6e686db077a0f041d283a90dc2012c039844d260e020c04580a11ef23c647b28e59050213dc4d340a1809a00bc03a80a30bb600f46e68af50db6079c1de83c1074a1b840258073089a4c1c045808301422f1c061c4bb0167189496d40a1811a09a423a8cdf19a63fd4680408b95ea01d400481d902a614dc299868d021e06e466d82690115020e004804b009a00f457a80a31b9a079c1d286db005e01d42ed80830d9e07640a980a10a661a3408785d6814300240ec81530a661a34086808303b2054c15b853308761a2470f40839f12395c7bb8dbd1e2d01ce026803d15ea028c6e686e100ea157a025c04d007a2bd40518dcd0dc2079403a91e70abd00f6051804d00e614441d68717009a01cc28883ad0126020c0ea8307012a02841be83d105720aec14d82b50c4a05fc0b2802f00ea028c2ed80090bbe1b0489d804b0a7614dc299868d248204b4307810f00f200f40de84b300e2031c3a0851509fe10f406189a90d09012e02680730a220eb4049808303aa0c1c04a80a106fa0f4415c82bb05360ad4312817f02ca00bc03a80a30bb61b0487b86ef04da01c40d492a102ba1a64920812d007a14c403c84b3018e1d0428a804b051210f44ec8197106631ba041c04d00e6435c28883ad010600bc03a80a30bb6024c00483b9192a0c2453e4073814200bc03a80a30bb6024c0048073016614dc298810d25421a62059c0730142020c01780750146176c049804d0bbe10040888533023a08cc97581db015e015484b80b30e2e09041d99279026d02ce02680830bbe1004039802f00ea028c2ed81110a66047411980b3012602840a885810d2a139495041518bbe0904328411d81260134004811c822301cc049804d0012044408ec1d703d50446050809300e6020c02685df080208cc0578055212e076c183809500120434950802f00ea028c2ed853d02ca1ae402d869b007a09b42c0837f00e2281c1e884b70536031c3ad875d20b21ddc088843b07b2067c47a411191aa26f447d89590d962012039c0a1005e01d405185db012614ec29c853500e64a8402d8693029e117c25d8581060e03ee0a9815080e700bc03a80a30bb614d4004811100e5028601780750146176c07d80a10012013407d81d7012607aa07dc11d005e01d405185db012600242ef80fb0802499429c8537021a071207dc02f00ea028c2ed809301f614e429b853103ea071634c814185d21bcc349408b88ea015404581410416071415b843b112632fa07dc02f00ea028c2ed8083009a047411980af01f614cc04992eb039a01540fa808b08ea05041058279210a071647e897b139a275c45784b701f215bc02081c484f31a0466842338106028c01780090936157461640fb809a03ec04992eb02a607340fa811d0116015415482e904160a2c1198e3d1cb22c846e24233846609e2145c8c7119a01ec44f42799712327a119c13f0c01082e0a08cd3181204fc66640fb839a00bc03a80a30bb614f4026809325d6047404181650bbe1b041d6858107722ec438b808b00aa190c07d82370c160f4401e8233070611d45f88041028107d608e802f00ea028c2ed80092665073608e802f00ea028c2ed8093009a14ec29a92eb00e6117c0a881d90b021a4a0a8c53b0bbe0dc4308815114a62764504896b08da17d413c8f4080e700bc03a80a300e6176a08ec02f00ea028c2ed8093009a05c408e853b0a6a078434c411d809a144408e802f00ea028c2ed828b0a6214dc0268511075a024c0b883d1053605fc0c0808303aa02bc05983070e2e44ec321820b05b221440fa81cd131227c412189a683eb27644bd89cb132e277c4ee88af13ae0d741c485870ac612e42df414191ca235c0a080c2825b07d4096428b809a14441d6809302e20f4415a8083005e01d405185db023a02bc02a80fb0a7a1a3414540fb875a177c29987170c86182c11d80fa851701341d6802f00ea028c2ed80090a7a043c0de920f05160a963218716851701341d6809307a200bc03a80a30bb603ec35c823a825b07cc44f411d8126013400483b925d604e207dc0af01660b12041c0a30126013409681db023a020c1e881570e2d020e049802f00ea028c2ed80830a7603ec026811d02e216042998009021a4a8434d40fb805e01d405185db010614cc026817100b603ea0b8c381056903ee01780750146176c04185370a660d6408e853b0bbe100c0b286c10b0202441d38171076a482c07d80f917e50476041804d025a076c28892110de600bc03a80a30bb6024c1e886ef03961a3429985370a761ae491e811c83970aec15880b8823b08ec004810d0bbe100c8bf834b02e204741da4083809a04b40ed809303aa0c1c0b2802f00ea028c2ed85130d820a940e5851124221bbc0418a531226296451889890516)) (q (ReplayFast.packedGroup 6 0x184c312897312c615c41b683cf00fa174a05cc03900aa177c10e843d0c222a8c05c80fb0bea240c459807d140503ee460891d00fa289a064c9e10bea273205cc03900aa177c10e8611087a2a8c02580b9115e23f403e89d0817300e402a85df043a184421e9360813f00e402a804b005e06fc27885df0c1601343098079087a163c3428c6f18ba088405c80c921e2027c43288eb11ae1cfc17b81f68193012c9b089cc813f1494878809f10d622bc3bd82f5028d02e6025936113bd027e29290f110d61d843bd8a85028e09fc095407980aa177c305823b12b6257c46588a705fa25bc0208fe918de320443582f50ef62e4a026c0550bbe182c11d826d009a257c4658955114e0bf447a804100f6300a026c26d0bbe182c02a843d0d0a2a8c2c78ca104be25ec62e825f00c200646734039809600bc2d380750012177c36090870a56176c26080fb025e053416c80c9009a01e405c8165031e00e4313862b16ee1b4c32f865310ee49240b3809304a633cc35d85c508c208a201cc0fb0172075401c802f00f203240a68075210e169c29585db0982177c1368475013e194c01f82f310ed027e03c802f0b4e01d429585db01f602e40ea80390982053484385df0526027c32740b980f20134064802f0b4e01d429585db0982053401c80fb025e421c226804b0d82047c8d786df0dc2497c05c929f0a8e152a08fc0090216169c03a852b0bb6130484383bd078e0f140f48151017208dc5bb816704da04cc2b6811f06ea1a5208fcb0904da11d4004810b0ace1504483816f13d501e602680c9007200bc07d812f00ea047c03c81bb239645d203cc02f01f604bc01c80c9023e01342d380750a56176c260814d05b204b408a9087089a012c2ef86c102ca075c0ea81710a2205fc15a932f01e6048413684ed05461c5c32985bb051e0acc210829b0126054c03c8117032d048616c812d089a177c360862b16ee09a4329829b07960ae40d5924102ce024c19081210d8d047e03a8009239a043c0b881bc809b053401c811f0192053401c802f01f604bc2d380750a56176c260800902ba18ac02683c72562042c93384170b750576064814d00724c6c13640c9807200bc07d812f00ea421c2d3852b0bb611342608009011a023c1be815d0c4e032428885d7235e043c93e86e0819300bc2d380750a56176c047815d04ca13043138613011a0df4038814d05b200e407d812f025a1294843804b075a1b441e8833b033607a404a80b9019218bc0d681c503f229944748a37036e28920e2c12d1182227c45b88b5036f149c2c4834c835b22f40fc8a5c835701e40d5844113ba270402889f283370eb42d385df03aa07b40e9415d805e169c03a852b0bb6023c046837d0982421c2ef815c829b01d401790870b4e14ac2ed84c10bbe0534046808f06fa4b6c0aec4bb04d6072c15881e90ca61c5c288414d805e01d42d3852b0bb6130496d8039005e03ec0978075210e169c29585db089a130400485df04da05741e3814d0c9e09bc2d8868b08ea042c0cd887705260754248419f930a26343188992833709b42db414d82ba0f04042802f00ea169c295814d0bb50576042802f00ea169c29585db009a0eb40a6c7170d7e028e1fd926e809b09b401785a700ea14ac2ed84c1210e177c327804d04de02e443b803f08ea14441c081ba807f09b465a8591269e33fa01cc02f01f604bc03a90870b4e14ac2ed844d0982177c01c80850d1a189c01f808f029a063435082e90d1e11d41de836f20fa1b6c38b81510ca608dc00d815318ae07542a88b55035a028a0a8c52b0bb649242188238829b00bc2d380750a56176c8438039010a13043468627007e023c07d812f089a177c09c815d03361c3c327403f897609b455592a1039605440f44039805e169c03a852b0bb6130496d8039005e169c03a9087007e023c25d8aab039607a201fc039005e01d484385a70a56176c22684c10bbe057432783ad007e1a4c93e9089235100fe136802f0b4e01d429585db0072421c22680fb025e177c260815d0c9e0eb40cd81b708ea1a4483e81410b760cbc210841f02a604cc00d814d01f223d401f88a2833700bc03a80090335057601780fb025e01d4843844d0012057405c81df1072066e5ea811124fa46a20aec02f01f604bc03a90870b4e00240f4925f077a0efc13781bb05d21a440864039805e03ec09780750b4e14ac2ed815d00722a542dd415d81f607540eb802f00ea421c2d3852b0bb613042ef818d25b60a3c5558653011e1a8423a815d0e2e48420aec5df0ca6160443b8d410d0234c201cc0f301f60b44017812f022a01d484385a70a56176c22684c125b60544136926f082e107c11d815302ba065c01c88c1114e4d0445f4197931e25549a0898c82bb289c512934112c500e611d826d022e158403f82e31a7a346c6768cfd1a1a34d401c8c3a82a709b446688cb11be045c44f415183521da209cc0090d1e1a3415a810c826f10ec0cd88fa82670f6420d8954823b1084284411780fe1b2424240fb805e169c295850a814700fc45a40938a36259a039c8ed2416231a026c3a90521012e0178133061900f62ef848107fd00be03a804d005e024c05185db007a14ec975804a807b00f401780750146176c049804d25d6047409b804b029e056457a80fa8097012c01e80a3009a) (q (ReplayFast.packedGroup 6 0x177c305858f09be044a028c00907a244240b8818e807300bc01c852f025e169c285404da42200bc2d38af51b9a1b6a01cc039005e169c03a804d00a20de4062807d010a14b407d868d0bb64a6c36d83ad0e2e497c14c83d0818b0de403a810903721a4415a407d809a01f41d6805b022216c2049c6850b1e054203ec03907ce0154028812d047606d4026837905a2012c01785a700ea024c288929b037606e40f381e90db601c40798115012a1b8c08f85db0a260314342807d025503160da88cb12be229c0a184b7219e031208fc6e300e20f9c02a823b036a04cc03e812b12be2a1c08f412b80aa08ec0da80790b1e184c0a84093807200bc2d38093025504ce11d85df0d0a32044af82fd233224a2049c03907ce0154028812d047606d4168805b0d261b8c3688093190631e43428c5304b600844af896907b62a82096c5df25a24bd2049c5130baa0134028837905a200e402a812d009600bc2d385df0d8208ec09982e907a205440a986750c860ffc0ab834703d20594049823082a7163c08f415198ba322c650802118722cbc60181a9189d047e11d88cb12b625c417e8325023d04ce02a823b0a2617541e58311210602e4465895b12e20bf408fc13318dd02e62c784ea8127024c3448c6c81270bdc1128b7d012502866558cad05ee32da03ec625011d01e602a8079087a163c9b085b480a3013401c802f017214440288699075a169c296811e80a300bc02680b90302113c2d3807d260a14a40bf80390096177c377868b00a209b405084bd02730ffc28340a180aa177c30584c7047605842c782e680a305941c086c10352023c02a812d0bbe189413582b105b2182c14d82b900a210f41ec858f014231bc46989b280a3256c4ac805112b902e6026807d07024c2c05c86ef022312ec04740b9805e169c03e8009009a4d540879305007207a401e90c680fb013401c8055005e169c03a82b50d3614a42ed8695010a01f436d83ad24be1c5c14c86bf046e1bf203ec075073e0444548404d811a013203bc653248d01ce2968692809b01cc03e929b0072015405c8077049e012c00485df259604e43468691009a18441f3810d031a420c23a84bd0836154422686c91652241a09cc02f0b4e01dc12792cb00e601f494d803900aa02e402586db0dbe0eb492f809f02721a4c954927d097a113209cc0750a5a1c5c2ed864505f5027e2ef860f21c6013203ec009021600e4017807500fa14a498a407d8012042c03b813700b6106a03dc5290a5a1a6203bc07704da01f404f407780f601cc01c8055009625ec4bf88a911ee110c18b8525096e4b2c09c80b912aa0aac03b80f308ea434203bc95505a225fc2ef807701f2261c3478611131e17d40ca407798462fbc6148c25186601dc597413991ee0024085856d12f2308c5f78c27185230945ba836500be01dc17882c702d61eea04fc03900aa00bc2d3826d013e09a41a083bd078a1bd411b86db0dbe00bc98d805b0a5a1c5c95486fd0d7d01ee039803900aa04b4025802f0b4e1b0446b88dd113e231c03d88cd04da184c04f88d506260d9409c826906820f1437a88d9046e23b41c388cb0e360f3c15591b282730a6c15c82b1057a232c3e08b5d11d1027e136837704d201f615e92da80f7237444f84b7118e0154096807b00fa02e4465843d062a027a05cc07500120cbc0458237031a1a3c5ea407d913e231c03d82a7049e237425b8055025a002408588d5017210f4465807d046e0efc1e2808503d246bc475809511b21c740638741038501f61e382b3235e2142039c03900aa012c004816500e6021407d810b00fa235c44f88c711aa0c4c1b28139049e0a9c03d80b9087a232c187823704760acc47485ed11a21c7c1c7906d0f6604dc345859c827301f403988cd027209b4377921080fb00e403980fb005e012c03e8139242200bc29681650096169c34586ef13de09b4285897b12f223dc4c38115062e0d943c24139805e169c296803902570eb408fc7170fda16ea07dc02f0a5a02142d381390d1a0ba490883bd0e2e020e3f6850680fb169c03a852d0bb612940428055025a01f44db89b311f622b4041831700f6027e5b9811e80fb02140b2807d049e11d203ec363063a00240858055013e054c05c80450082229c451823701ee0a6c03e40b9828e2fd416b8bee813f0d8c18e89cd120622cc07b82a700fb2e040ae8cbd05e241b2039c1650072015402580090d82027c05c807d011608ec16083c5065e17b4134810b025601cc50888dd139a240c45989b700f603dc0ae8121197901ce02580390d82059404f80b900fa0154045832f047617b416083c504d204ac03988eb1182247407d89c5054e2db2039c04b007201543608165013e02e403e808b06220cbc11d85ed05820f14134812b02a60024085812d0e3a148c0a88167113e0a2c46a82a700a223640c388e70b1623bc2c0807282cf010445188ad01ee05740908cbd04b237520aeccbf04b2375a0a9c8d7115e23f44d980f70cc905460a681470a461c740968133113e231c25b811e829b314412c8bf6828f314c12c8bf882670bd417b8bae82570024085805512f6263c4bf856d119a110c6138c2902430bd4429407d80aa04b44b8895b12be232c45388f50e3a0c9402084b7023e255403e826c823f0da4153807b01962fdc2168bf880fb) (ReplayFast.packedGroup 6 0x255c04d80c70eb222443c780e10da61b444ae896d0b1a05cc79d40e1a3c208fc4ba40df9ade0a046d640dd983636ac2088d8c81af033c038800f00ea1b0406985db01ae2ab425e84c1011a02dc1be826b0c2619a4337829301be03841df827301ba4944056890512e6258c4b8895f12ce038c38d852305b9038e49288a712ae25cc4b1895d0542026c1b085d081c3035c067807501a6176c046837d01be003c25e80b7155a09ac33482930cde184c03886c105da08e492880ad124a229c4ab897312c62564150809b06ce1742056c0b705261764056810712a1037e03a80d30bb6033c556826b0cde19a4042894481af033c06986270976023406b871701bb1b640c286da81af003c06780d30c4e02341be826b056202d415c83cb053612ec03a85db00e200bc00485df0d8202043298651210e11fc1c98309246a143c176813502c6041406e850101ae132449c809b133d037649288a712ae25cc4b1896f12b2026c1b386150ba10366042923481af163c03d40d3805e166c50e40cf84da033c31282bd01ea0d0498b83bd0db61b7c48480d3054a1132069c00f00120624017927d00b5033e96d826c818b0e8449e88b70136268a05cc9311162026c4cc40ad87420a0c4d1407b820e3062026c5df0c1e015c026858f19e63bfa026c5df0c1e02d449288a712ae0bf4390404b8baa052c08e4039801e002436986d10321003e026803900ea00bc2d3800f009601442ef84c307fe49c203bd2db0975012e01c804d0bbe00bc2d380750096176c2618138809701c4026804b001e00e401785a700ea00242ef85d50a2614a4296852f0a560f9c1ff807702ca0604086807b022a075c8538091228a0aec01b92490fd204dc05685810e2e2b8c32980b90c26420c2f680c5028623ac46a869711c503163ba877b20b221ec0d088fb166e247205ccae3026e03f40a1877520b220440d08903120e212448740ad843a00e400790a7009a177c90886570b26189411a88771bd638a47118e071c1e37dc70f840b151101ee2d3930e80ef00bc026804b0b4e01d449d404d801e012c4908039005e169c03a85df097e176c028804d247e31040f4925f119e140c1de86db037201dc250404d80ea00bc2d38039001e12fc02885db0096177c2ae8181093e32542818bb1009a2da403bc0d70ca1012e0078039005e169c03a8009009612fc2ed85290a5a14bc03d810d00ee039c0c6869880f701d401785a70072003c02584bf0bb601ec2888bb1089e140c64a407780ea00bc2d38039001e012c25f805101b2176c29792490a5a14a403d8009031e1f8c884407380e6176a028c5db0a5e02e2025c07b007200bc2d38075009648441d680510bb605a438b4051809601cc017404b801e012c01c83ad005e41cc03d85a700ea01dc26284390586176c982924900a214b43f140778096003c01c83ad214e00bc2d385df00ed012e225807b001e00e4025802f0b4e01d4370839f214e02b42ed84c3098a0f9406780dd01b6442404280c4819f00e4007839f214e131443b84c307ca177c1ff8657005e41cc19e85110096169c278807501d218ac01f80cf2212038404292490c160874197924520fe1a645bc84d301a615b452180df01c6462c76440e399ae363c08d8f5481bf3d1c66b8fa681a7056c71440cf898a03a4315887709860f942ef86570012037c15f80c50c1e1a34345810f026e38941b5854d1c2d02b601c800f0dc20e7c853802f20e6169c03a85d5015a02e607280e3057e4922056c07b0a220024007802f0dc20e7c8398529021a169c2ea852d0a26059402580750bbe1b0432b9145012203ec92486250fd221dc09b8df71c520bdc6f5407b801e00bc2d381e924be0e7c370400f805e003c03d852f0a56483c2968529015a02be0968698815b00e405780d302121b4422586d3005e003c297852b00f6483c1f2852d0a52144c360823b015a25c44af8967119625a44ae896312da1c740f983db0882347c1a28f4c815b00bc007852f0a5601ec9078039015a034c06781090da61b4408585d50a5a14a403a869907b20dec94e826b0ed2420c42881b903aa0a2409f80b90d09042e1d6852f0a520024086810f03620b941e84109805e003c039c52900e503a61bf931880f703a401c802f001e169c03a80af0a5e14b429480090bbe01ec0a08bd503aa4c3a07dc8d703e608c203dc02f00f6003a074c039005e003c2d385d500ea14bc2968529079603a43f1924881a700e405785df005e003c29583ff0b4e0f94297852d0a5202b427880750012195c07d9249019a034c3058877247a0f14197842322264cbc09b8e231c5237dc6f58de11c1e381c17b92e681a700e407d80d3005e003c05780ad0bbe195c2ea852900b619e207dc039015e02b42ef8657005e003c29585d507ca14bc29685290096002406282c3076e19ec308812d0116043c21185d701af189404840c58bbe195c1ff860b10ee08ec156895b12e20bf44ba86a51fc9003e01c80ad015e012c01785a700ea00242ef85db0986131406b80d101aa00f417d83e5089a031443b80fb010a08dc2d8860f02120f441cf81db03be1b6c366868d0d16042c09b800f159637dc6f58dc307b21d8a084c0750de60aa42af86d881f7177c305823b055a25d44ad897105fa1a9410d40c5807200bc2d380750bb602b417d924680fb))))) (q (q (q (ReplayFast.packedGroup 6 0xd0c53140f9927a251c2b2834308824c8440c40f583de0ec41cc8391147a29b453189e7094e0d34195852711dd03962d185a50c9d0386007802f0012166c07040e381a60dd403940e1a67a01ca06bc045114102c60588292819f0a0c1408caa81870acc11b83bf052102ce13f8ec88137249c04d88a8815f0a046c740898186358a03cc52b0986176a039c02f0b364b7202cc52f026a4c3a020c02d05ea3fca01dc02f00ea033c0208089007614ac26180788077010415d803b00e602cc057923d00b20f14197931b04d502be0678041011200ec06d80730166033401780750bbe14bc3cc85db0b46169406980af0c4a194c43b80fd248902ce06c802e80e7033c020803b01b6022401780750bbe01cc305852d00f3176c2cd85a501a61b84377831a80e7033c020803b01b600bc03a862501a601ca01dc5df007602cc11d909700f20efc1e2808506660fbc2c140b3819e010401d87b5015e034401780750bbe02cc30786110c4a14b406985da816700ec05986c309761bbc4ce40b3819e010401d87b5015e03441f28089005e01d400485df016623d44af896301ae48dc2d285db0a5214b4297810d12d203f446580f907b6380a06bc0cf0082022401d80b311ea07c43da80af01a20aec01785e10bbe189484186450c26099c36c92a9139d02ce02087b5015e0a3406780d1057600bc05986252106191453c86d9010a4aa434940b3819e01040688089005e01d400485df246e16942ed85290a5e04341ec813725b61da2057c0e1052500ee067804107ca0aec127800f005e13c42ef803b0872039c05780790c1e12fc1ff865300a6266c4d589570cba17cc08984fb0211014e14185d912ce0294492403b819e010404482bb00e2003c01780750012177c3608303017a168c2ed85290a5a14bc086803b00a6184406b83d9026e1a4c059876881af002408683e511ea25a4465895f12c603e41ed8e031856035c20784951bf9014e004852f0a520434296851307ca08ec84b872700a601e42f681370c4a19e4571861302da035c0718a110aaa284a06bc0d71bc9038e5718bdb06ca069c22d878707b61cfc59b8a2681af0a04703403b8112002408683e5049e08b44cf899b134a26b446883db01f237646f28c2b1bde004c022803b12ae2dbc84b81210652265a057c3e501120aec12785df0872039c25f857907fe194c025804d1336268c994807912ae183c03d8227065901e62ef823b212e0214305404d8bbe0ffc040804d00f210341408d6880f30a046b5404d941e18d4502404b983a358c6b98d8f1b2e088c80c913507ed0106007802f00961754294852d0a5e14ac02a804100f202bc02640818502303a026c275016a08ec2bd804d01fa0a0c06f4079801e010413a80b5005e012c295852f00aa14b429485df00a618440da808101ae01e407e40d784fe3062040c02f009614bc295805500a606d429685df0c2231bc07e802f009614b429480798c4a1a4a020c02f009614ac29780550a5a14a42ea800f0bbe01e4020805301c618440da808118dd010602a85df008218440da80d718dd010602a85df008101e6017804b0a5614bc02a85d507ca14b42948513019e01c400785df01ea01e4020c2b90476425c393860b077e189433c8333135e184c455899b134a23444ca80410a4101e602a824f0bbe18440da80d718ba322c01080e505621b0c149867b09760e8c04a861300f1035e2ef861101ae0ac433d80fd8b1e0bf207ac02f009614ac29780550a5a003c02980e301ea020604080d70b1e191c05b80e081eb00bc025852b0a5e015402981b50a5a177c30888a081cb177c30881b500aa317405a88ab13362694468895718320aac0168067145e3ffa071c02f009614ac29685df0a5e01540298611001e118c05b80e112ae0e8406b807a81c3177c0f6899d0e1e189432740d7933626b42fa89568103259c4ab864705f9014e295852d0bbe08ec84b8ce50c160f142c1404b81ae18941bf804b00a6039403a85df0ca6194484c808125b609aa061c2811ab101de037901680a700bc06b86250096177c03a8077210e0dfc029860e815b00d45e04077809617b406b837f0c4a003c05b8293018a01dc43b8d631ae6360c05684bb04d60f2c15c83091b6a0bdc45789df0716256a056c6ef01ad01de06b8625005e169403b87168097035c1bf804b00a70ae4071404b81ae030c07a86c301ae189412780e101fa033c1bf800f015a015c029804b10ee01c40178075011a113408585db0b0a166c3708a7702ca06a4098810f083a141419c84ef1d5e1a62087c0ad006e043c08887590f1e046c4d1893d01363cea08dc0b507424ca41178dac821f02d4455810f116d04461e184ad097228da085c10b005d043e457820f07424ca2085c05708421724283404b805e01d42d280390bb6023402581b881fb003c05a802f00ea421c02b85d901fa042c08382831156010c4cd410b87ca02d4084858f0d16042c4a588bf144a283c5348a450b320cb438c851d07d6104a085c5f30b86285a084c07b18ba31bc6458021163503f601785a30e2d03d606b8625001e00bc03a85df01ea03ec0f686530ca2421c3f6911481f702dc24b888081eb030c06b40e9847e1c144a686a5125d038606b837f0c4a033c03888a701c2039615880e38dde09aa070c96f09720abc00789250d82) (ReplayFast.packedGroup 6 0xf942ef84bd0c1e12fc02b808f08c611fc23d807912aa25fc454898d1302044c02185f3102a328203cc5df0c1e015c0478a4300f2177c3078057011e257c45382e3015a03042078cfa80f3290c1f280791402045c459407982261974206840b04b2300a01fc01b009e00ec01780750bbe00fc84385a30bb64b2c25f84bd011e015c30783e500f211fc241808080f3177c25e860f097e015c03c829312ae26ac4cd85f300f501e61f285df097a183c25f8057011e01d423e917300f225544bf8261115101e62ef860f00ae023c521808500f225bc4af88a712c60b8c207807f23b501e61f2848519b201e2042c3e50bbe183c02b808f03f601e408b80838c3222fa03cc3e50bbe280c13088b4807f006c01d800f005e020c042803d0b36169403987ef007e02f41ce82ca807f0a4c4bb88771ac6096c6d8403d8036013c01d800f005e01d42ed92cb0bbe00fc05e80b719aa00f416580d501a2183c1d5807912aa067c2ec407987ca113403c8967146e286c30c8cd9090901e62ef860f07ca01e44b18a25145a18c42ec40799486177c30780790ac218643648a0f08ba044a03cccd908e500fe22680750bbe0a4c4bb89a3133e26ac30c809922c20ffc2108079007d0216041801b009e00ec0078075010a176c96584c5039e130405b83e5089a0a4c01f40858106006c01d800f005e17242c2859b0b4a01cc07187ef239219e44bb892b017a268c4d883c105360b0c1cc83511156059425681d10f2a1d0406380710099020e007802f00ea177c04180fb010a03942ed8079007a141a042c00f010602f4146807501f6055c317802f0d82131432285db0b0a166c03980e306a20f440b2808501e9020e027802f00ea177c04185db00e6039404b8089873a1f12041c03b259618bc00780750bbe1294041864f0ca61c3c8458c57214e0a3c184808f053601344938985115226344c0897b0b2e10fc05083910f2a11d40e88165037501360268ca88107177c0e784c1098a19ac1ff83e5011e020604d804b009b096412d8cb2809725544bf807b020e0cb201fc08f12ae25dc4cf81171155006e027803b001e00bc03a85df04ea020c05980bd007e025c32985db2596073c26084c50cd60ffc1f2808f089a006a01fc00f04ea02cc05e8083007600bc03a8089007e176c2cd85a5089e1fbc02588771b4236c412d898508ee2602025c02f0b4a166c3f780e301a600ec33c83c1155a03840679091265d00fe0078275016602f4041803b005e13c496580890bbe113401f808f01b6130c26283ff07ca01346d8825b009500fe0448275019e00fc1f2842b08520204140840501be247c6b840b3810609d4027803b001e00bc03a90870b46176c9658303097e023c1f280b3021a033a059c075005e421c1f285df097a183c25f80570076023c0078303259611fc23d801b8136006c2a780dd1405006e01d825b0036255460a82231ad9026e6ad8ca91aba3034206897e803700ec12d854d12aa32ac111801a810709d4027803b001e00bc03a85df0106025c2ed80a5210e12fc25e86fd011e1944007803b0136015c13a827f0486053405c81b50da60ce434992b70d2902962ef8653098a031204bc5a30b4a195a041c283012a00bc04185a30b36113c0aa86811e6d020e13f80b3050600ec00780750bb64b2c7a1825b124e026c05284bf1309013e01d800f005e177c360821d0106025c13a811b0b9216142d1859b0b4a01cc05e844f0fde0cf497288770206031415f80e7009e0ffc059827f1e863cc4794825b08d62612081c103011236846d88d73171e01bc12d827d04ee092c4c987b7072e081a08dc09704ea020c00780750bb60c0c081811b23260a046ba411b82061a2479b40b3850602ca067c275011200fc06782591302153c22c845d1b0d00fe6d88da10a9a00fa061c5df07fe141c0174097805e030c04b844f0ab201d42ed92191346043623c8506812f003c061892b007625dc041802f0d82025c2e485850b46166c2d289a30fde26c41cc92e5135621dc25587091132219c9158619133d025e01d80c312ee020c00780750bbe176c9658303012e130c26284bf133e26ac4d183ff0c32026604c810d1f7e11bc7d6410d88e211ac7e940998132358204bc303012e24aa04cc09904b6365204cc25b14fe36c204bc8ab12ee0874047899f00fe164404b83e5085610a411d409780fe1b246598ced19fa346c04b809923c6008439a40c38106087401d800f005e13c403a85df05260acc0618291077a0efc1ce899d047201cc37785db19aa00f406a8055016e118c8bc860b0a1e023c345868d029606f423a811b015a06ca041c02f00ea04342d19087010600ba08ec3452091046e52185771985043e65b86831959043608d862f001e00bc03a85df0d82195c32782b3061e043c2ed85850b3601cc071810d073a0d441e8809502ca03d2087c5df0c9e195c03a810f066e422c59d411b801e00bc03a80090b4a1c3c38585db02360acc8e7828f07ba335401e8335026a143a08dc075005e16942ed85df0236194c1a984c1098a09cc59d411b80ea00bc2d285db08fe4452088c1ef03e62322087c4830d0e03ea086c39d2119042e2948bd082131b4c4ae40f98512124c08c822911d6237417c82f5063d03d607a8939145a1de411f40f581f203d40e887950f2e206c44d8709147a)) (q (ReplayFast.packedGroup 6 0x1a0c7a8407b80f602bc6b4407b84fe0a0c790407989a6016a03ac00920bd01ce009822318890166030817480673c6c02d402980662d32007c029001d015e016933880a7019c7974051804e1a72027c06d02f1012e03791a0809300b43a9404581da338201fc5e519c900f6033915e807703bc9ac403980de1122017c4952355006e0379022801f103c1138049228d002603a802f09e2006c2e385290a5a14bc2958699007a118c0078275001220e40c693250282191c147832f0d8a4b4407e8495249206d46528c6f190244846494009801e00f4017801b0a5a14a434986e30d3200ec965852b0baa0f9429780090d7a042c01f87b5011606d401c403f8bbe015491e80b10c8e182a01cc2d1025a022c92a80fd02a23202007c00f133e00bc00d852b001e266c29788d10a52269429686990b8e0f9403a83db0072050419792d12492319c4ab4039805e006c294800f134a15ac295899b07b614bc468852d135a0c9407986bd033200dc022808b12ad003e01e802f003614b429486930de6003c29781110d3200ec965852b0a26177c3608039065e0ba404580f3006e015491e82bf0bda182c8bc83d10c5e190c1c2804b007e0e6c02789811272289c51689eb053a08fc38e8052809f013c50b8a6d00a22932027c719009e24d44bf8a1113d208fc14e8053864a0d743ee404f809e253449f8051864a2c02027c7190b3208fc54d8897148e1cfc19286b68097044446488dd11c62a9447783c911bd00fe01f81490ee61dec448887b01d21adc536403f862e0c944f04039801e00bc00d852f022214ac29685130b8e00ec03a85df0c224924025850323860c3414e804f05b203f401c803f124a25c4465895b072a0c9435b811910fa38ec12b913e807f00ec00d92cb00a60a74017852b0a5e14b400785d900a2011401f405386aa3172028c30d119203e446b4039809e006c0178503061a14bc2e38075249200f429685290d320b44349803b259614ac2ea83e50a26003c2ef862f092a194401c86d310a2015c029809100a2027a029c6e300a64d5202bc0fd12be25c44b78325096a02ea029c30d0bbe18440498045039203e449a404f803600bc281830d007614b429585df0c22470c29785c700ea4924294869905a21a4c37192cb0baa0f940049083058606340da810b011e051c0a68151111203244ad404b805e006c296852b0bbe184401d92cb0a5e175400780090096013c84187f107960f04184404f805e006c29685290d3214bc00780090bbe1944387850d026a0c9c184404b805e006c296852b0bbe1844007852f022214a4349803b2596144c2ea867505b203f4025892512aa257c4b888cb12de0e5414e83250d6e12d443e80bb227e47841ae81088097006c2ea85c7005e14b429585df0c2200ec965867501fa14bc03a924907ca0ab4025897f01ae2332025c29f005e006c296852b01fa14bc2e380752492177c308803b25960f9401f807d04b6197201fc02f003614b416c800f0a5e044429486930a56144c49a8a0f142223741ca8633064a1adc50b887d0da644fc1ae89e8807b00bc00d852d0a521a4c37986e30d3200ec2e392cb0a560f94297800f00ea177c1ff803d007e0254025804f0c22492421c80570ca6014a02bc5df0c2225dc4d688d113360d6c4ab404f809600bc007803b00364b2c29685290d321a4c37186f3007a14ac2ea85df065e0afc11c83d10c164b943878654809700bc00d800f0076171c965852d0a521a6434986e30de600f401f80950bbe00248458ad300b100fe017800f0076006c2e392cb0a5a14a434c86930dc61bcc01e852b0bbe17542978009007e182c30892d105824b941e8870f0cae4bfc02c4043a336360201fc2d107ca13c403a803f24920cbc91e403f8bbe0ffc11d803f017a09d492a82d901fa010c7dd8ca11e7a3bb477e40438476177c1ff804312aa25fc4c381130cba0f6c3be40438bbe0ffc12d8ee518ba3b1476d825d04aa103449a8a0511ba1ec42cb87c2807f08ec21c804b01fa36ac12d8d5e807b14ac2ef83ff07ca14bc29680b700aa04b411d81b5007a03140258c1b04b6303201ec52b0a5a04b411d82d10baa0f940049255211603f41748c8102a2042a00dc03b001e177c027803f0086006c22692cb007a13140e784c1011e0ffc1f280731486015c03c8cd919d21214235896680f3286c49c809d1169015e12f805680e7249c4c2809d1151015e2268a430d9233a42358a1a807b00ec965801b008600fc04a800f005e01d42ef85db00e6022404b80c5058619e200dc043007e025400d804f0076003c01780750bbe1b0401e85db0b4a039414989571256268c4d588771362221c255823f1132219c33185ed0be203644d6403d805e172403c803d084249ba01ec0430b9200f403c802f014601e402185c9007a00fc04a800f014a422c2ef864f0e1e0c2462b802f00121c94937850b260204d402b85df0086172401e802f00f249bc8c8803f012a193c387815f001e029462b803b2596013c004807b03121b5c0c5407b88ea023c22680750abe0d442a8807b00fe249c04e898480ff2c2436484e7120d01ee45a8083115101e602185c90185015e0f081050d31010e01f80950036013c01d802f09e201d484385a30bb64b2c25f84bd011e015c021829312ae25dc4cf89ab1156186403f84848087) (q (ReplayFast.packedGroup 6 0x2dc01a801900be1a0439b87bf07ae0172088c3d7000a0032087c25900be006439b87a30f7e2dec55392631fb1037e0a28f9a816f2dec7d04099828a09645538ca680bb096455381451f4d01660a28f7680af0514714403d802e00d405b803d021e01ac00c87370f462dec574403d816e005c01a803d04fe060c69691670f563fdc0b6834520a100f605b806b007a005c02b827f0e2a01641eb80990219015e0358b7104fe006402b825900ba3d443df934c81330fac2f58111003a1a046048ccd01be0f94689932b09d24c9c2ac8098822300d40508681084d02de088810f02222b7400b8035007a044400c8abb00d6053405b4111802e00d408881871a6602cc684411182220526344813b8d023442088c01700b309fc01a805881c70f5c0a240d389fa034a03dc07b1ffd035e0a28fde8193443c6fa404d828a3e2201ec04d007a005c035802115ba05b413f80b3268e08947ed407d806a4a94395884f052d013601e8add007a005c01a827f00d600841eb87370f7e1d1c06b807d021900f600b8035007a03240c082250099032601e801700d6008401a87370f7e1ebc99b827f044a1a047c08d39068a0964123403d802e0f5c01e810d00d6008401a85e5016f1cdc3df868100ff36148068db4807b0f5c086801700d6008401a87370f7e00142f2807f0d0200d43959041254a1ffc01e8b4f08e205c414383f905d602ac27881bf02764b1473a407f802e01ac01a807d80421bbc9658627049e17f48528ffe80f70b440c9403d9a8204447f34017830a02dc00b8ab100fe0004010801d0026052401e807b23ce01f203dc487191e01ec61a407d816e061400b8ab100fe00840098001029200f41f480c91826038c62a92d9191901ee20c84e307cd00f62438165007a0fa403d807d1b1e3e9c0598f5480fb01f48b387ab1fee403457b407d80fa3e8203fc18523ce05ac05b811307d2001455d802d0142089403f416b830a05262f38148807b12242e3842502e9005e0a4818523ce00f40c285e7090e02dc035816b03120064009801682d7009c016816b1831062639b87a30f5e1efc0c4822516f629d40508cb4831306240508f2d1b5905ae013802d183a05ac5f641898446328c0c48c02807b06148f3818521da00f20c0c6811b5d00f603581850bce121c05b803d00f606040c6802d195e05ac6c7418da2ce1ebc39b801916e1060668c81831b1500f60358185090e008401e8181031a464c6c1418d82a60964087404d804201ac39b87a30412093c965804c807b01ac2f38ae9005a1cdc3df87af0bce09fc01e82591a6e34e48a58d0a807b00f412383451efd0276662809c80830d14020418984b22a9a0c3c27f00b1061697480b6830308940c040239af231ec0328022816f052405b8166830700648544181805a02820bfc0211e9d05e63418d3282db3dcc68480571af902de2f385e9016e05b48f38179165a05fc69880571b4d05fe3a88ad682f33dcc7bb87511af905b61eb8021003200740098d17198e30048b2841d07c6051c1fe85cd089502de2f485e707d2479c2268179163e2cb4112816d016d05e67b98f771e9e35f40108750816f01ac1a28683016e3f720bad21b158905c6032811882df0894050416d8dde4b2c31382650c7d038e07192c48047088c01192de8263006412c8131041905ae12c815282d3096c58d41679a523eda02bc01904b2015a0abcff101f1045e8358b3481d3008401a8469257a408c0ab8fff224a1cc420484070b0e0f6c38080e881bb037435686ab022d058e22b82592669058601986ef14ee18b20afc3e709c2098a0aec06f04b6054a0aac06f02a9056e12c80d8825f008426c8739230a133c3ff812e82af4a945cf41558e6a29d20a9c225050240b43dc87b70f521e6c251916682a3132c86e4009801231320a6c0090c95052e004905e8293002484a4147801240aa0a2c0092359050e00490b2828300243de400d8012003209bc28108d204da09fc225015f1cdc80187af015d04e60fe8b6e826f21640c14133801243ba098d031205904be22083f8825b088c8ff412b849e4472090c00907a640aa012c4f905fe009482a9004823f0024831411b80124d2a008c40d2261003e008813f001d046601691a2822f3fbc234863a822700241f8411184fe1702086c0090bc5042e0308259003240ca084c5350a620152083c035208a40ba004c009093904168008b7a8207116412f806f225600643d187bb0e9e2034043816f088d03f6067904881f301bc12640f589c240da04cc44b08f6026204dc47d013503a63b3810081cf06fc3b840e39fe23cb2070c009237d037e21583e481bb00b4034918e81b713dc6bf40d980261872064c145166603241158f1c81af458c7ba40d58d0236ca069c2ff0ed9033e033806b1aa903261118b32818f35dc13f8f0a818b0214061c689163d030616b8b908177115431140b98c063e6a05bc25b207102ce17b834517b902c601381fd153d02be1648218815b0a1c74d80a5a0ba00aa051c2f500a50286033827f2039027e5788b26813b40dc1f2844d13ea14c404dc48d0bb5026624585da8057019401591e8812f00740484093844a00748008b3c812300c4850408f84b23642045c6831f2902260768ea2810b2bdc7a7408384b63d4a039c02705ee01ca040c39f016901fe3448f5080fb) (ReplayFast.packedGroup 6 0x8e015813500fe008c8c380c4804700dc90b800b028a008a03fc02b001204cc09a80b9018600740a3819d0d1201fc648414798f63d2c9a98df0818700b40368739101e051c8c380c318f23d3c13884632021051e90b8c7b0fc23d2a09ac005001600f40b341338266022c8c3857e8267002c002803d1f5104a61118027015d043e81f8ada8047008c7b140ad88de02b2069c065005a1cac3d4810f01a62c5c7e8410f9cd239ac17b8b0281271cac3d4810f044a216c0498e1881e73ebc0798faa80bb11ac02e412189fa0bfc3af4111880a2d42086ce5315e63e0205bc065005a1cac3d480b680bb00b4032827f00ba41240b99022816711bc04c402b805602cc56e40f9997643e2059c02b156502ae2b58842815307045a9407fa1da10bc086402b815201fc0098111005602cc64f402b822202a403f801d0042000c000800901560484094827f01660d1406580f90a8a150c3dc87bf0f5200ac3f091671c3904a603f80a90222008405580b321da3eda090ce13068a2f7417a81211ccd02ae0598f9c805711ac3fe8757101a42ac834802b0156410c27884af0a2e06fc0f792d326ae2e8208cc11f1eb9044603f80a9028205fa054c07f0152041c2a480cb88d609fc0654029962e415401441078d12038600490ae819701dc01c820110121ea499b40a9815201fc97485e90266032a05cc3d501c102a603f8021015201240a080b88153008400481410151012634480488197008457c40a99e9a02cc7ca40498a92004c00c800300024d14143846f009220240e081c720821ea442c80a923c640a431c84b90442087c065868125aa1d6203fc07f15ba010c004807f24b203f601a846b02ca09fc00d805d02e603f203fc07f156503560b78fce816f43947b4407f8012010c5899274808701fc0218adc80ff00240218f3500fe00b413f811d02de3dca03fc11b1e6a00b413f811d1eb9010e0048111020e010c05b8aef01aa1a040a58daf02ba36d2021c1070222002405b8aef230e2ae41ea81450bce010c1ef86810e7601fa083c1110232041c577806f00ea1a046d78db52596093c0a941078222041a08cc11b15dd0446088811900ca00b439b87bf1632019401687370f5e09fc8b3811d1ef90466974811900ca00b41ea87370f7e2c64032802d0e72203c9a2827f023a05147c1411980120f54032802d0e6e1efc58c8f6b201a05147e94111a5b22c6a087c6831fa1043611e8e0c820f002405b40f58d1231f2079c22510b5038e8c68f6922963f42045c08b1e9901ee03d8006819f1a0c6d140c99ece030470940b78d1235ea050d3431816105200bc05b1f69002600b8009164a002400b8ece8013005c00490d71662435c74b409f82d23dd204ec2450b71026e58d847104b60266140802d00ce2c6c02e812901421cac8c6811904ae0e4442f822120824ad43d991f8807703b40a7803b026a13c41758106802f435c00b906a80bb019c016827f0ea901063df8aa6807b179c08640178d12027c004c099007a0024020805d002e0f5c04d8021003a004c0798147013a311c9318eb4813b00f400483d7002e0174020809901360594010801d01e6051c2e3800d19f22b145f2848f1fea3e6a04dc0e3013603d40a4409b813a038c01a80b70136043a05bc3d7028e171c01a8165019e2b14202846300d6470204ec0e3006a02740a480c9013601ac05b40e381c6027458f40e38222038c0ac411187ae05940888159813649aa088c00d104603c204cc03d0012017400b8099004200740798cf902fd026604c8111013a05267cc806b044a4d1c14092631f35044604c80350221043e0878c9a82233dcc087d2a7163903ce04e8e008133026404e8f4e8133026404d804118fe038e21980cf82b2483a04cc09901374864206806b2579026604c83d7028a00d4020809b019e327403582810e6e1ebc8b48c9e819f0104064c5cf02ca48ea04dc165188e01ac56a84330e6e123c80f87af1cde08747964099808200d44118c7f081a37d40288ab4808311342a9809a8013005c02e8099022200240108345008233e46c4404197ba0bd407940098012032401a8041027e3692020c0c9254a00240888041019e03ca020c035163a0104071400982220fa408780211b120104004411182220524010801d07d238020a4c0350192044c0a480a1044a0fa47cc4149806a4a9458e8b2c822735140498da482230fa4087802116b1043e01a83d701921cdc3df8683201a035a079ccf90013002472e40e3801239b2067d219204103260b280ce816f326c61791591639026602e83e91e9e0264079805d002e00840898b991afa034c7bc4099807a0fa402e8017016e2d6404c40b78042026601a81651afa01ac13f872b2082113c2268cdb08c602fc8fc409784463a2c881405f849e442c80f405d8d1231640888af680b3008457b405789ee007401a9125159e025a01ec03d016e052401ec03d002e00d402b810f04b2005c02c8057006a33e4064914d0f7e038c553923080af016401e801700ae00d400c805f0e6e1e8c5bd8b6a80af00d400c805f0e6e1efc12c8aa70d021e8c1eb87e119f2015c04c822324c6081416b8f8880b3016402e80b782f2342202ec14900b3005c02e805f006a006439b87bf0f4609645bd8aa716223dcc1eb805880bb005c01a801900be1a0439b87a30222)))) (q (q (ReplayFast.packedGroup 6 0x6e052800101521a2400d405b8092016c24c84ee8037006c03bc11f1e95006e00080ad0086136400d80310276047c0668e4d03aa44f405a8463104609d48049139011a3d841278265035e01dc07d853f05220d3c89b401b89b201bc00087370e721e8c3f99131080a006c08d8d04815b047c6f840a995f2096403184570d1202a426c9185225e01543f940a988ae09640318df10bce465488d80411bed0296004925900122fac0048043000202940548035202602b416b90ae815b1a2426c8d07019a02b42028abf2266393c231913c815b483c80f813d043a03fc9468bcc815300d4064803520261a040608f6e814b029408f8fa8814f047c7ad40a5823e434a051c0671a6100ae26c812f0055028608f8e0c80bf01bc39c87311ffe461439b87f30ece095c22984510f4644c407f81010a4a06948cf80a08087017c021814100422c8a02fc14100bd027e01a8469021e3cb204dc40d0259025e2068223006a3bb410b82d10e921eba034c22304b2192404b879d04ea3fe490e846315b5017e02f80430012045c034806d013602647a7409b8012045c021805f00f601a2049c26d130501ee03680350d8201ec04c80931ee9026601a87370f921efc08e80af1622083c0ff82ce812701b439c880f0e6e21543df84551caa096c55491d922f6406c5e18bbf01760d9c23384650812150c8f7407b806a01b439b87bf00660cf496c824a80d300d40358f670e6e1efc8068e551f9601247e4406782563ffa02fc11b0086059a02ecf771a120a0422b8259088901563d2873b0421012e00491b880871a240a080590012045c0358043254a203c02590af00fe1a040a68f888097012c857405384b201ec22e80491ed5012e0358681005a3d5a021c0b9204d00b62a48035005621bc1ed8150805700d49529023104e1fcc26883ed2261006e02f91388003000456e8ab30003006c08b800101da00ac00e9117003a4a62015c02b005a006c08b800101de010c033827f0e6e1ebc8b38e6d01463dca021c02b0036045c0008689005a03bc033827f0e6e1ebc8b3810c8057006c08b800101da00ac00e91170026007401080ed0d1237bc3f08c2880570024000802b00a63d9c0498f770bca489a015c0090036045c0008689005601a4857402b800a00b407787390e6e1ffc3d787bf163200ac8c390af0126010c5798f6505a642aa021ce93160e010c5b2402b9c962bcc7ab400180560154000814100422baa000c14100aa007401080090036045c02e804b013238040008f90813300640108d1680970154010802b0d06012a049c02d00ce1cdc3df8b190165013e01a80c100de1a249528737000e203c3f987a30e9a013a02ac02b00aa2b5c02ec68900550156015805384fe019c0169049059a014a027c25908ae4be481d8087225e47f42b182d5034614743c684dc8057002400d81170056050402a4001835209fc000846b019614fc02790ca80ab007400c8021000235dc7a68d031bde06a408f8f4b08d6031c065853f031e013e0c5833d01cd012e08f8f8e8057024c016816f00563dcc587802b8056024c04f8169160900ae0118009009200aa021c46b00d2199c2f2827f09ae1ee402140498cce4b6a021c12b049100de08d8f5c8057024c01580371eee3de4143802d01b900de04d92968057184c08d925d01323d8a014d0350095008e00490af1ecd006e011802b001200a401b801b23a6010c009801d003600d4036846b0d12012495982f503822c5c05487af0ffa1d5c3b79069014e049420280bf027a015464f404988d62f8c0548fda8087006c01a806d008604fc5724043a3ae006e00d80c50125006e02e8d7d00da00d4396877f0e6e1ebc3d18005009e1a046d782251606459c801820906260e3c14e801b15b213dc9a884051292119c43784d30fce0f9c5c34037801200ac011802900da010c0008021002600dc0248d931afa044c6c48f9f182d012655980378086004c00e8021001200ac011802902ca00dc34492b3022a02b4078920d01aa32747cf8f9a806f010c00e80090056008c01480371ee62e6411280491eee052c7ae404988de0a1c05291e2806f010c00e80090056008c0148049006e089405b81c101863d94067c14b1f1102de410814b15fd00de02180090056008c01480490d0200da049d0791af9006e1c7806d0e5a1dfc2a4801b048605f434087d5174d0196112854900da1cdc396900320461e8c3d7884d0efe1a0410491670432013c1b1828504f618d418985f70bf21c7429192cc806f008c01b814b1f7900de0118fe4805302dc01b801d0052366c3f28d9d1af6350c11280eb1a9a0bd427b80f88053007406b80651f8e384c0758e671f9a0bd40144065803a1a2406b4037816e00dc067803500ca034c0758092816f02dc00e80db0042007400986891c263ea47c88f9f192d036e6bd80d79ed23d9c6e8822503823dbc061cb15200902de01b80cf005a019439b87af016e030c07980d58bd2489a061c02d01a902de01680650e6e1ebc0714037816e35ea011c02b0012008c01b8ab315b901fe2349010806f002c01b801d00fe11ac06180c5256602b405480d6818b030c235801d173207040908f78818700742a480db07e501fe01b8013003a008493a8e131f224d4c64b4037806e2c4c07e4037a4ea4962011c02b004604d465c91871575) (ReplayFast.packedGroup 6 0xbbc11290031b220244121827d04ae0944127872b1ff2007c0aa8001175600a408b802d005e47ec01d402f80621cac7fc8bab1b22093c00387eb09b20a541f08405227231ec0178c8480770b845cb8b9520ed00b668280751a1d00a639887810a9205f40bd8123129213642de82e0804700440058001012a00247a68bbb177a3da4010801f1a0e029c023840b158231f401180551be5007e030808e80230504008401b80c20412008caf7002e007c00880350002006c08b806f0d02413c7fc87a912322c0c27882eb2252396200dc0210035007e00883eb001600040048e4f1ed23d3411280210816007c6838023004a08ec21b8961028500960ea8021006a033489e80b508c609d409c40238012002c7b48225022e01ac03e8f6e803f3d3412c8bdf216e117403c8cce803701b4016401780162c3a008c11f25d1002e00f80110002005c00c801d0026002c012801b022e03bc076803a8037004c00e81650d06006c95d8115029a03c49a98c9c80373fd495d400b802e0074010801f0022009400580891c01002e010801d17ca002c7fa80de802f008c00f801b0022002c0008029004a00fc08b806f002e1f8493540298046007c00d801100160004012803f022e03bc076802900de005c020912d24d6012406f404197d20124623403f80da0262012c689003d008e008801f0d123fb4906401f80460024008801b003e00940058145007e01047bb8b7f00de11a400e91271ef1010608a8165212203c201fc011003e05fc00581450036008c0048001004a3ddc7a7806f08d233dc564805d18fe00f612791388077331c61780cd22e210bc08482628047007c0118010804b2e6400e806f001605140118035254a1ffc0128f4f1eee11a487083f4804b2e6400e8023171a059403d4023801600f47ae401f80360044340801f006a009427b806f00760074011800b009900ee00d806f006a0044005814526a211a47c4402580de009400e92ae804b00d49558739101e002c0a2807f1f11008e80785492531007e340801f00221a040028f56803f461c7b2401b8046041c02540178026088c3b180350e2a1cdc395827505021ebc7fc902f05d600540a28e6e8023050400b801100422c7c34480178022008404240118002010c00480170036004400f8027044600ec3448f9100de047c7c687631cba00ac0128d168077088c0138043001200dc344811f1f521034012803f1a4d007e344926a8023005c008800918f23d3403b806f01b2007c041402b83aa2d8c01d833d04ea055c10b401f80de036438a824f050244747aa40118036005c02180010012004408c8c7f1ece007c04d8f74803f088c04f8f7700d234247bc927f012e394413a803a8023007c01380e1002200aa01fc223004e06a48fd808d049e02fc3a59102802301bc206800721ba132c3f58010807706a402981d5224602d40c5846301a2155c01d85da805701bc01580d904b6047c7b0402b80de4b6406c402580c2056a00dc017003600ac012403780de02ba015d26b001200ac03781288057384c16b80731f99009600d80171e9e002401b803518fe10347b38df500de4d2200dc689002e006c0158043000200fc01a8c79044637bc03791430e2a1cdc3ff82750f5e40bc1758f57002a0094725403f805631e401382231e9601bc1ea87370f5e3cb40a28f54805700245f5401b802e006c0158689001200d46f984d9007e088c2068051216e1e9c04e8006807f002407a401b802e041c344811b00de37c463d802701b2401c12792cb1ec1005e00d803f163e005a01fc689002f006c0008043002e3d3c020811f1e9600d403792a500b61cdc39587ff1c961ebc3b58acd08c645bc7ab401b808200040218017003600fc0318165009e1a0c02a8d3280c700fc00d805f823e483201fc689003701040008043002e006c01f80551a1100fe0008043023e3d74006807104b2058c22b80931eee3de401f8e510a1a0c3427e82ff13b500fe95c811f03aa00fc9ab401b8082005c021800100be006c34080551a21016e01a87370f5e075402d919d1981017e08f9026807f00fc33380e50a0d010600480410115014e2ad81dd0315010602080010086005c00491d100a5016e0ea915302224d5a029c0531a0e01560d4902480a7096403080350e6e1efc0298aa71ed9010608f80090afd005e00b8b2315f2005e02180a5002e00a4000816500560104024c06f006a1cdc34187a31c420b5c5708fff049e44e401a8b831a5e03a40514041805600342ee8df5177e2f0c03780350d824a9439587ff101e1fcc42b81371eee010416d8f7909e601247ba87df23b2096c05d84db08ce11948f740419ffe019c5ab402b80de1a2401a8681005637e2014c0350052010402a80c11c0101560b2804e808301c47a7845704b2058c7bb81450092024a014c68915ee006e22b8063006a4a948c2880f099a4be200bc0a50086000400d8041002e047c7c640178002028408c82d7008605940048055023e033400b80311cc20754411913d016a09d4014805b1f69005e16b806f00be3ffc269825b002d015608d8d20808301c403180a900823e34700919505ae04c47cd404180c6115c12c804105ae030481d810b00aa1e8c19e880f0e9e4be48d880868083096422b80631c1a179c8ca911b0082387a054cf4f1eba4654138846300b9)) (q (ReplayFast.packedGroup 5 0x1e0038009800600140058b2c800f001400480072372000a003c00f006a001c001800500bd003e0018225006d001e0038003000a4acc0078003000a012a007c003044a2cf43d087c70f3e3fdc3d182d7000e01bc39b8847068a08541674007800600c417a8ce305a21d941278b85044a1d8c08a80050002002400f806f00d6096c08b8e131a4e3f2467a80450dde033436686948007003c003800500160004008800300320074009817f1ee6342463f80151eee00f40a9401596fe05946fa8225022a2b0c7bc8f5d1976480a008c00500163dcc0038005001208940188f6700de1cdc3d790051ef1003e002800f02823d3a007c005000e002c7b982250022102c9018f78801b05047004007800a002c0008009001e00d40068f671ee608945cc801d171a01b4003879b0412093c00b803f04b63ddc29f8f75244e1fbc3fb870f0e1a18f2006c00f006a0014005800100123dcc7b38e51044a005468481411e9e102c0068025005631fc6fa80b100a2118c3d388732245003600580051ee6000400a8d0902823d3c2058009044a0fac00d823b086e2584006401b9ece3dcc11281411e9e102c8ff8f75019a008a00ac00500123d9c037800b1ee6089401a800100322dec12c879d0eca2dbc3dd8ff905d609d419e80150066045c0818f74801f00140058001001e00447ae801701aa3dda00bcb99003a2e340368f7302aa054c013824f04b231fc89c8d088023001408c400f800a00247b340058d1200bc00b81070022002c0008005161e1a0427b9281001e00740188c8700de006c02b8d10800b005c01781070022002c00086811f02001400e802c800b1a047c082250d0200c40028f57108a006400990910a9213dc08a800517362e7461b8ccd02be101455b87f50ff21fec41f880b104a17e42fd901b00721344258851f08ce02aa00bc017204e1a0406740178022041c0178017000200a4940801d00620552014c11502ca42743408029019e409a014c031022a001434080650032004c7ab803b00523e7c6434029986e00a4666403b80da0194009801902a6093c01d402f8d12041c008800b000200bc5878841006a01bc2a492cf003a00fa017c1070022002c0008b0f005e1a049578f65108200740378549007e009c8768c86807f089439b873120461e8c3d7878108c608248b382750486412c05e403b98f644e4682402f961e01bc0028f4b01aa3d540a9815d049e4b2c7a9402d89ee00d4112806b0e5602446c8935120061dac13a824308c602f40df817701ee049a014c41d238a098a011c16100660e7404040118d12050402c8023002e1a047ab8011006201bc39b87af23ca) (q (ReplayFast.packedGroup 2 0x2c92001c00300022bc2001cecf000300240038013003a006401080050002000c005800d001e050402a8d16801f0504644400b82ca08945c580ef01da30bc7008cc702be101420e8e0d24063882001c117000e0084001800500161a0c0a08f9c8017007434192bb05ea2c5c3d587ad1fee1f1c5888203059d) (ReplayFast.packedGroup 0 0x49d2186000c34480030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36477 : (runProg 6 (evenMask 217) (s36477,get4 s36477 0) p36477).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 58] [15] 0 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6693 := (m.poolC false [54, 58] [15] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h9 h21 h50 h57 h66 h67 h69 h82 h83 h85 h89 h102 h105 h114 h117 h122 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have good : Claims4 f s36477 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3654,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z895,(R Z4554 u102 102),Z895,Z895⟩,⟨(R Z1815 u67 67),(R Z6724 u105 105),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2664,(R Z7250 u105 105),Z2664,Z2664⟩⟩,⟨⟨Z265,Z3868,Z265,Z265⟩,⟨(R u21 Z1161 21),(R Z4804 u102 102),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2010,(R Z6833 u89 89),Z2010,Z2010⟩,⟨(R u57 (R u49 Z2907 49) 57),(R (R Z7404 u82 82) u105 105),(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨(R Z484 u9 9),Z4148,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1381,Z5228,Z1381,Z1381⟩,⟨Z2214,(R (R Z6969 u83 83) u123 123),Z2214,Z2214⟩,⟨Z3228,(R (R Z7555 u82 82) u123 123),Z3228,Z3228⟩⟩,⟨⟨Z648,(R Z4334 u102 102),Z648,Z648⟩,⟨(R u96 Z1561 96),Z6035,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2390 112),(R Z7123 u89 89),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3446,(R (R Z7721 u89 89) u123 123),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3699,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z991,(R Z4600 u102 102),Z991,Z991⟩,⟨Z1851,Z6748,Z1851,Z1851⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7276 u105 105) u123 123),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z314,Z3976,Z314,Z314⟩,⟨(R u32 Z1209 32),Z5007,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2028,Z6869,Z2028,Z2028⟩,⟨(R u57 Z3003 57),Z7445,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z530,Z4184,Z530,Z530⟩,⟨(R u32 Z1430 32),Z5271,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2255 48),(R Z7002 u105 105),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7593 u83 83),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z693,(R Z4388 u102 102),Z693,Z693⟩,⟨(R u96 Z1602 96),(R Z6267 u105 105),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2431 112),Z7148,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3493,(R Z7757 u123 123),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z159,Z3761,Z159,Z159⟩,⟨(R Z1041 u82 82),Z4652,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1873,Z6769,Z1873,Z1873⟩,⟨Z2820,(R Z7323 u83 83),Z2820,Z2820⟩⟩,⟨⟨Z354,Z4038,Z354,Z354⟩,⟨(R u96 Z1245 96),Z5077,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),Z6907,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3105,(R (R Z7491 u82 82) u83 83),Z3105,Z3105⟩⟩,⟨⟨Z586,Z4228,Z586,Z586⟩,⟨(R u21 Z1480 21),Z5495,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2302,(R Z7032 u123 123),Z2302,Z2302⟩,⟨Z3335,(R (R Z7621 u83 83) u123 123),Z3335,Z3335⟩⟩,⟨⟨Z735,Z4450,Z735,Z735⟩,⟨(R u96 Z1645 96),(R (R Z6506 u89 89) u105 105),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2467 48),(R Z7181 u105 105),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3525,(R Z7789 u123 123),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3826,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨Z1114,Z4702,Z1114,Z1114⟩,⟨Z1950,(R (R Z6804 u82 82) u123 123),Z1950,Z1950⟩,⟨Z2864,(R Z7363 u105 105),Z2864,Z2864⟩⟩,⟨⟨Z400,Z4090,Z400,Z400⟩,⟨(R Z1330 u58 58),Z5152,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u122 Z2176 122),Z6945,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7529 u82 82) u123 123),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z616,Z4276,Z616,Z616⟩,⟨(R u32 Z1523 32),Z5746,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2348,(R Z7090 u82 82),Z2348,Z2348⟩,⟨Z3397,(R Z7700 u89 89),Z3397,Z3397⟩⟩,⟨⟨Z768,Z4502,Z768,Z768⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6665 u123 123),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u113 Z2520 113),(R Z7211 u82 82),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3616,(R (R Z7832 u105 105) u123 123),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3663,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z906 u17 17) u50 50),Z4566,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1820,(R Z6729 u123 123),Z1820,Z1820⟩,⟨Z2674,(R Z7255 u123 123),Z2674,Z2674⟩⟩,⟨⟨Z287,Z3876,Z287,Z287⟩,⟨Z1173,Z4863,Z1173,Z1173⟩,⟨Z2016,(R Z6841 u105 105),Z2016,Z2016⟩,⟨(R u57 (R u49 Z2913 49) 57),(R Z7415 u83 83),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨Z504,(R Z4156 u102 102),Z504,Z504⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),Z5241,(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨(R Z2237 u105 105),(R (R Z6985 u89 89) u105 105),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3235,(R (R Z7562 u82 82) u123 123),Z3235,Z3235⟩⟩,⟨⟨(R Z665 u69 69),Z4346,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1574 32),Z6134,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2403 48),(R Z7130 u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3455,(R (R Z7728 u89 89) u123 123),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1001,(R Z4614 u102 102),Z1001,Z1001⟩,⟨Z1856,(R Z6753 u89 89),Z1856,Z1856⟩,⟨(R (R Z2782 u114 114) u117 117),(R Z7288 u123 123),(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z323,Z3990,Z323,Z323⟩,⟨(R u32 Z1216 32),Z5058,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2035 48),(R Z6887 u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u57 Z3011 57),Z7453,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z536 u9 9),Z4196,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1444 96),Z5293,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2269 112),Z7011,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3317,(R Z7601 u83 83),Z3317,Z3317⟩⟩,⟨⟨Z702,Z4402,Z702,Z702⟩,⟨(R u96 Z1606 96),(R Z6307 u89 89),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2435 112),(R (R Z7156 u105 105) u123 123),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3500,(R Z7769 u105 105),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z165,Z3793,Z165,Z165⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4666,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6773,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2830,(R (R Z7330 u83 83) u123 123),Z2830,Z2830⟩⟩,⟨⟨Z378,Z4054,Z378,Z378⟩,⟨(R u57 Z1258 57),Z5110,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2084,Z6912,Z2084,Z2084⟩,⟨(R u57 Z3112 57),(R (R Z7497 u82 82) u83 83),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z591,Z4236,Z591,Z591⟩,⟨(R u21 Z1486 21),Z5583,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2313,(R Z7054 u82 82),Z2313,Z2313⟩,⟨Z3357,(R Z7629 u83 83),Z3357,Z3357⟩⟩,⟨⟨Z739,Z4466,Z739,Z739⟩,⟨(R u96 Z1650 96),(R Z6519 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),Z7192,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3560,(R Z7798 u105 105),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3830,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4718,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z1989,(R Z6809 u83 83),Z1989,Z1989⟩,⟨Z2869,Z7371,Z2869,Z2869⟩⟩,⟨⟨Z405,Z4106,Z405,Z405⟩,⟨(R (R Z1354 u82 82) u89 89),Z5167,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2180,(R Z6951 u82 82),Z2180,Z2180⟩,⟨(R Z3181 u58 58),(R Z7535 u82 82),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z622,Z4286,Z622,Z622⟩,⟨(R u32 Z1533 32),(R Z5800 u102 102),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),(R Z7097 u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3418,(R Z7706 u89 89),Z3418,Z3418⟩⟩,⟨⟨Z774,Z4514,Z774,Z774⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),Z6698,(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨(R u113 Z2613 113),(R Z7221 u83 83),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3672,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z942,Z4578,Z942,Z942⟩,⟨Z1834,(R Z6737 u89 89),Z1834,Z1834⟩,⟨(R Z2678 u114 114),(R Z7263 u123 123),(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),Z3880,(R (R (R Z298 u66 66) u69 69) u102 102),(R (R (R Z298 u66 66) u69 69) u102 102)⟩,⟨(R (R Z1196 u83 83) u85 85),Z4924,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2020,(R Z6849 u105 105),Z2020,Z2020⟩,⟨(R u122 Z2991 122),(R Z7434 u89 89),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R Z510 u66 66),Z4164,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1413,(R Z5259 u102 102),Z1413,Z1413⟩,⟨(R (R Z2241 u105 105) u123 123),(R (R Z6990 u89 89) u123 123),(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,⟨Z3253,(R (R (R Z7581 u83 83) u89 89) u105 105),Z3253,Z3253⟩⟩,⟨⟨(R Z670 u69 69),Z4362,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1578 32),(R Z6162 u123 123),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2407 48),(R Z7135 u123 123),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3462,(R Z7741 u105 105),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1015,Z4626,Z1015,Z1015⟩,⟨Z1863,Z6758,Z1863,Z1863⟩,⟨Z2795,(R Z7305 u123 123),Z2795,Z2795⟩⟩,⟨⟨Z336,Z4006,Z336,Z336⟩,⟨(R u96 Z1229 96),(R Z5064 u102 102),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2044 48),(R Z6894 u105 105),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3052,Z7463,Z3052,Z3052⟩⟩,⟨⟨Z548,Z4210,Z548,Z548⟩,⟨(R u96 Z1451 96),Z5306,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2279 112),(R Z7018 u105 105),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3323,(R Z7608 u83 83),Z3323,Z3323⟩⟩,⟨⟨Z714,Z4418,Z714,Z714⟩,⟨(R u32 Z1631 32),Z6347,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2457 48),Z7163,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3506,Z7775,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z187,Z3810,Z187,Z187⟩,⟨(R u21 Z1096 21),Z4678,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1925,(R (R Z6793 u82 82) u83 83),Z1925,Z1925⟩,⟨(R Z2835 u117 117),(R (R Z7346 u89 89) u105 105),(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z383,Z4066,Z383,Z383⟩,⟨Z1307,Z5138,Z1307,Z1307⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6925 u105 105),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3134,(R (R Z7516 u82 82) u89 89),Z3134,Z3134⟩⟩,⟨⟨Z599,Z4248,Z599,Z599⟩,⟨(R (R Z1513 u85 85) u89 89),Z5666,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2319,Z7064,Z2319,Z2319⟩,⟨Z3380,(R Z7691 u89 89),Z3380,Z3380⟩⟩,⟨⟨Z748,(R Z4478 u102 102),Z748,Z748⟩,⟨(R u96 Z1658 96),(R Z6529 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2478 112),Z7198,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3572,(R Z7806 u123 123),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z247,Z3858,Z247,Z247⟩,⟨(R (R Z1146 u82 82) u85 85),Z4732,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨Z1996,(R Z6813 u83 83),Z1996,Z1996⟩,⟨Z2882,(R (R Z7381 u105 105) u123 123),Z2882,Z2882⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4122,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨Z1371,Z5184,Z1371,Z1371⟩,⟨Z2189,(R (R Z6957 u82 82) u123 123),Z2189,Z2189⟩,⟨(R u122 Z3190 122),(R Z7542 u82 82),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩,⟨⟨Z633,Z4302,Z633,Z633⟩,⟨(R u96 Z1547 96),Z5951,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),(R Z7102 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3430,(R Z7711 u89 89),Z3430,Z3430⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4530,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1774,Z6715,Z1774,Z1774⟩,⟨Z2646,(R Z7239 u89 89),Z2646,Z2646⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3682,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z960 u17 17) u51 51),Z4588,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1846,Z6742,Z1846,Z1846⟩,⟨Z2750,(R Z7270 u123 123),Z2750,Z2750⟩⟩,⟨⟨Z305,Z3884,Z305,Z305⟩,⟨(R (R Z1200 u83 83) u85 85),Z4962,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨Z2024,Z6857,Z2024,Z2024⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),(R Z7439 u89 89),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨Z518,Z4172,Z518,Z518⟩,⟨(R u32 Z1420 32),Z5264,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2248 48),Z6995,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7586 u83 83) u89 89) u123 123),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z678,Z4378,Z678,Z678⟩,⟨(R u32 Z1582 32),Z6202,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2411 48),(R Z7143 u123 123),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3467,(R Z7748 u105 105),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z146,Z3756,Z146,Z146⟩,⟨(R (R Z1037 u82 82) u83 83),Z4638,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z1868,Z6764,Z1868,Z1868⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7313 u82 82) u105 105),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4022,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1238 96),Z5069,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),Z6902,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 Z3092 122),(R Z7473 u105 105),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R Z562 u67 67),(R Z4218 u102 102),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1458 96),Z5450,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2286 112),(R Z7025 u123 123),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3327,(R (R (R Z7616 u83 83) u105 105) u123 123),Z3327,Z3327⟩⟩,⟨⟨Z720,(R Z4434 u102 102),Z720,Z720⟩,⟨(R u32 Z1638 32),(R (R Z6441 u83 83) u123 123),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2461 48),(R Z7175 u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3519,(R Z7781 u105 105),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3820,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u21 Z1101 21),Z4690,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1934,(R Z6798 u82 82),Z1934,Z1934⟩,⟨Z2840,(R (R Z7351 u89 89) u123 123),Z2840,Z2840⟩⟩,⟨⟨Z391,Z4078,Z391,Z391⟩,⟨Z1321,Z5144,Z1321,Z1321⟩,⟨Z2145,Z6938,Z2145,Z2145⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7523 u82 82),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z606,Z4262,Z606,Z606⟩,⟨Z1519,Z5733,Z1519,Z1519⟩,⟨Z2335,(R (R Z7082 u82 82) u83 83),Z2335,Z2335⟩,⟨Z3392,(R Z7696 u89 89),Z3392,Z3392⟩⟩,⟨⟨Z763,Z4490,Z763,Z763⟩,⟨Z1712,(R Z6629 u105 105),Z1712,Z1712⟩,⟨(R u112 Z2485 112),(R Z7205 u82 82),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3591,(R Z7819 u105 105),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z259,Z3862,Z259,Z259⟩,⟨(R u21 Z1151 21),Z4763,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2004,(R Z6829 u89 89),Z2004,Z2004⟩,⟨Z2890,(R Z7393 u123 123),Z2890,Z2890⟩⟩,⟨⟨Z472,Z4134,Z472,Z472⟩,⟨Z1376,Z5203,Z1376,Z1376⟩,⟨Z2205,(R (R Z6964 u83 83) u105 105),Z2205,Z2205⟩,⟨(R u122 Z3203 122),(R (R (R Z7550 u82 82) u105 105) u123 123),(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩,⟨⟨(R Z640 u9 9),Z4318,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1557 96),Z6014,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2377 112),(R Z7119 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3436,(R (R (R Z7716 u89 89) u105 105) u123 123),Z3436,Z3436⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4542,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1791 u33 33) u51 51),(R Z6720 u89 89),(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7246 u89 89) u123 123),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3656,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z900,(R Z4556 u102 102),Z900,Z900⟩,⟨(R Z1817 u67 67),Z6725,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2671,Z7251,Z2671,Z2671⟩⟩,⟨⟨Z267,Z3873,Z267,Z267⟩,⟨(R u21 Z1164 21),Z4819,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2013,(R Z6834 u89 89),Z2013,Z2013⟩,⟨(R u57 (R u49 Z2908 49) 57),(R Z7406 u82 82),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨Z497,Z4150,Z497,Z497⟩,⟨Z1383,Z5230,Z1383,Z1383⟩,⟨Z2224,(R Z6982 u89 89),Z2224,Z2224⟩,⟨Z3232,(R Z7557 u82 82),Z3232,Z3232⟩⟩,⟨⟨Z651,(R Z4336 u102 102),Z651,Z651⟩,⟨Z1570,(R Z6075 u105 105),Z1570,Z1570⟩,⟨(R Z2399 u102 102),(R Z7124 u89 89),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3451,(R Z7723 u89 89),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3701,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z992,(R Z4602 u102 102),Z992,Z992⟩,⟨Z1852,Z6749,Z1852,Z1852⟩,⟨(R (R Z2759 u50 50) u53 53),Z7279,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z317,Z3978,Z317,Z317⟩,⟨(R u32 Z1210 32),Z5014,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2029,Z6870,Z2029,Z2029⟩,⟨Z3005,(R Z7446 u105 105),Z3005,Z3005⟩⟩,⟨⟨Z531,Z4186,Z531,Z531⟩,⟨(R u32 Z1431 32),Z5272,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2259 48),Z7004,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7595 u83 83) u123 123),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z694,Z4390,Z694,Z694⟩,⟨(R u96 Z1603 96),Z6269,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2432 112),(R Z7150 u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3495,(R Z7761 u123 123),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z160,Z3762,Z160,Z160⟩,⟨(R u21 Z1044 21),Z4654,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1880,Z6770,Z1880,Z1880⟩,⟨Z2821,(R (R Z7325 u83 83) u105 105),Z2821,Z2821⟩⟩,⟨⟨Z374,Z4042,Z374,Z374⟩,⟨(R u96 Z1247 96),Z5083,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2074 112),Z6908,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u57 Z3106 57),(R (R (R Z7494 u82 82) u83 83) u105 105),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z587,Z4230,Z587,Z587⟩,⟨(R u21 Z1481 21),Z5525,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2304,Z7045,Z2304,Z2304⟩,⟨Z3337,(R Z7623 u83 83),Z3337,Z3337⟩⟩,⟨⟨Z736,Z4454,Z736,Z736⟩,⟨(R u96 Z1646 96),(R (R Z6507 u89 89) u105 105),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2471 48),Z7184,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3531,(R Z7792 u123 123),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3827,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1121,Z4706,Z1121,Z1121⟩,⟨Z1977,(R Z6805 u82 82),Z1977,Z1977⟩,⟨Z2865,Z7364,Z2865,Z2865⟩⟩,⟨⟨Z401,Z4094,Z401,Z401⟩,⟨(R Z1333 u58 58),(R Z5158 u102 102),(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2177,(R (R Z6948 u82 82) u89 89),Z2177,Z2177⟩,⟨Z3158,(R (R Z7532 u82 82) u105 105),Z3158,Z3158⟩⟩,⟨⟨Z617,(R Z4278 u102 102),Z617,Z617⟩,⟨(R u32 Z1530 32),(R Z5757 u102 102),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2349 48),(R Z7091 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3399,(R Z7701 u89 89),Z3399,Z3399⟩⟩,⟨⟨Z769,Z4506,Z769,Z769⟩,⟨(R (R Z1737 u33 33) u50 50),Z6670,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u117 117) u121 121),(R (R Z7216 u83 83) u89 89),(R (R (R (R u113 Z2521 113) u114 114) u117 117) u121 121),(R (R (R (R u113 Z2521 113) u114 114) u117 117) u121 121)⟩,⟨Z3617,(R Z7835 u123 123),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3665,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z907 u17 17) u50 50),Z4568,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1821,Z6732,Z1821,Z1821⟩,⟨(R Z2675 u114 114),Z7256,(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z3877,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1184,Z4904,Z1184,Z1184⟩,⟨Z2017,Z6842,Z2017,Z2017⟩,⟨(R u122 Z2984 122),(R (R Z7416 u83 83) u105 105),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨(R Z506 u66 66),Z4158,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R (R Z1409 u89 89) u123 123),Z5242,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R (R Z2238 u105 105) u123 123),(R Z6986 u89 89),(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,⟨Z3236,(R (R Z7578 u83 83) u89 89),Z3236,Z3236⟩⟩,⟨⟨(R Z666 u69 69),Z4350,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1575 32),(R Z6142 u105 105),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2404 48),Z7131,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3456,(R (R Z7732 u89 89) u123 123),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3710,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1005,(R Z4616 u102 102),Z1005,Z1005⟩,⟨Z1857,Z6754,Z1857,Z1857⟩,⟨(R (R (R Z2783 u102 102) u114 114) u117 117),(R Z7294 u83 83),(R (R (R Z2783 u102 102) u114 114) u117 117),(R (R (R Z2783 u102 102) u114 114) u117 117)⟩⟩,⟨⟨Z326,Z3994,Z326,Z326⟩,⟨(R u32 Z1218 32),Z5059,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2038 48),(R Z6888 u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z3012 57),(R Z7454 u105 105),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z538 u9 9),Z4198,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1445 96),Z5303,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2273 112),(R Z7014 u123 123),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3319,(R (R Z7603 u83 83) u123 123),Z3319,Z3319⟩⟩,⟨⟨Z703,Z4406,Z703,Z703⟩,⟨(R u96 Z1607 96),(R Z6342 u123 123),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2436 112),Z7158,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3501,Z7770,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z184,Z3794,Z184,Z184⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4668,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨(R (R Z1919 u69 69) u102 102),(R Z6777 u123 123),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨Z2831,(R Z7343 u89 89),Z2831,Z2831⟩⟩,⟨⟨Z379,Z4058,Z379,Z379⟩,⟨(R u57 Z1261 57),Z5116,(R u57 Z1261 57),(R u57 Z1261 57)⟩,⟨(R u57 Z2086 57),Z6913,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3115,(R (R (R Z7499 u82 82) u83 83) u123 123),Z3115,Z3115⟩⟩,⟨⟨Z593,Z4238,Z593,Z593⟩,⟨Z1489,Z5592,Z1489,Z1489⟩,⟨Z2314,Z7059,Z2314,Z2314⟩,⟨Z3359,(R Z7688 u89 89),Z3359,Z3359⟩⟩,⟨⟨Z740,Z4470,Z740,Z740⟩,⟨(R u96 Z1652 96),(R (R Z6525 u89 89) u123 123),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2475 112),Z7194,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3563,(R Z7799 u105 105),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3831,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4722,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1990,(R Z6810 u83 83),Z1990,Z1990⟩,⟨Z2872,(R Z7375 u123 123),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z434 65),Z4110,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,Z5173,Z1360,Z1360⟩,⟨(R u122 Z2181 122),(R (R Z6952 u82 82) u105 105),(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨Z3182,(R (R Z7537 u82 82) u123 123),Z3182,Z3182⟩⟩,⟨⟨Z626,Z4290,Z626,Z626⟩,⟨(R u32 Z1534 32),Z5879,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2359 48),(R Z7098 u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3424,(R Z7707 u89 89),Z3424,Z3424⟩⟩,⟨⟨Z775,(R Z4518 u102 102),Z775,Z775⟩,⟨Z1765,(R Z6710 u123 123),Z1765,Z1765⟩,⟨(R (R Z2626 u83 83) u123 123),(R Z7223 u83 83),(R (R Z2626 u83 83) u123 123),(R (R Z2626 u83 83) u123 123)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3674,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z944,Z4582,Z944,Z944⟩,⟨Z1840,Z6738,Z1840,Z1840⟩,⟨Z2734,(R Z7265 u105 105),Z2734,Z2734⟩⟩,⟨⟨(R (R Z299 u66 66) u102 102),Z3881,(R (R Z299 u66 66) u102 102),(R (R Z299 u66 66) u102 102)⟩,⟨(R (R Z1197 u83 83) u85 85),Z4926,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨Z2021,Z6850,Z2021,Z2021⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),(R Z7435 u89 89),(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨(R Z511 u66 66),Z4166,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R u32 Z1414 32),Z5260,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2242,(R Z6991 u89 89),Z2242,Z2242⟩,⟨(R Z3260 u123 123),(R (R Z7582 u83 83) u89 89),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z671,Z4366,Z671,Z671⟩,⟨(R u32 Z1579 32),(R Z6183 u83 83),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2408 48),(R Z7138 u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3463,Z7743,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3733,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1034,Z4628,Z1034,Z1034⟩,⟨Z1864,Z6759,Z1864,Z1864⟩,⟨Z2796,(R (R Z7307 u82 82) u83 83),Z2796,Z2796⟩⟩,⟨⟨Z346,Z4010,Z346,Z346⟩,⟨(R u96 Z1232 96),Z5065,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),Z6896,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3075 u58 58),Z7467,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z557,Z4212,Z557,Z557⟩,⟨(R u96 Z1452 96),Z5333,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2280 112),(R (R Z7020 u105 105) u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3324,(R (R Z7610 u83 83) u123 123),Z3324,Z3324⟩⟩,⟨⟨Z715,Z4422,Z715,Z715⟩,⟨(R u32 Z1632 32),(R (R Z6351 u82 82) u83 83),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2458 48),(R Z7165 u123 123),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3510,(R Z7776 u105 105),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3813,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u21 Z1098 21),Z4682,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1929,(R (R Z6795 u82 82) u89 89),Z1929,Z1929⟩,⟨(R Z2836 u117 117),(R Z7347 u89 89),(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z385,Z4068,Z385,Z385⟩,⟨Z1309,(R Z5139 u102 102),Z1309,Z1309⟩,⟨Z2136,(R Z6930 u123 123),Z2136,Z2136⟩,⟨Z3135,(R (R Z7517 u82 82) u89 89),Z3135,Z3135⟩⟩,⟨⟨Z600,Z4250,Z600,Z600⟩,⟨(R (R Z1514 u85 85) u89 89),Z5712,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2329,(R Z7066 u123 123),Z2329,Z2329⟩,⟨Z3384,(R Z7692 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z749,(R Z4480 u102 102),Z749,Z749⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6561 u123 123),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2480 112),Z7201,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3575,Z7808,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z250,Z3859,Z250,Z250⟩,⟨(R Z1147 u82 82),Z4744,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z1997,(R Z6814 u83 83),Z1997,Z1997⟩,⟨Z2885,(R Z7386 u123 123),Z2885,Z2885⟩⟩,⟨⟨Z459,Z4124,Z459,Z459⟩,⟨Z1373,Z5185,Z1373,Z1373⟩,⟨Z2197,(R Z6958 u82 82),Z2197,Z2197⟩,⟨(R u122 Z3191 122),(R Z7545 u82 82),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨Z634,Z4306,Z634,Z634⟩,⟨(R u96 Z1548 96),Z5955,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2363 48),(R Z7103 u83 83),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3432,(R (R Z7712 u89 89) u105 105),Z3432,Z3432⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4534,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1783,Z6716,Z1783,Z1783⟩,⟨Z2647,(R Z7240 u89 89),Z2647,Z2647⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3684,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z962 u17 17) u51 51),(R Z4590 u102 102),(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1847,Z6743,Z1847,Z1847⟩,⟨Z2754,Z7271,Z2754,Z2754⟩⟩,⟨⟨Z308,Z3885,Z308,Z308⟩,⟨Z1201,Z4972,Z1201,Z1201⟩,⟨Z2025,(R Z6863 u105 105),Z2025,Z2025⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),(R Z7440 u89 89),(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨Z519,Z4174,Z519,Z519⟩,⟨(R u32 Z1424 32),Z5265,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2249 48),Z6996,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7589 u83 83),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z679,Z4382,Z679,Z679⟩,⟨(R u96 Z1599 96),(R Z6225 u123 123),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2428 112),(R Z7145 u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3488,(R Z7750 u105 105),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z150,Z3758,Z150,Z150⟩,⟨(R (R Z1038 u82 82) u83 83),Z4642,(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z1869,(R Z6765 u82 82),Z1869,Z1869⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7314 u82 82),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z351 u67 67),Z4026,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1241 96),Z5070,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),(R Z6903 u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 Z3093 122),Z7482,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨(R Z564 u67 67),(R Z4220 u102 102),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1463,(R Z5455 u102 102),Z1463,Z1463⟩,⟨(R u112 Z2287 112),Z7027,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3328,(R (R Z7617 u83 83) u105 105),Z3328,Z3328⟩⟩,⟨⟨Z721,Z4438,Z721,Z721⟩,⟨(R u32 Z1642 32),(R Z6501 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2462 48),(R Z7177 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3521,Z7782,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3821,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u21 Z1102 21),Z4692,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1937,(R (R Z6799 u82 82) u105 105),Z1937,Z1937⟩,⟨Z2841,Z7353,Z2841,Z2841⟩⟩,⟨⟨Z392,Z4080,Z392,Z392⟩,⟨Z1324,Z5145,Z1324,Z1324⟩,⟨Z2154,(R Z6939 u105 105),Z2154,Z2154⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7525 u82 82),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨Z611,Z4266,Z611,Z611⟩,⟨(R u32 Z1520 32),Z5743,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2337,(R Z7085 u82 82),Z2337,Z2337⟩,⟨Z3393,(R Z7697 u89 89),Z3393,Z3393⟩⟩,⟨⟨Z764,Z4492,Z764,Z764⟩,⟨Z1723,(R (R Z6645 u105 105) u123 123),Z1723,Z1723⟩,⟨(R u112 Z2487 112),(R (R Z7208 u82 82) u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3613,(R (R Z7821 u105 105) u123 123),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z261,Z3863,Z261,Z261⟩,⟨Z1155,Z4768,Z1155,Z1155⟩,⟨Z2006,(R Z6830 u89 89),Z2006,Z2006⟩,⟨Z2891,(R Z7397 u123 123),Z2891,Z2891⟩⟩,⟨⟨Z475,Z4138,Z475,Z475⟩,⟨Z1377,Z5211,Z1377,Z1377⟩,⟨Z2208,(R Z6965 u83 83),Z2208,Z2208⟩,⟨Z3208,(R (R Z7551 u82 82) u105 105),Z3208,Z3208⟩⟩,⟨⟨(R Z643 u9 9),Z4322,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1558 96),(R Z6022 u123 123),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2378 112),(R Z7120 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3437,(R (R Z7717 u89 89) u105 105),Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4546,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1797,Z6721,Z1797,Z1797⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7247 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3660,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z904 u17 17),Z4558,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1818,Z6726,Z1818,Z1818⟩,⟨Z2672,Z7252,Z2672,Z2672⟩⟩,⟨⟨Z270,Z3874,Z270,Z270⟩,⟨Z1166,Z4854,Z1166,Z1166⟩,⟨Z2014,(R Z6835 u89 89),Z2014,Z2014⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7410 u82 82),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z498,Z4152,Z498,Z498⟩,⟨Z1385,Z5235,Z1385,Z1385⟩,⟨Z2233,(R Z6983 u89 89),Z2233,Z2233⟩,⟨Z3233,(R (R Z7559 u82 82) u123 123),Z3233,Z3233⟩⟩,⟨⟨Z654,Z4338,Z654,Z654⟩,⟨Z1572,(R Z6118 u83 83),Z1572,Z1572⟩,⟨Z2401,(R (R Z7126 u89 89) u123 123),Z2401,Z2401⟩,⟨Z3452,(R (R Z7725 u89 89) u123 123),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3703,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z993,(R Z4606 u102 102),Z993,Z993⟩,⟨Z1853,(R Z6750 u82 82),Z1853,Z1853⟩,⟨Z2775,Z7283,Z2775,Z2775⟩⟩,⟨⟨Z320,Z3982,Z320,Z320⟩,⟨(R u32 Z1212 32),Z5055,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2030,(R Z6872 u123 123),Z2030,Z2030⟩,⟨Z3006,Z7448,Z3006,Z3006⟩⟩,⟨⟨(R Z533 u9 9),Z4190,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u32 Z1432 32),(R Z5280 u102 102),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2260 48),(R Z7007 u123 123),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7598 u83 83) u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z695,Z4394,Z695,Z695⟩,⟨(R u96 Z1604 96),(R Z6285 u123 123),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2433 112),(R Z7152 u105 105),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3496,Z7762,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z161,Z3763,Z161,Z161⟩,⟨(R u21 Z1045 21),Z4658,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R (R Z1894 u33 33) u53 53),Z6771,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2822,(R Z7326 u83 83),Z2822,Z2822⟩⟩,⟨⟨Z375,Z4046,Z375,Z375⟩,⟨Z1250,Z5097,Z1250,Z1250⟩,⟨(R u112 Z2076 112),Z6909,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3108,(R (R Z7495 u82 82) u83 83),Z3108,Z3108⟩⟩,⟨⟨Z588,Z4232,Z588,Z588⟩,⟨(R u21 Z1483 21),Z5537,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2310,(R Z7046 u105 105),Z2310,Z2310⟩,⟨Z3339,(R (R Z7625 u83 83) u123 123),Z3339,Z3339⟩⟩,⟨⟨Z737,Z4458,Z737,Z737⟩,⟨(R u96 Z1648 96),(R (R Z6508 u89 89) u105 105),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2472 112),(R Z7186 u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3542,(R Z7796 u123 123),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3828,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1137,Z4710,Z1137,Z1137⟩,⟨Z1978,(R (R Z6807 u83 83) u89 89),Z1978,Z1978⟩,⟨Z2866,(R Z7368 u123 123),Z2866,Z2866⟩⟩,⟨⟨Z403,Z4098,Z403,Z403⟩,⟨(R u122 Z1349 122),(R Z5160 u102 102),(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨(R u122 Z2178 122),(R Z6949 u82 82),(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R Z3179 u58 58),(R Z7533 u82 82),(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨Z618,(R Z4280 u102 102),Z618,Z618⟩,⟨(R u32 Z1531 32),(R Z5759 u102 102),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2350 48),(R (R Z7093 u82 82) u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3412,(R (R Z7703 u89 89) u123 123),Z3412,Z3412⟩⟩,⟨⟨Z772,Z4508,Z772,Z772⟩,⟨(R (R (R Z1761 u66 66) u102 102) u114 114),Z6686,(R (R (R Z1761 u66 66) u102 102) u114 114),(R (R (R Z1761 u66 66) u102 102) u114 114)⟩,⟨(R u113 Z2602 113),(R Z7217 u83 83),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3618,(R Z7838 u123 123),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3668,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R (R Z908 u17 17) u50 50),Z4570,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1822,(R Z6734 u82 82),Z1822,Z1822⟩,⟨(R Z2676 u114 114),(R Z7258 u105 105),(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),Z3878,(R (R (R Z295 u66 66) u69 69) u102 102),(R (R (R Z295 u66 66) u69 69) u102 102)⟩,⟨Z1194,Z4910,Z1194,Z1194⟩,⟨Z2018,Z6843,Z2018,Z2018⟩,⟨(R u122 Z2985 122),(R (R Z7421 u83 83) u123 123),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨(R Z507 u66 66),Z4160,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),Z5248,(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,⟨(R (R Z2239 u105 105) u123 123),(R Z6987 u89 89),(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,⟨Z3251,(R (R Z7579 u83 83) u89 89),Z3251,Z3251⟩⟩,⟨⟨(R Z668 u69 69),Z4354,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1576 32),Z6146,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2405 48),Z7132,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3458,(R Z7734 u105 105),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3715,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1010,(R Z4618 u102 102),Z1010,Z1010⟩,⟨Z1858,Z6755,Z1858,Z1858⟩,⟨(R (R (R Z2785 u102 102) u114 114) u117 117),(R Z7296 u89 89),(R (R (R Z2785 u102 102) u114 114) u117 117),(R (R (R Z2785 u102 102) u114 114) u117 117)⟩⟩,⟨⟨Z334,Z3998,Z334,Z334⟩,⟨(R u32 Z1219 32),Z5060,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2039 48),(R Z6890 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u57 Z3015 57),(R Z7459 u123 123),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z544,Z4202,Z544,Z544⟩,⟨(R u96 Z1446 96),Z5304,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2274 112),(R Z7016 u105 105),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3321,(R (R Z7605 u83 83) u105 105),Z3321,Z3321⟩⟩,⟨⟨Z704,Z4410,Z704,Z704⟩,⟨(R u96 Z1608 96),Z6345,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2437 112),Z7159,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3503,Z7771,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z185,Z3799,Z185,Z185⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4670,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R (R (R Z1920 u69 69) u102 102) u117 117),Z6778,(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R Z1920 u69 69) u102 102) u117 117)⟩,⟨Z2833,(R Z7344 u89 89),Z2833,Z2833⟩⟩,⟨⟨Z380,Z4062,Z380,Z380⟩,⟨(R u57 Z1267 57),Z5122,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨(R u57 Z2089 57),(R Z6915 u123 123),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3118 57),(R (R Z7513 u82 82) u89 89),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z594,Z4242,Z594,Z594⟩,⟨Z1502,Z5603,Z1502,Z1502⟩,⟨Z2315,Z7060,Z2315,Z2315⟩,⟨Z3372,(R Z7689 u89 89),Z3372,Z3372⟩⟩,⟨⟨Z746,Z4474,Z746,Z746⟩,⟨(R u96 Z1653 96),(R (R Z6526 u89 89) u123 123),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2476 112),(R Z7195 u105 105),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3564,(R (R Z7801 u105 105) u123 123),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3832,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R Z1144 u82 82) u85 85),Z4726,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨Z1992,(R (R Z6811 u83 83) u105 105),Z1992,Z1992⟩,⟨Z2876,(R Z7377 u105 105),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z437 65),Z4114,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1362,Z5176,Z1362,Z1362⟩,⟨(R u122 Z2182 122),(R Z6954 u82 82),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R Z3184 u58 58),(R (R Z7539 u82 82) u105 105),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨Z627,Z4294,Z627,Z627⟩,⟨(R u32 Z1535 32),Z5883,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),(R Z7099 u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3427,(R Z7708 u89 89),Z3427,Z3427⟩⟩,⟨⟨Z777,Z4522,Z777,Z777⟩,⟨Z1770,Z6713,Z1770,Z1770⟩,⟨Z2628,(R (R Z7225 u83 83) u123 123),Z2628,Z2628⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3675,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z953,Z4584,Z953,Z953⟩,⟨Z1843,Z6740,Z1843,Z1843⟩,⟨Z2748,Z7267,Z2748,Z2748⟩⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,⟨(R Z1198 u85 85),Z4932,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2022,Z6851,Z2022,Z2022⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),(R Z7436 u89 89),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z512,Z4168,Z512,Z512⟩,⟨(R u32 Z1418 32),Z5261,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u48 Z2243 48),Z6993,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3261,(R (R Z7583 u83 83) u89 89),Z3261,Z3261⟩⟩,⟨⟨Z676,Z4370,Z676,Z676⟩,⟨(R u32 Z1580 32),(R Z6189 u89 89),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2409 48),Z7140,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3464,(R Z7746 u123 123),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1035,Z4630,Z1035,Z1035⟩,⟨Z1865,Z6760,Z1865,Z1865⟩,⟨Z2797,(R (R Z7309 u82 82) u89 89),Z2797,Z2797⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R Z4014 u102 102),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1235 96),Z5066,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),Z6897,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3077,(R Z7468 u105 105),Z3077,Z3077⟩⟩,⟨⟨(R Z559 u67 67),Z4214,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1456 96),Z5368,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2281 112),Z7022,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3325,(R Z7611 u83 83),Z3325,Z3325⟩⟩,⟨⟨Z718,Z4426,Z718,Z718⟩,⟨(R u32 Z1633 32),(R (R Z6405 u83 83) u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2459 48),(R Z7168 u123 123),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3515,(R Z7777 u105 105),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3816,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u21 Z1099 21),Z4686,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1930,(R Z6796 u82 82),Z1930,Z1930⟩,⟨(R Z2837 u117 117),(R Z7348 u89 89),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z386,Z4070,Z386,Z386⟩,⟨Z1312,Z5141,Z1312,Z1312⟩,⟨Z2138,(R Z6932 u82 82),Z2138,Z2138⟩,⟨Z3141,(R (R (R Z7520 u82 82) u89 89) u123 123),Z3141,Z3141⟩⟩,⟨⟨Z601,Z4254,Z601,Z601⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z5720 u102 102),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2330,(R Z7075 u105 105),Z2330,Z2330⟩,⟨Z3385,(R Z7693 u89 89),Z3385,Z3385⟩⟩,⟨⟨Z761,Z4482,Z761,Z761⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6577,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2481 112),(R (R Z7202 u82 82) u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3578,Z7811,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z256,Z3860,Z256,Z256⟩,⟨Z1148,Z4751,Z1148,Z1148⟩,⟨Z2001,(R (R Z6816 u83 83) u123 123),Z2001,Z2001⟩,⟨Z2887,(R Z7390 u123 123),Z2887,Z2887⟩⟩,⟨⟨Z470,Z4126,Z470,Z470⟩,⟨Z1374,Z5186,Z1374,Z1374⟩,⟨Z2203,(R (R Z6960 u83 83) u89 89),Z2203,Z2203⟩,⟨Z3193,(R (R Z7547 u82 82) u105 105),Z3193,Z3193⟩⟩,⟨⟨Z638,Z4310,Z638,Z638⟩,⟨(R u96 Z1549 96),Z5963,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2364 48),(R (R Z7105 u83 83) u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3433,(R (R Z7713 u89 89) u105 105),Z3433,Z3433⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4536,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1788 u33 33) u51 51),(R Z6717 u82 82),(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨Z2648,(R (R Z7241 u89 89) u105 105),Z2648,Z2648⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3686,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,(R Z4594 u102 102),Z989,Z989⟩,⟨Z1848,Z6744,Z1848,Z1848⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7272 u105 105),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z309,Z3886,Z309,Z309⟩,⟨(R u32 Z1203 32),Z4979,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2026,(R Z6865 u105 105),Z2026,Z2026⟩,⟨(R u57 Z3000 57),(R (R Z7442 u89 89) u123 123),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z522,Z4178,Z522,Z522⟩,⟨(R u32 Z1425 32),Z5266,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2253 48),(R Z6999 u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7591 u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z680,Z4384,Z680,Z680⟩,⟨(R u96 Z1600 96),(R Z6227 u123 123),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2429 112),Z7146,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3489,(R (R Z7752 u105 105) u123 123),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z152,Z3759,Z152,Z152⟩,⟨(R (R Z1039 u82 82) u83 83),Z4646,(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z1870,(R Z6766 u83 83),Z1870,Z1870⟩,⟨Z2818,(R (R Z7318 u82 82) u123 123),Z2818,Z2818⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4030,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1242 96),Z5071,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2064 112),(R Z6904 u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 Z3094 122),(R Z7488 u123 123),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z565,Z4222,Z565,Z565⟩,⟨Z1466,Z5459,Z1466,Z1466⟩,⟨Z2292,(R Z7029 u123 123),Z2292,Z2292⟩,⟨Z3331,(R Z7618 u83 83),Z3331,Z3331⟩⟩,⟨⟨Z723,Z4442,Z723,Z723⟩,⟨(R u96 Z1643 96),(R Z6503 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2463 48),Z7179,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3522,(R Z7785 u123 123),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3823,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u21 Z1104 21),Z4694,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1943,(R Z6800 u82 82),Z1943,Z1943⟩,⟨Z2861,(R Z7355 u105 105),Z2861,Z2861⟩⟩,⟨⟨Z395,Z4082,Z395,Z395⟩,⟨Z1328,Z5146,Z1328,Z1328⟩,⟨(R Z2159 u58 58),Z6941,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R Z3154 u121 121),(R Z7526 u82 82),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z612,Z4270,Z612,Z612⟩,⟨(R u32 Z1521 32),Z5744,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2341,(R Z7086 u82 82),Z2341,Z2341⟩,⟨Z3394,(R (R Z7698 u89 89) u105 105),Z3394,Z3394⟩⟩,⟨⟨Z765,Z4494,Z765,Z765⟩,⟨Z1725,(R (R Z6646 u105 105) u123 123),Z1725,Z1725⟩,⟨(R u113 Z2513 113),(R Z7209 u82 82),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3614,(R (R Z7825 u105 105) u123 123),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z262,Z3864,Z262,Z262⟩,⟨(R u21 Z1159 21),Z4773,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2007,(R Z6831 u89 89),Z2007,Z2007⟩,⟨Z2892,(R (R Z7400 u82 82) u89 89),Z2892,Z2892⟩⟩,⟨⟨Z478,Z4142,Z478,Z478⟩,⟨Z1378,Z5217,Z1378,Z1378⟩,⟨Z2209,(R Z6966 u83 83),Z2209,Z2209⟩,⟨Z3211,(R Z7552 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R Z644 u9 9),Z4326,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1559 96),(R Z6023 u123 123),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2386 112),(R (R Z7121 u89 89) u105 105),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3439,(R Z7718 u89 89),Z3439,Z3439⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4548,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1813 u67 67),Z6722,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2659,Z7248,Z2659,Z2659⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3661,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R Z905 u17 17) u50 50),Z4562,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1819,Z6727,Z1819,Z1819⟩,⟨Z2673,Z7253,Z2673,Z2673⟩⟩,⟨⟨Z272,Z3875,Z272,Z272⟩,⟨Z1167,Z4861,Z1167,Z1167⟩,⟨Z2015,(R (R Z6837 u89 89) u123 123),Z2015,Z2015⟩,⟨(R u57 (R u49 Z2911 49) 57),(R (R Z7412 u83 83) u89 89),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z501,(R Z4154 u102 102),Z501,Z501⟩,⟨(R (R Z1407 u83 83) u89 89),Z5236,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R (R Z2236 u105 105) u123 123),(R Z6984 u89 89),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨Z3234,(R Z7560 u82 82),Z3234,Z3234⟩⟩,⟨⟨Z660,Z4342,Z660,Z660⟩,⟨(R u32 Z1573 32),Z6131,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2402 48),Z7129,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3454,(R Z7726 u89 89),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3706,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z999,(R Z4610 u102 102),Z999,Z999⟩,⟨Z1854,(R Z6751 u83 83),Z1854,Z1854⟩,⟨(R (R (R Z2781 u102 102) u114 114) u117 117),Z7286,(R (R (R Z2781 u102 102) u114 114) u117 117),(R (R (R Z2781 u102 102) u114 114) u117 117)⟩⟩,⟨⟨Z322,Z3986,Z322,Z322⟩,⟨(R u32 Z1215 32),Z5057,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2032 48),(R Z6879 u123 123),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3009,Z7452,Z3009,Z3009⟩⟩,⟨⟨(R Z534 u9 9),Z4194,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1440 96),Z5287,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2261 48),(R Z7009 u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7599 u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z697,Z4398,Z697,Z697⟩,⟨(R u96 Z1605 96),(R Z6306 u89 89),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2434 112),(R Z7154 u105 105),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3498,(R Z7764 u123 123),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z164,Z3764,Z164,Z164⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4662,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6772 u105 105),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2823,(R Z7328 u83 83),Z2823,Z2823⟩⟩,⟨⟨Z377,Z4050,Z377,Z377⟩,⟨Z1255,Z5104,Z1255,Z1255⟩,⟨(R Z2079 u102 102),(R Z6910 u105 105),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3109,(R (R Z7496 u82 82) u83 83),Z3109,Z3109⟩⟩,⟨⟨Z590,Z4234,Z590,Z590⟩,⟨(R u21 Z1484 21),Z5544,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2312,Z7049,Z2312,Z2312⟩,⟨Z3351,(R (R Z7628 u83 83) u123 123),Z3351,Z3351⟩⟩,⟨⟨Z738,Z4462,Z738,Z738⟩,⟨(R u96 Z1649 96),(R Z6517 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),(R Z7191 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3559,(R Z7797 u105 105),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3829,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1141,Z4714,Z1141,Z1141⟩,⟨Z1988,(R Z6808 u83 83),Z1988,Z1988⟩,⟨Z2867,(R Z7370 u105 105),Z2867,Z2867⟩⟩,⟨⟨Z404,Z4102,Z404,Z404⟩,⟨(R u122 Z1352 122),(R Z5163 u102 102),(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R u122 Z2179 122),(R Z6950 u82 82),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R Z3180 u58 58),(R Z7534 u82 82),(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩,⟨⟨Z621,Z4282,Z621,Z621⟩,⟨(R u32 Z1532 32),Z5764,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),(R (R Z7096 u83 83) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3417,(R (R Z7705 u89 89) u105 105),Z3417,Z3417⟩⟩,⟨⟨Z773,Z4510,Z773,Z773⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z6693 u123 123),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u113 Z2604 113),(R (R Z7220 u83 83) u105 105),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3619,(R Z7844 u123 123),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3670,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,Z4574,Z941,Z941⟩,⟨Z1828,(R Z6735 u83 83),Z1828,Z1828⟩,⟨(R Z2677 u114 114),Z7261,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),Z3879,(R (R (R Z296 u66 66) u69 69) u102 102),(R (R (R Z296 u66 66) u69 69) u102 102)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4916,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2019,Z6844,Z2019,Z2019⟩,⟨(R u122 Z2988 122),(R Z7422 u83 83),(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R Z509 u66 66),Z4162,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),Z5258,(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,⟨(R Z2240 u123 123),(R Z6988 u89 89),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3252,(R (R Z7580 u83 83) u89 89),Z3252,Z3252⟩⟩,⟨⟨(R Z669 u69 69),Z4358,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1577 32),Z6153,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2406 48),Z7133,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3460,(R Z7739 u123 123),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3716,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1014,Z4622,Z1014,Z1014⟩,⟨Z1860,(R Z6757 u105 105),Z1860,Z1860⟩,⟨Z2787,(R Z7300 u105 105),Z2787,Z2787⟩⟩,⟨⟨Z335,Z4002,Z335,Z335⟩,⟨(R u32 Z1221 32),Z5062,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2041 48),Z6891,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3018,Z7460,Z3018,Z3018⟩⟩,⟨⟨Z545,Z4206,Z545,Z545⟩,⟨(R u96 Z1450 96),Z5305,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2275 112),(R Z7017 u105 105),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3322,(R Z7607 u83 83),Z3322,Z3322⟩⟩,⟨⟨Z706,Z4414,Z706,Z706⟩,⟨(R u32 Z1629 32),Z6346,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2456 48),(R Z7161 u123 123),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3505,(R Z7774 u123 123),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z186,Z3800,Z186,Z186⟩,⟨Z1095,Z4674,Z1095,Z1095⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z6787,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R Z2834 u117 117),(R Z7345 u89 89),(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z382,Z4064,Z382,Z382⟩,⟨(R (R Z1275 u9 9) u17 17),Z5133,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u57 Z2095 57),Z6916,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3121,(R (R (R Z7515 u82 82) u89 89) u105 105),Z3121,Z3121⟩⟩,⟨⟨Z595,Z4246,Z595,Z595⟩,⟨Z1508,Z5658,Z1508,Z1508⟩,⟨Z2318,(R Z7061 u105 105),Z2318,Z2318⟩,⟨Z3378,(R (R Z7690 u89 89) u105 105),Z3378,Z3378⟩⟩,⟨⟨Z747,Z4476,Z747,Z747⟩,⟨(R u96 Z1655 96),(R (R Z6528 u89 89) u123 123),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2477 112),Z7197,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3566,Z7804,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3854,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R Z1145 u85 85),Z4730,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1993,(R Z6812 u83 83),Z1993,Z1993⟩,⟨Z2878,(R Z7379 u105 105),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z443 65),Z4118,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1368,Z5183,Z1368,Z1368⟩,⟨(R Z2184 u105 105),(R Z6955 u82 82),(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨(R u122 Z3189 122),(R Z7541 u82 82),(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩,⟨⟨Z628,Z4298,Z628,Z628⟩,⟨(R u96 Z1546 96),Z5887,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),(R Z7101 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3428,(R (R Z7710 u89 89) u123 123),Z3428,Z3428⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4526,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1772,Z6714,Z1772,Z1772⟩,⟨Z2645,(R Z7238 u89 89),Z2645,Z2645⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3680,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z959 u17 17) u51 51),Z4586,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1845,(R Z6741 u105 105),Z1845,Z1845⟩,⟨Z2749,Z7268,Z2749,Z2749⟩⟩,⟨⟨Z302,Z3883,Z302,Z302⟩,⟨(R Z1199 u83 83),Z4945,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2023,(R Z6856 u105 105),Z2023,Z2023⟩,⟨(R u122 (R Z2995 u121 121) 122),(R (R Z7437 u89 89) u105 105),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z517,Z4170,Z517,Z517⟩,⟨(R u32 Z1419 32),Z5263,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2247 48),(R Z6994 u105 105),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3262 u123 123),(R (R Z7584 u83 83) u89 89),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z677,Z4374,Z677,Z677⟩,⟨(R u32 Z1581 32),(R Z6191 u89 89),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2410 48),Z7141,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3465,Z7747,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3741,Z141,Z141⟩,⟨(R (R Z1036 u82 82) u83 83),Z4634,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1867,(R Z6762 u123 123),Z1867,Z1867⟩,⟨Z2807,(R Z7311 u82 82),Z2807,Z2807⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4018,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1236 96),Z5068,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),(R Z6899 u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3078 u58 58),(R (R Z7472 u105 105) u123 123),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨(R Z560 u67 67),Z4216,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1457 96),Z5432,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2285 112),Z7023,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3326,(R (R Z7614 u83 83) u105 105),Z3326,Z3326⟩⟩,⟨⟨Z719,Z4430,Z719,Z719⟩,⟨(R u32 Z1636 32),(R (R Z6407 u83 83) u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2460 48),(R Z7172 u123 123),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3517,(R (R Z7780 u105 105) u123 123),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3817,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u21 Z1100 21),Z4688,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1931,(R Z6797 u82 82),Z1931,Z1931⟩,⟨(R Z2839 u117 117),(R Z7349 u89 89),(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z389,Z4074,Z389,Z389⟩,⟨Z1315,Z5143,Z1315,Z1315⟩,⟨Z2141,(R Z6935 u89 89),Z2141,Z2141⟩,⟨Z3147,(R (R Z7521 u82 82) u89 89),Z3147,Z3147⟩⟩,⟨⟨Z605,Z4258,Z605,Z605⟩,⟨(R (R Z1518 u85 85) u89 89),Z5727,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2331,(R Z7080 u123 123),Z2331,Z2331⟩,⟨Z3388,(R (R Z7695 u89 89) u123 123),Z3388,Z3388⟩⟩,⟨⟨Z762,Z4486,Z762,Z762⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6593 u123 123),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2483 112),(R (R Z7204 u82 82) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3589,(R Z7813 u123 123),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z258,Z3861,Z258,Z258⟩,⟨(R u21 Z1149 21),Z4757,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2002,(R Z6817 u83 83),Z2002,Z2002⟩,⟨Z2888,Z7391,Z2888,Z2888⟩⟩,⟨⟨Z471,Z4130,Z471,Z471⟩,⟨Z1375,Z5197,Z1375,Z1375⟩,⟨Z2204,(R Z6963 u83 83),Z2204,Z2204⟩,⟨(R u122 Z3201 122),(R (R Z7548 u82 82) u105 105),(R u122 Z3201 122),(R u122 Z3201 122)⟩⟩,⟨⟨(R Z639 u9 9),Z4314,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1556 96),(R Z5979 u83 83),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2375 112),(R Z7118 u89 89),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3434,(R (R Z7714 u89 89) u105 105),Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4538,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1789 u33 33) u51 51),(R Z6718 u83 83),(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7244 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3688,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,(R Z4598 u102 102),Z990,Z990⟩,⟨Z1850,(R Z6746 u123 123),Z1850,Z1850⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7274 u105 105),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z310,Z3974,Z310,Z310⟩,⟨(R u32 Z1206 32),Z4985,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2027,(R (R Z6867 u105 105) u123 123),Z2027,Z2027⟩,⟨(R u57 Z3002 57),(R Z7443 u89 89),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z529,Z4182,Z529,Z529⟩,⟨(R u32 Z1426 32),Z5267,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2254 48),Z7000,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7592 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z692,(R Z4386 u102 102),Z692,Z692⟩,⟨(R u96 Z1601 96),Z6230,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2430 112),Z7147,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3491,(R Z7753 u105 105),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z158,Z3760,Z158,Z158⟩,⟨(R Z1040 u83 83),Z4650,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z1871,(R Z6768 u89 89),Z1871,Z1871⟩,⟨Z2819,(R (R Z7321 u83 83) u89 89),Z2819,Z2819⟩⟩,⟨⟨Z353,Z4034,Z353,Z353⟩,⟨(R u96 Z1244 96),Z5072,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2065 112),(R Z6906 u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3103 u123 123),(R (R (R Z7490 u82 82) u83 83) u89 89),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z567,Z4226,Z567,Z567⟩,⟨(R u21 Z1477 21),(R Z5464 u102 102),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2295,Z7030,Z2295,Z2295⟩,⟨Z3333,(R Z7619 u83 83),Z3333,Z3333⟩⟩,⟨⟨Z724,Z4446,Z724,Z724⟩,⟨(R u96 Z1644 96),(R (R Z6505 u89 89) u105 105),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2466 48),Z7180,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3524,Z7787,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3825,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u21 Z1105 21),Z4698,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1948,(R Z6802 u82 82),Z1948,Z1948⟩,⟨Z2862,(R Z7360 u123 123),Z2862,Z2862⟩⟩,⟨⟨Z398,(R Z4086 u102 102),Z398,Z398⟩,⟨(R Z1329 u58 58),Z5147,(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨(R Z2162 u58 58),(R Z6944 u123 123),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R Z3156 u117 117) u121 121),(R Z7527 u82 82),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z614,Z4274,Z614,Z614⟩,⟨(R u32 Z1522 32),Z5745,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2343 u105 105),(R Z7089 u82 82),(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3395,(R Z7699 u89 89),Z3395,Z3395⟩⟩,⟨⟨Z767,Z4498,Z767,Z767⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z6648 u105 105) u123 123),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u113 Z2514 113),(R Z7210 u82 82),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3615,(R (R Z7828 u105 105) u123 123),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z263,Z3866,Z263,Z263⟩,⟨(R u21 Z1160 21),Z4779,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2009,(R (R Z6832 u89 89) u105 105),Z2009,Z2009⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z7403 u82 82),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨(R Z483 u9 9),Z4146,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1380,Z5224,Z1380,Z1380⟩,⟨Z2212,(R Z6967 u83 83),Z2212,Z2212⟩,⟨Z3222,(R Z7553 u82 82),Z3222,Z3222⟩⟩,⟨⟨Z647,Z4330,Z647,Z647⟩,⟨(R u96 Z1560 96),Z6026,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2387 112),(R Z7122 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3445,(R Z7719 u89 89),Z3445,Z3445⟩⟩,⟨⟨Z894,Z4550,Z894,Z894⟩,⟨(R Z1814 u67 67),Z6723,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2660,Z7249,Z2660,Z2660⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36477 ok36477)
