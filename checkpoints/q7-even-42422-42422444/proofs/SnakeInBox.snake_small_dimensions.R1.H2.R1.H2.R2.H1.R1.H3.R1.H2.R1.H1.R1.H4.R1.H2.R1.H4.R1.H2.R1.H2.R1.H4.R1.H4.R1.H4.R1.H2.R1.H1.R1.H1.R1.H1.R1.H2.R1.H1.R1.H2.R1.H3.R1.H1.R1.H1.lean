import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s19821 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 7748371176069194350600) (lf 548875) (lf 548875)) (lf 134702859460773) (lf 9076798002144061472918) (lf 3350935)) (node (node (lf 113811198828687) (lf 115458251046926) (lf 113811198828687) (lf 113811198828687)) (lf 12685107373) (lf 17114587351) (lf 3293511)) (node (node (lf 120409073901723) (lf 108861718052886) (lf 120409073901723) (lf 120409073901723)) (lf 963883583378350274) (lf 16174915757) (lf 702640711203520528)) (node (node (lf 6789194545579406164104) (lf 134154512400466) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14027448465) (lf 13872496543862660726840) (lf 963880277192015939))) (node (node (node (lf 40134926016521) (lf 78074720927756) (lf 40134926016521) (lf 40134926016521)) (lf 101717107859607) (lf 14564368537) (lf 3277079)) (node (node (lf 792713258540826760) (lf 1261594) (lf 792713258540826760) (lf 792713258540826760)) (lf 12819325087) (lf 1876163) (lf 3440987)) (node (node (lf 122606218076311) (lf 108861986488346) (lf 122606218076311) (lf 122606218076311)) (lf 128106595147973) (lf 1648386740366983214) (lf 963853888912908312)) (node (lf 1450157) (lf 133605092909203) (lf 68727731871803) (lf 6420151563962208682000))) (node (node (node (lf 1006739467) (lf 7305658327697637818380) (lf 1006739467) (lf 1006739467)) (lf 12416639157) (lf 999920078253867162) (lf 3211559)) (node (node (lf 1252047979033116695) (lf 1605700) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 104466222612656) (lf 15638257863) (lf 3309929)) (node (node (lf 125905692565637) (lf 107763280150566) (lf 125905692565637) (lf 125905692565637)) (lf 1679437) (lf 1675407239156768820) (lf 783713201077731358)) (node (lf 11745419407) (lf 134704738771141) (lf 2072701) (lf 7896026204447548293148))) (node (node (node (lf 918828892453707908) (lf 107761669537806) (lf 918828892453707908) (lf 918828892453707908)) (lf 11585104751533025091610) (lf 14832853149) (lf 3522875)) (node (node (lf 101165338640520) (lf 135254024044626) (lf 101165338640520) (lf 101165338640520)) (lf 117111747289221) (lf 132506789404873) (lf 3424633)) (node (node (lf 57727112241189) (lf 134153572876356) (lf 57727112241189) (lf 57727112241189)) (lf 122059751022790) (lf 1684415537923154006) (lf 981891932693938220)) (node (lf 11879686289) (lf 119311441748119) (lf 140204310257855) (lf 82472499068936)))) (node (node (node (node (lf 1597587) (lf 107761266884616) (lf 1597587) (lf 1597587)) (lf 134152768102564) (lf 8120901719) (lf 3178761)) (node (node (lf 113261375897743) (lf 137448483930126) (lf 113261375897743) (lf 113261375897743)) (lf 12685058205) (lf 17114587295) (lf 3440973)) (node (node (lf 981886983818403986) (lf 134150485868566) (lf 981886983818403986) (lf 981886983818403986)) (lf 1646665) (lf 131956697825452) (lf 918813493921603600)) (node (node (lf 8560118009301034123400) (lf 135255500439656) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 16174948553) (lf 136905775456441) (lf 1117004865827602499))) (node (node (node (lf 1188989886728962057) (lf 108861046964236) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 135802505322663) (lf 1794139) (lf 3244315)) (node (node (lf 936845489248239752) (lf 91270471270436) (lf 936845489248239752) (lf 936845489248239752)) (lf 17114325175) (lf 133056343867586) (lf 3408225)) (node (node (lf 122606218043535) (lf 91270471270436) (lf 122606218043535) (lf 122606218043535)) (lf 128107668906183) (lf 16175145137) (lf 1134990677303123992)) (node (lf 12684992653) (lf 8929206032956583854226) (lf 67627146502203) (lf 6715317487938654404632))) (node (node (node (lf 24740152582155) (lf 107761535320076) (lf 24740152582155) (lf 24740152582155)) (lf 12416622761) (lf 1810525) (lf 3326247)) (node (node (lf 118209782161559) (lf 115462009143366) (lf 118209782161559) (lf 118209782161559)) (lf 680003) (lf 15503777959) (lf 3309935)) (node (node (lf 1026919682631049348) (lf 9224263840848648126502) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 14027432077) (lf 136905641205973) (lf 981871586225709086)) (node (lf 3288719377) (lf 1098999269854716100) (lf 16980599029) (lf 8043591150937750011934))) (node (node (node (lf 25840603766799) (lf 127552879132686) (lf 25840603766799) (lf 25840603766799)) (lf 12819325083) (lf 16980353229) (lf 3440961)) (node (node (lf 118759605084296) (lf 137454523727976) (lf 118759605084296) (lf 118759605084296)) (lf 8412670170696942895236) (lf 136905372803241) (lf 3219847)) (node (node (lf 97318121824421) (lf 9003056050843736145988) (lf 97318121824421) (lf 97318121824421)) (lf 122059683840142) (lf 140204444672215) (lf 981891932828155950)) (node (lf 16174686353) (lf 135804653068499) (lf 140204243140798) (lf 108860778528776)))) (node (node (node (node (lf 13221568645) (lf 9076689871766028861448) (lf 13221568645) (lf 13221568645)) (lf 3825655831) (lf 5973286937) (lf 3326217)) (node (node (lf 10035389090457605750796) (lf 108861718052886) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 16980091037) (lf 1827025) (lf 3195219)) (node (node (lf 103914386186381) (lf 9076743922658138800150) (lf 103914386186381) (lf 103914386186381)) (lf 40136939708425) (lf 7584178255) (lf 1080943082922860560)) (node (node (lf 12483674284) (lf 137455463252086) (lf 12483674284) (lf 12483674284)) (lf 1728595) (lf 136905641107641) (lf 1117009263874179139))) (node (node (node (lf 110512261111941) (lf 135249326424076) (lf 110512261111941) (lf 110512261111941)) (lf 1107989974287310998) (lf 12765570287955625000986) (lf 3490079)) (node (node (lf 115459056910483) (lf 127554355527716) (lf 115459056910483) (lf 115459056910483)) (lf 9371806279240076607646) (lf 15638241445) (lf 3162467)) (node (node (lf 999903581552427150) (lf 8560181053094384680996) (lf 999903581552427150) (lf 999903581552427150)) (lf 114912455598217) (lf 16846332147) (lf 783712101566103580)) (node (lf 11611185293) (lf 64327403610181) (lf 140204713140411) (lf 6715371531134182948888))) (node (node (node (lf 9887797112474236461066) (lf 9076689873965052117004) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 16711622825) (lf 6241820749) (lf 3162419)) (node (node (lf 963857191877664914) (lf 137452242026566) (lf 963857191877664914) (lf 963857191877664914)) (lf 1613893) (lf 66528037642281) (lf 3277173)) (node (node (lf 161631833489447) (lf 135251071254566) (lf 161631833489447) (lf 161631833489447)) (lf 990906280989720716) (lf 9298276040563618513076) (lf 900812289283219496)) (node (lf 7583703085) (lf 52232641470487) (lf 16980549821) (lf 7896026211044618059816))) (node (node (node (lf 43433863667727) (lf 82472901722126) (lf 43433863667727) (lf 43433863667727)) (lf 1126004373065261210) (lf 6376087583) (lf 3195205)) (node (node (lf 50031738724379) (lf 90170020102166) (lf 50031738724379) (lf 50031738724379)) (lf 1468216364308684866) (lf 9150666052579048063144) (lf 3391869)) (node (node (lf 97318121824393) (lf 134153707094086) (lf 97318121824393) (lf 97318121824393)) (lf 5436465169) (lf 9372063017957968363734) (lf 963870381587324982)) (node (lf 20535754804) (lf 135804116164759) (lf 3219847) (lf 134149546344456)))) (node (node (node (node (lf 882795696314450053) (lf 135249057988616) (lf 882795696314450053) (lf 882795696314450053)) (lf 7986405415) (lf 16711885015) (lf 3244303)) (node (node (lf 114908697059465) (lf 135249997512726) (lf 114908697059465) (lf 114908697059465)) (lf 4228243487) (lf 122060556402896) (lf 3342675)) (node (node (lf 1302559) (lf 90170288537626) (lf 1302559) (lf 1302559)) (lf 99135754527527676485877828) (lf 8523702351) (lf 711652308504789016)) (node (lf 1417261) (lf 1522266157846519874) (lf 1121530463204868280) (lf 1135024766928781398))) (node (node (node (lf 900803498022609028) (lf 7748308127873434304524) (lf 900803498022609028) (lf 900803498022609028)) (lf 1515577) (lf 138003676356819) (lf 3260709)) (node (node (lf 47832447000599) (lf 1359910) (lf 47832447000599) (lf 47832447000599)) (lf 1564849) (lf 16443547845) (lf 3309923)) (node (node (lf 160531650773029) (lf 134151425392676) (lf 160531650773029) (lf 160531650773029)) (lf 8560262142083443769540) (lf 16846315731) (lf 900805692213452828)) (node (lf 4228243471) (lf 134704738771155) (lf 1144052860663513306) (lf 6715326497336932417564))) (node (node (node (lf 112711552868493) (lf 135249326424076) (lf 112711552868493) (lf 112711552868493)) (lf 4094124059) (lf 8389369885) (lf 3326259)) (node (node (lf 1253401) (lf 2015350) (lf 1253401) (lf 1253401)) (lf 117111747322053) (lf 1621361844068098088) (lf 3252619)) (node (node (lf 126456052383911) (lf 7748524331441874059332) (lf 126456052383911) (lf 126456052383911)) (lf 5302181903) (lf 9298276040562678857908) (lf 1080956277062393896)) (node (lf 11879702697) (lf 65426780905495) (lf 14093884496544902398014) (lf 76974940848136))) (node (node (node (lf 9961593105864873598986) (lf 91268994875406) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 4094009373) (lf 14967070927) (lf 3162439)) (node (node (lf 50031738707979) (lf 7748380190965030502422) (lf 50031738707979) (lf 50031738707979)) (lf 127007486189767) (lf 9150666052578913616040) (lf 3539325)) (node (node (lf 128104447402121) (lf 9002956972751445442630) (lf 128104447402121) (lf 128104447402121)) (lf 7583965201) (lf 2039929) (lf 1116992771199623222)) (node (lf 3825639461) (lf 9076798002144061571270) (lf 3285391) (lf 7748308125674411048968))))) (node (node (node (node (node (lf 17314627594) (lf 91268592222216) (lf 17314627594) (lf 17314627594)) (lf 103366442524836) (lf 9076798001593970114710) (lf 3449251)) (node (node (lf 95668115996815) (lf 127552879132686) (lf 95668115996815) (lf 95668115996815)) (lf 12685107357) (lf 14967038111) (lf 3342663)) (node (node (lf 837756402579759250) (lf 7748524306153106620438) (lf 837756402579759250) (lf 837756402579759250)) (lf 1035941177416278210) (lf 16980222125) (lf 756683906732064784)) (node (node (lf 8560118009301034123428) (lf 135254024044626) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14027432137) (lf 136905775554793) (lf 1080973869248479299))) (node (node (node (lf 40134926082057) (lf 9002650696090946486284) (lf 40134926082057) (lf 40134926082057)) (lf 135802102669479) (lf 16711885001) (lf 3293463)) (node (node (lf 936828446616682632) (lf 127553684439066) (lf 936828446616682632) (lf 936828446616682632)) (lf 17114325179) (lf 1990887) (lf 3539291)) (node (node (lf 105014032031887) (lf 127553684439066) (lf 105014032031887) (lf 105014032031887)) (lf 110514274869385) (lf 1648386739964330030) (lf 981868287690825752)) (node (lf 12684992677) (lf 8929206034056162730178) (lf 69827243630683) (lf 6420223621556246741008))) (node (node (node (lf 1812045835) (lf 91268860657676) (lf 1812045835) (lf 1812045835)) (lf 12416639145) (lf 1126021967399051418) (lf 3227943)) (node (node (lf 100615582834835) (lf 127556503011396) (lf 100615582834835) (lf 100615582834835)) (lf 1597507) (lf 15638257831) (lf 3342697)) (node (node (lf 1026919682631073957) (lf 108862791794726) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1495245659191222340) (lf 1675405039931916340) (lf 819741998096760862)) (node (lf 12819226767) (lf 134705007206597) (lf 14020088513050675216444) (lf 6715371534432717832222))) (node (node (node (lf 1171471) (lf 108861181181966) (lf 1171471) (lf 1171471)) (lf 12685107355) (lf 14832804045) (lf 3350935)) (node (node (lf 118757524684936) (lf 137453047332946) (lf 118757524684936) (lf 118757524684936)) (lf 8412670172896167502018) (lf 132506789404841) (lf 3449251)) (node (node (lf 57727112241161) (lf 135253084520516) (lf 57727112241161) (lf 57727112241161)) (lf 999913480378695822) (lf 1684415537923153974) (lf 810743594935025710)) (node (lf 16174686381) (lf 119311441649815) (lf 140204511772862) (lf 84671522357256)))) (node (node (node (node (lf 13020315780) (lf 108860778528776) (lf 13020315780) (lf 13020315780)) (lf 134153036538020) (lf 5973385289) (lf 3211529)) (node (node (lf 1187857) (lf 8560235084195285319694) (lf 1187857) (lf 1187857)) (lf 16980091061) (lf 1585318752055656528) (lf 3457357)) (node (node (lf 981886983952621714) (lf 135249997512726) (lf 981886983952621714) (lf 981886983952621714)) (lf 44535120453701) (lf 138554572898476) (lf 954842291477438480)) (node (node (lf 8560118009301034107016) (lf 137454523727976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14027399313) (lf 136905775325369) (lf 1135019264605519939))) (node (node (node (lf 84122371432581) (lf 1146892) (lf 84122371432581) (lf 84122371432581)) (lf 135801968320663) (lf 51133398278171) (lf 3277083)) (node (node (lf 10403111059) (lf 107763145932836) (lf 10403111059) (lf 10403111059)) (lf 12819226783) (lf 1908965) (lf 3473761)) (node (node (lf 999886538786652302) (lf 9224119724561060380708) (lf 999886538786652302) (lf 999886538786652302)) (lf 119310502125705) (lf 16174948529) (lf 1143997876692082712)) (node (lf 1548461) (lf 8929206034056095482002) (lf 13946306041455445885018) (lf 7895909108658213191704))) (node (node (node (lf 42332338626571) (lf 108861046964236) (lf 42332338626571) (lf 42332338626571)) (lf 12416622745) (lf 6241869909) (lf 3424553)) (node (node (lf 100615985488019) (lf 127556637229126) (lf 100615985488019) (lf 100615985488019)) (lf 1614019) (lf 1108013067185733798) (lf 3441009)) (node (node (lf 1368103) (lf 115459861659686) (lf 1368103) (lf 1368103)) (lf 14832738501) (lf 136905641074869) (lf 1080950779504255006)) (node (lf 7583703087) (lf 1761367) (lf 139105067245789) (lf 7379517371482252951582))) (node (node (node (lf 25840603750411) (lf 134149948997646) (lf 25840603750411) (lf 25840603750411)) (lf 16845889723) (lf 14832738461) (lf 3522881)) (node (node (lf 1269787) (lf 135256305746036) (lf 1269787) (lf 1269787)) (lf 8412670172895966150788) (lf 132506789159081) (lf 3244411)) (node (node (lf 101716168335525) (lf 9076897070334237114436) (lf 101716168335525) (lf 101716168335525)) (lf 1712209) (lf 140204444672183) (lf 1116988373153112110)) (node (lf 8855234388183685070992) (lf 122609976631447) (lf 3162371) (lf 1114120)))) (node (node (node (node (lf 11074117765) (lf 115457848393736) (lf 11074117765) (lf 11074117765)) (lf 4228309015) (lf 8120901657) (lf 3195149)) (node (node (lf 10035389090457605750792) (lf 1228822) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1564735) (lf 1810649) (lf 3227987)) (node (node (lf 121506572230797) (lf 9224317875248083648534) (lf 121506572230797) (lf 121506572230797)) (lf 57729259986953) (lf 8523751503) (lf 1116971880478695440)) (node (node (lf 1425580) (lf 9076843034835289964626) (lf 1425580) (lf 1425580)) (lf 12470404365078758056002) (lf 1121531563521933528) (lf 981902372551442499))) (node (node (node (lf 110512261177481) (lf 6124994649384040972300) (lf 110512261177481) (lf 110512261177481)) (lf 1107986675685179542) (lf 12765696389844770185242) (lf 3178789)) (node (node (lf 1237015) (lf 134151425392676) (lf 1237015) (lf 1237015)) (lf 1441185969646010416) (lf 2007269) (lf 3195235)) (node (node (lf 1351717) (lf 9002902910864219226148) (lf 1351717) (lf 1351717)) (lf 128107668906181) (lf 16443662547) (lf 810733699330375708)) (node (lf 12684992653) (lf 102762974726248130400632900) (lf 139105067229371) (lf 7895963151853741735960))) (node (node (node (lf 9887797121270329483274) (lf 115458116829196) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 16711622809) (lf 6241820701) (lf 3195187)) (node (node (lf 963870386017198226) (lf 1720402) (lf 963870386017198226) (lf 963870386017198226)) (lf 1459208065542299714) (lf 62129453998121) (lf 3309941)) (node (node (lf 161631833538599) (lf 137450094542886) (lf 161631833538599) (lf 161631833538599)) (lf 1695823) (lf 9298276040563618382004) (lf 918826688061136936)) (node (lf 3288670225) (lf 65426781003847) (lf 1139548161054572732) (lf 8043618184630142189620))) (node (node (node (lf 9961448981879765196810) (lf 7748308128972945932302) (lf 9961448981879765196810) (lf 9961448981879765196810)) (lf 4094124061) (lf 6376054863) (lf 3260741)) (node (node (lf 32437673615371) (lf 7748371183765775745046) (lf 32437673615371) (lf 32437673615371)) (lf 1468220762355195970) (lf 8855486620552901755048) (lf 3416479)) (node (node (lf 128104984289447) (lf 135253218738246) (lf 128104984289447) (lf 128104984289447)) (lf 5436448841) (lf 9372063017957968363702) (lf 963877534855512118)) (node (lf 20535787572) (lf 135804653068487) (lf 3227907) (lf 135249057988616)))) (node (node (node (node (lf 1122313) (lf 137448081276936) (lf 1122313) (lf 1122313)) (lf 7986405399) (lf 14564384921) (lf 3457297)) (node (node (lf 97316510998665) (lf 137449020801046) (lf 97316510998665) (lf 97316510998665)) (lf 8523341855) (lf 23757406274) (lf 3424597)) (node (node (lf 17044242358287) (lf 7748371185964799000602) (lf 17044242358287) (lf 17044242358287)) (lf 99135754527527676485877768) (lf 7181295663) (lf 783709902542848024)) (node (lf 1351112876781576204) (lf 120410953392339) (lf 2056315) (lf 1144034165206794330))) (node (node (node (lf 900812294115631236) (lf 9076473701182937939980) (lf 900812294115631236) (lf 900812294115631236)) (lf 3825655861) (lf 122610245066907) (lf 3309861)) (node (node (lf 47832447049751) (lf 127554489745446) (lf 47832447049751) (lf 47832447049751)) (lf 1548473) (lf 16443547813) (lf 3342691)) (node (node (lf 160532187643941) (lf 135250937036836) (lf 160532187643941) (lf 160532187643941)) (lf 7969930299079227113608) (lf 2007157) (lf 963877533110681628)) (node (lf 11879702695) (lf 121510330785989) (lf 1144052860663513274) (lf 7895918118056491204636))) (node (node (node (lf 95118293049477) (lf 137448349712396) (lf 95118293049477) (lf 95118293049477)) (lf 8254890043) (lf 14832853205) (lf 3359031)) (node (node (lf 1261056277933662230) (lf 2048122) (lf 1261056277933662230) (lf 1261056277933662230)) (lf 125907840344261) (lf 1621357445551554600) (lf 3277175)) (node (node (lf 126456052433063) (lf 9076689904751377694788) (lf 126456052433063) (lf 126456052433063)) (lf 6375989263) (lf 2023543) (lf 1116985074618228776)) (node (lf 11879702673) (lf 103367511432038939215052822) (lf 140204578889951) (lf 78074452492296))) (node (node (node (lf 96217938927759) (lf 107761669537806) (lf 96217938927759) (lf 96217938927759)) (lf 8389107757) (lf 17114587355) (lf 3211591)) (node (node (lf 10404369013426501156891) (lf 107762206408726) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 127008023060679) (lf 1007723) (lf 3359103)) (node (node (lf 128104447385737) (lf 9003056051943247773766) (lf 128104447385737) (lf 128104447385737)) (lf 14027448525) (lf 66528440393833) (lf 1144014369366499382)) (node (lf 4094074917) (lf 8191327264458147414166) (lf 3293443) (lf 7305604282303086018568))))) (node (node (node (node (node (lf 1204357) (lf 7748380183268449107976) (lf 1204357) (lf 1204357)) (lf 1098981675520925860) (lf 5973401685) (lf 3482023)) (node (node (lf 113260302041231) (lf 134149948997646) (lf 113260302041231) (lf 113260302041231)) (lf 16980091067) (lf 17114587343) (lf 3424585)) (node (node (lf 981871590655615122) (lf 115458787917846) (lf 981871590655615122) (lf 981871590655615122)) (lf 1035945575462789314) (lf 138554573095116) (lf 837748700024881168)) (node (node (lf 8560081976655523119240) (lf 137453047332946) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 16174948557) (lf 136905775554777) (lf 1117002666804314179))) (node (node (node (lf 1188972293469110281) (lf 90169349013516) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 135802102669463) (lf 14564270233) (lf 3326231)) (node (node (lf 936845489248256140) (lf 135250265948186) (lf 936845489248256140) (lf 936845489248256140)) (lf 12819292335) (lf 1892547) (lf 3318163)) (node (node (lf 122606218076303) (lf 134150754304026) (lf 122606218076303) (lf 122606218076303)) (lf 128107132035271) (lf 1974385) (lf 1080947480969371672)) (node (lf 11611185293) (lf 8043744303020015894674) (lf 69827243630651) (lf 7379481334988652527632))) (node (node (node (lf 1812062219) (lf 7748380185467472363532) (lf 1812062219) (lf 1812062219)) (lf 12416639129) (lf 1126020867820241050) (lf 3260711)) (node (node (lf 100615985504407) (lf 137452107808836) (lf 100615985504407) (lf 100615985504407)) (lf 565315) (lf 16577781959) (lf 3244399)) (node (node (lf 1026915284316102788) (lf 9002902911963730853926) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1495245659191222284) (lf 1675407238955171892) (lf 918821190502998046)) (node (lf 105015105872015) (lf 990910679573217476) (lf 1711436586065559612) (lf 7895963155152276619294))) (node (node (node (lf 25839664226315) (lf 1163278) (lf 25839664226315) (lf 25839664226315)) (lf 16845873339) (lf 16980353237) (lf 3375425)) (node (node (lf 118759605084310) (lf 134155988795496) (lf 118759605084310) (lf 118759605084310)) (lf 7822338331541218279556) (lf 136904835899593) (lf 3539321)) (node (node (lf 57727112224777) (lf 137452107808836) (lf 57727112224777) (lf 57727112224777)) (lf 114363102445710) (lf 1684412239320891446) (lf 819750794189783086)) (node (lf 11879653521) (lf 135804250415255) (lf 1148555360443547838) (lf 90169080578056)))) (node (node (node (node (lf 9463472261) (lf 8560181037701221892104) (lf 9463472261) (lf 9463472261)) (lf 1098981675520925860) (lf 5973385241) (lf 3227913)) (node (node (lf 9346855575561) (lf 9002956941965119864846) (lf 9346855575561) (lf 9346855575561)) (lf 12684992669) (lf 1827037) (lf 3490125)) (node (node (lf 10478164998020038606860) (lf 137449020801046) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 48933166964805) (lf 138553767592108) (lf 963849490866397200)) (node (node (lf 12550791341) (lf 135256305746036) (lf 12550791341) (lf 12550791341)) (lf 16174948497) (lf 136905641238745) (lf 981897981551394894))) (node (node (node (lf 92918464454789) (lf 115458116829196) (lf 92918464454789) (lf 92918464454789)) (lf 855785096552431766) (lf 52232909905947) (lf 3391773)) (node (node (lf 14161207443) (lf 1343524) (lf 14161207443) (lf 14161207443)) (lf 17114325167) (lf 16443580645) (lf 3514795)) (node (node (lf 999903581552459926) (lf 107763145932836) (lf 999903581552459926) (lf 999903581552459926)) (lf 128106595147913) (lf 132506722107568) (lf 711654507528044572)) (node (lf 1417357) (lf 1744981) (lf 13946297033705294348346) (lf 6198817661073102192664))) (node (node (node (lf 42333143965709) (lf 7748524300655548481548) (lf 42333143965709) (lf 42333143965709)) (lf 16711622837) (lf 6241869901) (lf 3391789)) (node (node (lf 118209782210711) (lf 134153707094086) (lf 118209782210711) (lf 118209782210711)) (lf 1630403) (lf 1908841) (lf 3482023)) (node (node (lf 1324087980348211239) (lf 127554489745446) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 13758931085) (lf 139104664461525) (lf 1116979577060089886)) (node (lf 3288703017) (lf 48934106587207) (lf 16980598973) (lf 7896107270340352737310))) (node (node (node (lf 43432789794827) (lf 135249460641806) (lf 43432789794827) (lf 43432789794827)) (lf 138001528610971) (lf 16980353181) (lf 3547567)) (node (node (lf 32437673631771) (lf 137455329034356) (lf 32437673631771) (lf 32437673631771)) (lf 1630279) (lf 136904835670185) (lf 3277179)) (node (node (lf 92919941079177) (lf 115462009143366) (lf 92919941079177) (lf 92919941079177)) (lf 5436465229) (lf 136905775440087) (lf 981891933230809140)) (node (lf 3959873589) (lf 135804116164807) (lf 3187075) (lf 115457848393736)))) (node (node (node (node (lf 13221601413) (lf 127552476479496) (lf 13221601413) (lf 13221601413)) (lf 7986470967) (lf 14564384981) (lf 3244301)) (node (node (lf 79724190736521) (lf 115458787917846) (lf 79724190736521) (lf 79724190736521)) (lf 4228341815) (lf 1810641) (lf 3277139)) (node (node (lf 120958896808090) (lf 9003056025554968707094) (lf 120958896808090) (lf 120958896808090)) (lf 57729796874309) (lf 8523751471) (lf 1134986279256612880)) (node (lf 1523884) (lf 1522263958689046594) (lf 1121531563521802424) (lf 1080981565829988419))) (node (node (node (lf 110512261243017) (lf 7305586270103599759372) (lf 110512261243017) (lf 110512261243017)) (lf 9076653869361651826838) (lf 138003542139091) (lf 3195173)) (node (node (lf 30238650343447) (lf 135250937036836) (lf 30238650343447) (lf 30238650343447)) (lf 1564861) (lf 1876165) (lf 3228003)) (node (node (lf 29140078370853) (lf 115459727441956) (lf 29140078370853) (lf 29140078370853)) (lf 128106595131529) (lf 16846348531) (lf 819740898585133084)) (node (lf 1433647) (lf 12544200349672429731908) (lf 139105067032763) (lf 7379481339386699038744))) (node (node (node (lf 86321394720901) (lf 127552744914956) (lf 86321394720901) (lf 86321394720901)) (lf 9150418326558640242840) (lf 8389369933) (lf 3277107)) (node (node (lf 963870386419859607) (lf 1900648) (lf 963870386419859607) (lf 963870386419859607)) (lf 1459212463588810818) (lf 66527500509225) (lf 3342709)) (node (node (lf 100067236446375) (lf 9224416963235979001894) (lf 100067236446375) (lf 100067236446375)) (lf 5436465167) (lf 9150688575524852891828) (lf 927833887450095656)) (node (lf 7583703081) (lf 47834326425623) (lf 2089087) (lf 9150512901047276126260))) (node (node (node (lf 9961593097067841052682) (lf 90169483231246) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 8389107771) (lf 8523603999) (lf 3293509)) (node (node (lf 50029859659787) (lf 9076536757075279380502) (lf 50029859659787) (lf 50029859659787)) (lf 1468220762757849154) (lf 9150634525732254580904) (lf 3473789)) (node (node (lf 101716168335497) (lf 137452242026566) (lf 101716168335497) (lf 101716168335497)) (lf 7583965257) (lf 9150697582724241866934) (lf 981891933365026870)) (node (lf 20535787574) (lf 135804653068439) (lf 3252619) (lf 137448081276936)))) (node (node (node (node (lf 22541666230281) (lf 8560235080896750436360) (lf 22541666230281) (lf 22541666230281)) (lf 65424633159703) (lf 14564368585) (lf 3522833)) (node (node (lf 114908697043081) (lf 90170288537626) (lf 114908697043081) (lf 114908697043081)) (lf 12819325111) (lf 1892581) (lf 3359063)) (node (node (lf 10551960982613777399822) (lf 91269800181786) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 114912455614661) (lf 8523472943) (lf 819738699561877528)) (node (lf 11879686309) (lf 133605092925651) (lf 69827377979483) (lf 1117024657037197379))) (node (node (node (lf 900812294652502148) (lf 9224047653772882788364) (lf 900812294652502148) (lf 900812294652502148)) (lf 3825655849) (lf 138003407855771) (lf 3326245)) (node (node (lf 1252047977422454807) (lf 134151559610406) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 1548465) (lf 15369543845) (lf 3178857)) (node (node (lf 160532187676709) (lf 137449960325156) (lf 160532187676709) (lf 160532187676709)) (lf 8560262142083443769480) (lf 68727597867061) (lf 1080949679992627228)) (node (lf 11879702671) (lf 134705007206611) (lf 1135045111048782010) (lf 6862999529118679597084))) (node (node (node (lf 774704907479523460) (lf 9076743917160580661260) (lf 774704907479523460) (lf 774704907479523460)) (lf 4228341787) (lf 14832853197) (lf 3522871)) (node (node (lf 101715094462601) (lf 127557442535506) (lf 101715094462601) (lf 101715094462601)) (lf 112713432342661) (lf 1621361843598065704) (lf 3309943)) (node (node (lf 1384489) (lf 115461874925636) (lf 1384489) (lf 1384489)) (lf 114912858267791) (lf 69827109511255) (lf 1144006672785104936)) (node (lf 16174686383) (lf 119311441748167) (lf 140204578889919) (lf 78074452492296))) (node (node (node (lf 113810124972175) (lf 108861181181966) (lf 113810124972175) (lf 113810124972175)) (lf 8389107741) (lf 14967070879) (lf 3227975)) (node (node (lf 10404369013426501148682) (lf 7748515298953851863062) (lf 10404369013426501148682) (lf 10404369013426501148682)) (lf 127008023109831) (lf 16980517069) (lf 3383707)) (node (node (lf 128104984289417) (lf 9076897071433748742214) (lf 128104984289417) (lf 128104984289417)) (lf 14027448521) (lf 66528306077753) (lf 918836583665786938)) (node (lf 7852171301) (lf 9076798002144061571222) (lf 3318163) (lf 84671522357256))))) (node (node (node (node (node (lf 1597573) (lf 9224119709167897591816) (lf 1597573) (lf 1597573)) (lf 134153036562613) (lf 5973401673) (lf 3547567)) (node (node (lf 113261375783055) (lf 135249460641806) (lf 113261375783055) (lf 113261375783055)) (lf 12685058221) (lf 14966972575) (lf 3539273)) (node (node (lf 981886983952629915) (lf 127553416003606) (lf 981886983952629915) (lf 981886983952629915)) (lf 1035945575865442498) (lf 138554573095084) (lf 900799095143686160)) (node (node (lf 8560118005452542083208) (lf 134155988795496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14027432081) (lf 136905775554745) (lf 981896874993221699))) (node (node (node (lf 1188989886728896521) (lf 91268860657676) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 105015642742935) (lf 16711884953) (lf 3424537)) (node (node (lf 936845489248256136) (lf 137449289236506) (lf 936845489248256136) (lf 936845489248256136)) (lf 12819292319) (lf 1990851) (lf 3375457)) (node (node (lf 105014031999119) (lf 135250265948186) (lf 105014031999119) (lf 105014031999119)) (lf 114912455614601) (lf 1657386792259289136) (lf 1116976278525206552)) (node (lf 1417381) (lf 8929188018558074372242) (lf 69827243499579) (lf 5829873772398985314328))) (node (node (node (lf 1155085) (lf 9076545758776975998988) (lf 1155085) (lf 1155085)) (lf 16711622839) (lf 1126021967331868826) (lf 3309863)) (node (node (lf 118208171548823) (lf 1622086) (lf 118208171548823) (lf 118208171548823)) (lf 581699) (lf 16577781927) (lf 3285391)) (node (node (lf 1026919682362613892) (lf 9076689888258703278118) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 14027432133) (lf 139104664576213) (lf 963857187447791646)) (node (lf 855780697969049742) (lf 1098999269854716114) (lf 1711436585662906428) (lf 6862999530218191224862))) (node (node (node (lf 43431850270731) (lf 115458251046926) (lf 43431850270731) (lf 43431850270731)) (lf 138001394393243) (lf 14832803997) (lf 3408193)) (node (node (lf 972878684850667656) (lf 135255500439656) (lf 972878684850667656) (lf 972878684850667656)) (lf 8412634141899923931268) (lf 136905372803273) (lf 3187075)) (node (node (lf 89464347826477860678582280) (lf 9076743947946906239044) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 122059751022734) (lf 1684415537855774774) (lf 963865983540813870)) (node (lf 16174686377) (lf 122609976631495) (lf 140204511576254) (lf 91268592222216)))) (node (node (node (node (lf 11074084997) (lf 9002902895471056437256) (lf 11074084997) (lf 11074084997)) (lf 1499191) (lf 8120901705) (lf 3293449)) (node (node (lf 26939175854089) (lf 90170020102166) (lf 26939175854089) (lf 26939175854089)) (lf 16980091053) (lf 1827033) (lf 3162451)) (node (node (lf 1279072875734867980) (lf 9002956946363166375958) (lf 1279072875734867980) (lf 1279072875734867980)) (lf 57729259987013) (lf 8523751531) (lf 981863889644314640)) (node (node (lf 12483674284) (lf 137455329034356) (lf 12483674284) (lf 12483674284)) (lf 8855378520966094717072) (lf 136905641238713) (lf 1117005965339246659))) (node (node (node (lf 110511187370117) (lf 134149814779916) (lf 110511187370117) (lf 110511187370117)) (lf 1107989974287311014) (lf 67626072694811) (lf 3490077)) (node (node (lf 14161240211) (lf 115459727441956) (lf 14161240211) (lf 14161240211)) (lf 17114325151) (lf 15638241477) (lf 3539297)) (node (node (lf 999903581552459918) (lf 108862657576996) (lf 999903581552459918) (lf 999903581552459918)) (lf 128107132035269) (lf 16577896691) (lf 756690503801831452)) (node (lf 11879686309) (lf 64327135158341) (lf 13946306040904549089338) (lf 6420223625954293252120))) (node (node (node (lf 42334217805837) (lf 9002902897670079692812) (lf 42334217805837) (lf 42334217805837)) (lf 12416524441) (lf 6241869853) (lf 3440941)) (node (node (lf 819742003801809042) (lf 135253218738246) (lf 819742003801809042) (lf 819742003801809042)) (lf 1728707) (lf 66528037642313) (lf 3178869)) (node (node (lf 161631296618535) (lf 134151559610406) (lf 161631296618535) (lf 161631296618535)) (lf 14832738445) (lf 9298276040563618513108) (lf 783718698635870248)) (node (lf 3288702993) (lf 48934106587159) (lf 16980549853) (lf 7379481348182792060968))) (node (node (node (lf 43433863536651) (lf 137448483930126) (lf 43433863536651) (lf 43433863536651)) (lf 16845856923) (lf 6376087639) (lf 3178821)) (node (node (lf 50029859676187) (lf 137455463252086) (lf 50029859676187) (lf 50029859676187)) (lf 47834058006599) (lf 9150666052579048063176) (lf 3342715)) (node (node (lf 128104447402149) (lf 127556637229126) (lf 128104447402149) (lf 128104447402149)) (lf 5436465225) (lf 140204310192311) (lf 1116991671687995444)) (node (lf 168229171806260) (lf 118211661586583) (lf 3195139) (lf 127552476479496)))) (node (node (node (node (lf 13221798021) (lf 134149546344456) (lf 13221798021) (lf 13221798021)) (lf 3691307031) (lf 14564384969) (lf 3211535)) (node (node (lf 97316511015053) (lf 127553416003606) (lf 97316511015053) (lf 97316511015053)) (lf 4228341791) (lf 1777873) (lf 3293523)) (node (node (lf 120958896808076) (lf 9076897045045469675542) (lf 120958896808076) (lf 120958896808076)) (lf 57729259970569) (lf 7583948847) (lf 702645109250031640)) (node (lf 1523886) (lf 1522266157712302146) (lf 1121531562716496056) (lf 1117010363385823299))) (node (node (node (lf 756688309946753156) (lf 82472767504396) (lf 756688309946753156) (lf 756688309946753156)) (lf 1107989974220062870) (lf 121510733439131) (lf 3227941)) (node (node (lf 47830836387863) (lf 137449960325156) (lf 47830836387863) (lf 47830836387863)) (lf 1564857) (lf 1876133) (lf 3260771)) (node (node (lf 1315079681447624741) (lf 127554355527716) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 128107132035209) (lf 16577880275) (lf 837755297094647836)) (node (lf 3154436111) (lf 119311307530437) (lf 140204578660539) (lf 6641539521041959993372))) (node (node (node (lf 112710479126669) (lf 134149814779916) (lf 112710479126669) (lf 112710479126669)) (lf 1531963) (lf 6241755165) (lf 3309875)) (node (node (lf 963870386419851410) (lf 1998964) (lf 963870386419851410) (lf 963870386419851410)) (lf 1459212463857246274) (lf 1621361844068098120) (lf 3211639)) (node (node (lf 126455515512999) (lf 108864805060676) (lf 126455515512999) (lf 126455515512999)) (lf 52232104501263) (lf 9298262528114529304756) (lf 981891932425502760)) (node (lf 11879702701) (lf 65426781003799) (lf 8523833463) (lf 7896107283534492270646))) (node (node (node (lf 9961593105863934074890) (lf 9002749776382260445198) (lf 9961593105863934074890) (lf 9961593105863934074890)) (lf 8389107765) (lf 14967070935) (lf 3342661)) (node (node (lf 50031738740763) (lf 91269531746326) (lf 50031738740763) (lf 50031738740763)) (lf 118211393167559) (lf 9150666052579047833768) (lf 3506557)) (node (node (lf 128105521160359) (lf 8560235114981610897478) (lf 128105521160359) (lf 128105521160359)) (lf 5436416017) (lf 9372058511608756486326) (lf 1080963973643788342)) (node (lf 1482805) (lf 135804116066455) (lf 3260675) (lf 82472499068936)))) (node (node (node (node (lf 40133852274697) (lf 9076743914961557405704) (lf 40133852274697) (lf 40133852274697)) (lf 93696104730989123407757334) (lf 16711885013) (lf 3211543)) (node (node (lf 114910844559497) (lf 108861986488346) (lf 114910844559497) (lf 114910844559497)) (lf 12819325103) (lf 1990885) (lf 3391835)) (node (node (lf 87421577519247) (lf 9076680874462378754074) (lf 87421577519247) (lf 87421577519247)) (lf 119310502125765) (lf 1648386740367212622) (lf 918817891968114712)) (node (lf 11879686285) (lf 133604958691475) (lf 68727732002875) (lf 1144050653250650179))) (node (node (node (lf 900812294652559497) (lf 90169349013516) (lf 900812294652559497) (lf 900812294652559497)) (lf 8120639543) (lf 1126021967399051474) (lf 3162407)) (node (node (lf 1252047979033067543) (lf 135251071254566) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 1515697) (lf 16577798375) (lf 3211625)) (node (node (lf 95119098552453) (lf 9076743930354720194596) (lf 95119098552453) (lf 95119098552453)) (lf 8560262142083443753096) (lf 1675407239156768852) (lf 1116978477548462108)) (node (lf 12819226791) (lf 134704470319301) (lf 1144052310303523002) (lf 8043591149838238384156))) (node (node (node (lf 918828891648401540) (lf 90169483231246) (lf 918828891648401540) (lf 918828891648401540)) (lf 8254873627) (lf 16980353243) (lf 3506491)) (node (node (lf 119307280507017) (lf 134154512400466) (lf 119307280507017) (lf 119307280507017)) (lf 117111478853765) (lf 136905372803303) (lf 3342711)) (node (node (lf 22542605918217) (lf 127556503011396) (lf 22542605918217) (lf 22542605918217)) (lf 122609439662223) (lf 69826975031351) (lf 963864884029186092)) (node (lf 11879686313) (lf 135804250415315) (lf 140204578693311) (lf 7748272096877392019464))) (node (node (node (lf 113811198713999) (lf 7748524301755060109326) (lf 113811198713999) (lf 113811198713999)) (lf 12685107381) (lf 14967038159) (lf 3260743)) (node (node (lf 120407194837147) (lf 9076680872263355498518) (lf 120407194837147) (lf 120407194837147)) (lf 8486466157489772093634) (lf 16980517037) (lf 684626312694005776)) (node (node (lf 128105521160329) (lf 127557442535506) (lf 128105521160329) (lf 128105521160329)) (lf 16174948559) (lf 13872496543863466033208) (lf 918844280247222339)) (node (lf 134702591025317) (lf 9076770979996205891734) (lf 3326211) (lf 90169080578056))))))
set_option maxRecDepth 524288 in
private def p19821 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x29f618982f294f7083c52ac15d02b128ee2bd8542940f1b3c24d4a0385e627ee33d839493df17ec32b81f084db090c118426784ce09b2358c1ff02d61ac2366c4bd0d9911b61c380a684db09b4160429188da0a4408b49cb83ee07ca4ddc6e106120bca4ccc1f70aa9265e18882f291570ebc45546fb82ca04e2379c20f02b518b61e58353060d072e0e5862c8dd727440f845cb8a62172c2de46e983fa1b9e0f886e5937604f2371c2cb0a621b9236cc3af07291b4625e801705d51b3e4ec83948d9b005c0a446c7933a0bca362c53113dd1afe19180388b7f159c1cc85d5085216fa0f6c1ed02791ab61648a548c0b113c30246a5859e281a336c0111331198e12489fa85af0b1416b42d5858a0b52169c2c505a50bce16382f28cc319b433046318d5a18c2001c6630005196633186588c4b198c31246118cc61842311c6a50c45183e352860e8d171b34345469b8dc61a6a34fc6f30d3d1af636386d08c571b1c31546158db2185235cc6e90d7d182e374860a8d531b9c36746a78dce1af224dc6b90935122e354848a8bff1a9c24540038bfe000a1cac2c907290e6616483988a4f0b2c4e542f5858e0bd20eac37503a9031e24180c680b7016c29342e9802e0ba2334c2cb1475192e20e86fa87570b2c50142e785960b9a172c2cb05c90bae16582ea874f0b3c1d343a5859e0e921d1c2cf07450b8e16582e2860b0b341824301859a0c02181c2cd06050ea616783a885670b3c1d5416782ce0acc33486e30c951abe2e085bc8cd70acc24586af0cd5199633282b28d6b0acc336866a8d2f047c0424619893626cc35c86b50d4a1b6434b86eb0c320e621b4c49b132e1b121b2c36909220d9253cc1b706b2153253bc53913f9293627d8a4c94eb267431a4a7384ae29c60cc819494df07040444a6d835a0652535c18b005a020a525c1c1149529a60e0815a94cf09bc0cb4a6589f6175c2d74a63933a194a178c9a305e129861ec82f48a9b01142a64a5f8af6159236dc6c70db51bb636386ec94bb0b1c1784a1d827a18ce24d8a1d0c65296e0fb855094b3005c0a24a578db21b122fac9950ce116be2d785f50dd5279e0da89e694ab16bc4f9839894a702ac08f80d694a302ac08f810a934b0b1c4d24a4f8c820542526c5d70a45292e08f80888d771aec24d46198abe16ba2f9c4a5093a0054173454d823601e400185f30c31151e2a3854d0951149e146811683ab07542698526949307840524a4788f617a2522c48107f1290e1c18a4188ba1262063c0c7026128fe1c580a4947b11942e94a338a6a28ca51bc0c9048a28da51dc4b505cd28e620b847f06fa126251bc41b01c91a1e0e081968c3b18743368686946b14bc2568a33897e12a2518c2cd00220c8c173462f8dee1ab43174a2f89820cfa4ccc32300791bf629784a88dcb12e425446ab896612a232ec2cd015a14cc4cc465b8966141a174c4bd05d1189e37186268c5b19a415946078dca087c303865c8c371bf432d460581de11c4316810c8123122c04886ab0c0a186a516c5671457194c36bc6e90dad267e25d85508d6312ec0a34559933e126a27cc6b1093513de27c849d09ed154e2ac849f0aa528a6009800a8d97003400546858d0a1b8c3654a27801e002a512c0ab0015288e4d586788de31bcc3784a218c7619d63528674943f00c4005466f893619bc50ec6e70d61286e25b85068d2b0e642fbc0030d2a1b1c2fb4a19823e041250bc0270c7e18263738608942b0fbc1834a13815e002a506c48509310c1e16683068df70e0c506410f8c5a043a2ecc48b0bb21bec3534a11940e1102507c5310951283616c833a941711e424c4a09859611e41b1845b08ba0baa333c66705650d8e1be83630931281e1d283a70a72110a0c0c1810316130c0ad46e185960ba21b1c31f06c51abe30386ae8c07180c370462d891618b437986a88c9b1bcc326468d8d5a1a3237dc6fd0df5187e374861e940b108c2cb46298db218a2501c4af05d12806276859893ff14d42544205850e08124fec4ab095127ee14381df058119f64fa867c93f301e44fbc64313eb1b6430c42ff859a0bfa4f9c69313e31b6437549ef897612a234ec6fd0d3927b6320814e8d671acc24d49eb8c8a188636386208d031a943404649937218fa300c6010c91185e374861693d30fbc06b49e78be2054a4e4c219139226fa32ac6810d4a191a2fcc6550bf227962fb800293c7004400549e18232035a33dc67b0dd21a422f6c2d70cde17b42f5c5eb000518f6300863c872f0b241cb49df93561a3a4d3c003134e04f24eec1a70289276e10c83d313a5276635286968d6f126c1cb86b713af1b1c34a49d5864213ba320c49b0c821ba435949d385920e640fa89d18d2e1a9432b49cf836e054a4e6c2191367126c4d981f49397005400545f18c8217c432981f483df07bc4e4c153138f265432949c583e2270e32989c18be219040a849bf843207d24dec6b7093526ee32889b98dce18ca4dbc9b51366126a4dac1fd03e526ce35b89b18d8e19522f9c6d90be526be04a8086935b17cc00149ab8dce19ba4d4c1531343268432045fd89361ae42fdc5fd0bf6000a4d3c6330dce17aa4d2c2f5134719ec4d0c5f10bdf17bc001499f8d662676374867a8beb17d44cdc6b5093526661f783aa932f1b6435a49958dd219021c9c2c90725) (ReplayFast.packedGroup 6 0x30562c18550982714dc25445c384fa170a54fc4c3153d3046256858309e917e62fc81f4981f09140ac4bdd87022f72606c24904820562605c2c50bf506c600981b1029130262178398980f040c2308116980b0cb41814c0386b20c3c52e4c01859a0dfc1b04403894e12842a785550516092416043ff8806123c1ff4bff859e0b3420b83f897fb12240984bfb885e0e5a5fcc41d082a0c125fbc48d092a0d9a4efc3af072a277c16a4bf597862b5c2964b7f83ba2dfc5e18b7c97e7131c4ff4bf18c12009a5f7c22702b52fb61ea839497d70e2c0534be982b20a941208ae8976b12f40a34a3f801e28fc1258245176a051a59dc1a5032928fe01b8a3f16750cfe19f830497cf0abc244812e97c306ec0c68be097cb06540cb81a3033a2f8e0df82c097c305bc0c9819517722d840df824117a12f3e0d28bce93bb069c25b850882f712c4007817b13b92f7e29a8b1e8dfb12ec37e4bcf832606545af8bce97bb076c03f80a497b7069c0ca4bd98846107c1744b8b854a2e2a5d8c2ad1761179624282a90bc92e7e23b8b9e97af069c25b850c97ab120c5854bd396be071a5e7c013034a2cfc5e28bcf02912f4613f82c0979306540c9814502922f2413f8bd0979f09fc5e74bd1853e2f3e0ec82c0979b11ac08b4bcb88ce045a5e4c149049205125e3c31705a52f160d28013167e09240a44bc3871214b25e0c00f02da2ef25dfc46309312ef60a28287028d2eee1fb80d2977305bc2618158976f068c0ca4bb5893a05625d9c37b06cd2ec624285e8975f05d40aa4bad8992056a584c42516112eae23c847f05652ea618782d4974f065c1408192974b12142f34ba382f2055a5d0c5d70acd2e7e20b8a42973b14cc3554b9b83562e661328194972b13245ca4b9783260a741218b8e972b055c1218197053a2e465c88196819b0a9c243836506ce04c4264837d019a0c125c9c1a903292e460c98b8f83be0a041604b8d82aa2e2e14e8196971306740c94b878382020a5b2c4c516c92e1634c839497070d0416b4ab182be053c558863e970311a42e94b7f86fe07742964b7d89920c0a5bdc49d0a1a2de62838b77870a14b2309c4830255182e06082f50c4a1a0a029c053004e182c3094b75854211f4080812c8ce30b1c3388675133a265424d8a5d0a36053a5b9c0a916e3076c0c94b6f8832165a5b6c41507360ff25b5c0ad07e214dc1d34a0184a228022b7c481055215bc2f24b69884e094c0744b6783d202a2597c16309ba2cbc0a84b6587ee0c1a5b1c4270b312d86258814295670d345594b5f83260a7c0ca4b5d88ba118c1d4462d8c2e187c03c862d0181082e0bb822302b1082610582bb04112d6e29681dd16b306840c94b5784860b020a6c15d0299288612b81968f7701042fd47b985aa1766510813a88eb0b142fe429b88ea0a6c2ec47ab8f7602d43d547a98f7202dc3d44b55812a00e25a9c26f03292d460ae84dc94f71ae436b84dd14f615925a7c163029d2d360068a129653085c0f84aa584ae2a92319c045165118761f782b28637187418d453d8a7a18cc09d4b4b8942002a1b4c36914992d261d782d4968f26f45a2c9b103e12d0e0da81928c8319044e746ad8bae1ab25a0c3ad05a92cfe0d2801302892cf61078a689677003c0b6803c966b003c59a4b398a7212a259bc161029d2cd60b6814496372c6c0f94b3382c204e4598c649029d2cbe30086c2965b09bc5364b2b859a002a2b0c57b0ac12ca608d8078964f045c08246eb872a07f43754b25836e053a591c0450bf50e4e4ec8675075e0e4c565cacb05a90e4e1d78392964306b40c9466f8cde0b52065c0cb02592c7e25b84a88de31bc42454b1d820601540414b1b93a20e5a58cc1391383270431a4b178d661ae426e4b1582da055a589c2470b2d2c4622d8442961f02045854b0d802e0b9a585c2ab025d2c2601a824f01d12c1e20e841505fd2c1629c843d160702bc1d444d98af61362580c30909e52bfe044808515fb076c05446f3836a1bca57dc3d305e92be6152823095ef083c0ac4af584320542579c3cb15e30eb41d34aef887a02bc5544aed857a0afc1034aeb843607d2509c2cf14252b6e1ec8ada95d30a1c0eb82c095cf15ec26e4ae584320532571c3af0a892b8610c81f08a8315ec2a04adf82ba053a56ec6db0c892b562618ad4933326640f84a9987ae2a6256dc21d0acd2b661e982f295af0dfc1814ad582de055a569c24903112b460f48086959f0e1c5244acd872a2b2e18483cb06092b2624e8302958f13041814a91866a2a42562c3ef142a0c141be830515520ca455a4ac38a720ea41d383dd15692b062de85bb0552291a4ddc2470b2908de1d483a3000a0f2c4dd4233846e0adc1194abf861e0b4a55ec1b502a52aee0b18150957312e41df82ea956f2aac1d44ab5886a10e424c4ab3802a0b9a558c9b915252abe1df8aad874e2aae00282ea955314e41594097812e0172553c4c302ee08840ac4aa5936207d2551c5d50acd2a862988a9f895a12a254ec21b15052a6e1d68396953308740604a97863a0c0a54ac4c106420c0a549c15f02712a4600883aa951f0dec1734a8989822a22546c21d02a52a2e30f80c08b7f1b6c2df465f8d9e1b72318c6310cbd2a261908304950f10642ca4a85859612bc2544a8383fa07c2540c309075a1b8253fc30f05e5)) (q (ReplayFast.packedGroup 6 0x22ba130c66104c12ea65d48d3d11a634fc05780ad096e228444988ad138e34e445c4ba9896e34f469f8ba90cea347445649a3858e268c6704d3f8966235a69ec4ab11a934ee45080ab112534e61638d0110ca30f43418c029a6f24e425689369a6b235c25688d4983b180432c8c1c99c7338c0434d1f8236347a699c487025934c62fd8d1c92d312d44b44d158bf63452685c1b51a1615da697c3af17d934b602180028bef0b1c2fb4d2b83ca3192694c2171a4f191c32b8c1c9a4b01040014d178612345a5d4c3af1751348e02185fa938f2ca44e38d069a43195c0f94a79858e29e268fc3d9018131fe63f86ba9a3b07f468a4c7b83fa31ea666c1fd1999346e10b89c182be270409d4d19808a17f268bc08b0075345631d865718491abe21486af0a892c8e1638b2292d312cc25589689a27058431d8647166f04e46478b369a23054c0da8a669a1f12746524d0782c2341a686c15b0486055a685c5d50a452a2e54586529a130b1c61e489d812a0172447c88f01562272683c21702a13416111815a8cf70f5433d8ce09a070d6452e4d01893a2e5e0e08a6918822e5c3434cff8c7a19646124cfd8382315a67dc15702b6090c0c54cf98382064a455c2d11155274e34889d30c3e33de07980c0945b086c5164c7b937a31ec27c467b8cf60e62377c6590ddd33d62fd8c9899e712ac4b74cf1896a2302677c311075e288a676c41b01c533a604a800519d133ae1888a5c99d32d54633cc670075339e246849506c10386070803699cb0f5417a4ce3810a0aac09645f78bee2fb2511c2d5144633861ea82f281c3038407284250075337e20a83c499bb123424983fa822b017402f846b0229336e0cf8194869f0d3c24c4cd988f22c4266bc3cb18dd1f261f7830488db0174236806085130a2414387c9057a0a2414380a700b93356307863a99a729c409e4cd182e60b02666c217199919be162866e999f29d452e4ccd83e21b9c55ec6530332265455e8192999727441ca4cc986221ee2663ca9d1456297a662c68305e5330e15685728fa706fc0ad47c980c20e1c02e47c7853a0b023dec2b5057a0aec118818b02b11ede24f849d198503b63de80ed0f6e03c43e440ed81ee03b23dec7bd0fa603bc3e34cc1850604522dac5b51981330e1ee8bf9074d330614285d2997f0b041118cba997b123424783c8997705d40ac4cb988fa04aa65bc24501c932c61d38cb1056532d615581309967076c0534cb188b60f22194c3dd065231b25a2c13b168a18e22f3c2ad0bcd06ce0d98caf833e0b02656c63d0cb22bda655c1fd15ed32a612b8a6c994f26e44d586a902760b5426a8542994b18ec32b8af795ee04ea651c13d14e626d257bc15d15ee07c2650c1790079327e128859895271aec31e8a92990b32145904a9382be2a4c64789ec993b0c4416a4c9b86520f8c1824c998c7604ea56ec21d02a22b7452f486b993221ac4464c99875e219a570c1fd15c1184630886c2992f0c3c16a8a2315b132560c981b5029d324e25086ca9923057c549814f191f06645a14c8d88b61262645c9b90ca226d2644c32d06092ca60fe8b28990f06d45904c85836a2cda641c1fd02c20c3c3dc4c818d76085c63fc601136631f6510815298f726e44d88c2498f30f2c10785790ae931de0d48b9898eb097c21789d298e707f4638c25f085e2c6a435c3af10d5281e1648a06958b13045624a3f82da28fa62ec37b18b9111e299844698930b1c0014b8d837e2e325b9cc3f16e52e565ca8bac971306ec5c44b55801a2d52557c4b9155d29861638a608b8712fc62444f1897e13c20c3c4590b8506160c382bf03090eae19983aa8c3b02b430e4b6d88ee2db2105c4bf0415152e20f854a98df13241834c01890a3002602c4c1180906c625b81b097fb0abc5fe4c6d89920c12500c42314012d8e1298b6297b30b2c5ec4b67871a2d9a559c4b515652c3625e8b0c80b7119c02d49fb875e2b641e989fa98d70c5c16a4be382b2056c0b5816917c531a600580390156319e12780e498cb0e040524c63859a13242544c61897608040a14c5f83fa21aa62ec495092e0df417382e509720f1a223c3bf074e00143704445888e12342224c5b87b20bca62cca570c85315e263822b02b5315622f85d298a70a142d985d289c7079c2718c2e98a30afc15e8202989f11ec2f34c4d87ee0c123dfc4c9163d1a2e25f853513f9171e22c85c6868b1a2c1a240ed81da1efa53dc57b14f51be626384a88cc3198437c4c4b8a6e0fb41594c49895a160c27744f1895a160c2784c478ad617a22a4c5490b31172e22e85ca915722ac459433f98760cfa622c47707f5310e21080e8988307040ab454b849a152c2cc4c3f83c202a261ec04500050f0e1e083c3093130ee182837d060d30e6071841b08420e8a61bc287040530d629786aa986714c42e485bc98631ae431a4c2f86fe14b2616c2cf0a662c7a615c323060928660028a189853070c0de82c0984f153c1268556945f123c2488307145e0c02612c13d184729cc0f94c2184ae06521d5c3b707550ba616582e893e70e5c4f985ac8d6f12fc54246318a6217242de85bb055a291a14bc2c90d6d047614b82610c62047260fc4c1064212bc2794c1d82a607d4510c1b514411ab627d86ac98370c240ae84f4983314dc4fe46558caa297260bc6e503e5) (q (ReplayFast.packedGroup 6 0x13ec6b2842f04be276c41781ef058a0a5c4de83ad1ae614bc46c48b3858a34b2417c4fb0d3b1a742178d9b03de0b14459849b1a722f3c4174be989862fa26e2c52f1b8a0a5a6e3c52f0b06153a6b2cdbb09f610bc0f782c504be35946cd8297137a233c46683ad0a5e35ca6e2c3ad137a35ce4d886ed1ae607ca6e1c15d02a935ce6b985ac8df314bc37c4dbf83822e9c6df4dc194d231045c5826c9b7f1a1c534829d04e136f621789749b770e4408e4db98b92141259bc99513722cda6dbc1510c8e168e2d185fa8b57175c2d54db58356098c0ca41e583ca029a29fc5c10af614fa5bdc193037a2dea6d6c1991acf359c0ca4d4d89f62612580c15d160134e61628d22939329b45908257036a272208ecdad0166353408e8d38938b07dc0ae89c49b5f05843244dad823a34f26cfc4c1131131f648580ab124d198663e89be823b19846cf811d098236b43248c8f82c22352324cc8f137e095c0ca8197033206d409c864915c9323e3298651132a26e46478ae494e318f45384d59840609342a745a387ae168a2d4c2af0bd104766cf8661058a36b46da83d7023a217c69485a38c4627646ac411d9b5a19846cf8db507ae0864162811d1a5227641cc8daf0b4616a42b38a2b137d36be6d68d9f1b6a2a746d74db5858a34ec45b8d651b5f07bc0048dae9b6713ec4c84c8189f632026d8cb830a192a761eb83af19962a72692c631032d198633088b899ff0ebc0fe8a3b19fe1b5245bc3af03fa22d667f8d608cc319846d9485f87ae086c4f286950c4226c406080f715d5198616286611b5a086c1eb8d868cc3236c2648db10cc1209610d83d718e919863308d91099207bc45a821b07ae35d442f88250d321b7c1ca8ba1115636ac45b4825858a1964575825714da34944124db3899207bc16280091a76367c6d48dad095235942d34db19b5207bc004859b1b5f169c2544dad8cc223626c3c4fb1b0d36ae0048a0e9b530ebc6568d609af317246bc8c329b4f17242ab49cf8432273a6d0c9a1139d18b608d862c9b2307bc6ce49d184be2fec4e889be959714bc6c848e189f624f2330cda101662b2c33081ef098a002425485351a9a23826c1c0451101238627d88e08cc336840598d4d159600242628c3503de0b1446f8d9d18f619820d8c92912a6210c6c181b0995b07f46564acb959613ec0f784c5001212a429a88da959713140f78009095214bc26282c5093619d446b83af1596281a6d2c4fb11b5368e1d788d6959b0ebc5664da191a6367c26281ef001212a429a852f1a76236c34ecc7311ad0f6e34e83da98e70ebc6394d9f83de3674456488f911e36760028bc9834e2f226cdc3af052d2d0626280ab168136660d381489b2f13ec4864d95898a00244ff4d938c0218f459b4d918b0635fc2a8846507890a2614482029b1f32b435d48e191c602bc45348a591c202bc4524d599ab22a626c4c045023636244f24a7194e204e22d3c8d70a62236a08ec3d70432273435d849b137a2d1c2fe86250c02276436d81fb15322a341cc856708e201ac2d3811c83db07b40a940fd885e097c022811b01fa27926c6cbcf10b1362e1ca89d91a4d362631080c09acb10bc6b24d87937a1b6c5d0465f875e197a6c2cc3b067e123c1b34d8383ee31c26c0c3d719962baa6bfc5830aa91b3e69483d70d9d246e2c185708cc3198448d4c0d97822c540b68b3502b2051c0eb82a5181a0b025f4cad502de051c5f481449afb30345744d7b979e210a6bcc5b91aef0a8c2f44d7583822e52698c2191a4d2dbe2ab854f049a2dba5a0cb4118ae34c45b28487161535ce2e08d72829b07dc0da814d028d35ce0fb85569acb097c532418f8332063a5d4c217135125ee26289fe83df2ea40f788c6926324c425d84b112f535160cc8b529a632d945a0808118ad32ee0b08d72989b127c24e83f70ae907be0f78d3f093e12740048b1f1aca22b2612c221197507be0f78d3c968308ac1fb8c4d02b22c2406a49e79642279c53645f9842e17e2500c305140215d21a7c309168107be25b81ef11590d261a4834e83df34fc0fe81ef058a34fc6128d311a8930966128d389a63011469841ef842e1ba40cc81950326095c0da81ee9ae726845924d7186be0d7424c4d6f87e60d7c1834c6998d200ea612c4b7184918ae0dd862a966f058459b4c8f991e04e26b2c3af1a8e3592290c5d50a4132fe259894e984b22b46b68cbf1aca18f432c8c2503fa34fa6b6c3af1a7d0da627d8368997f2ea46b6892f197e12ac6ab896e9adb0b145d4892f096612ac4b8896f075e07f46988ca7008219444258ca9136935ae02188209ad306640da8b32997f2ea443e8d01128518ae0df8cbe8bdb0b142f640fd8c5603f268ec6751a39359e0c989e784ae279a32fc3d70436197c52f4d65893a35826b1c32b0609358634c86771599357e33a89d9159b2b3416a4d5d842e273a6adc2c51a31356607a8398926324c425689329aaf058410b8d070c7e19144dc89b1027229cc0fa4d55848e16626a9c2a10259354610b85fb1a4d353e25a84b71259353607580b099e317c46834ba9975233c26a5c4b31109352654581f49a8f07f467f4d45917234044324d43818203dc0fa4d41896e12cc49c48a3914602bc46e4d379a6e12c425d89869a7b234c05688929a73234c05788a0915f0c3c6704661815e) (ReplayFast.packedGroup 6 0x58458c40f992760f3c49440f7865a13d207ac0f5058a03ec50388d881eb0b1407d80f70daa03d4256852f04220c4451183ad1b8e35fc14581c501f221940f880fd17e617da07cc0f701ea12b407d82c50daa08441888a23075a371c2978d7f0516071407c869510e903e607a84ad01ee03ec16286d504220c4451183ad0a5e35fc0fb83d505da0b4468a833b01f117de34a8888838b130c62081c502ee3342108c5830a5e12b426183d50422206c4ff85a30fba01146c485f7041e0eb42b981590bba05cc201421181fa31d459e87dc81eb1b5407d80f701ea340430c8d01102e2214188869481eb1b5416280fb01ee130c07a816f1882084430cc3af19de17dc02287dc8423130c0b78c41110a07c407e8bf3131d03d636a80fb099a03d41ea8619075e34bc67785f70d321ffc0fe82108c331b5407d80f7102e0c4430c898f0b461a5444246d5858a03ec07b84c307aa05e40ab86911882083c6c48c7511122e6c3154695808a268a30cc42f0cf503d616280f48677160c29784ad097e189431e8659027618640ae820f09e213d42ba8389082e0cea108c6250c7a196409d813d0c3207cc0e68211042609640b340f98d06338207bc2c501f622e407ac3d5042e03dc4e980f901ea352207bc21707aa279434a80f70bf1186667b81f4829b12c45f440fb81f60f5c10d8c75058a36240a68619059a130c6ba86d5095a283c44446d5829a18646ba80fb09860b141eb821b1b120b3428d800b10be010c36a83af1b023584079862501811b561c88823002621dc4358c5f11690ff625584c3180a3224196817908fe13d420c83fc81f703ec0a684c30c320b341628d750daa12b4507888701fa23ba36ac0fb029a18646ba84c3058a221c61e8d61075e23aa348c4c302f2056230cc14d058a18641eb821b1b1231d44ba887d0b47130c5c7414d829a03ec2d184c1059a12b41628a0f11b20f5c10d8c75079e254a314c2cd021e2164514893a8b4703ec0a682c50c320f5c10d8c75079e086c1eb84ad0a76252429889470b920eb44ed43cf8436168c3238657079e054a30cc0fb12e50536314814d075e03ec16286d507ae2a746c083950d221a6430f8619125212c44598d7a8dab0ebc36a84c1127612c46c688b31ac11b562608951075e2ca432c8d608c5305341d780fb058a25cc1eb8d81072a1a4430f89430c332a64079885e829b03ec0a68619099a0b144c6885f008624e442b8d37179d1866166851b058a263410d8619129e057c6db461990be010c42b86cb102d0f3e5108aea829b03ec0598233099a0e4416283ff12fa25141eb821b0ee60534498885f008624ca0a6c21b0a360b1442f85a30086191c42781510d96057c40740fb81f6053430c83cf096222b230cc4bf079e12b445b88d6879f0b34519414d899a33cc07d84bf079e24bc0a6894313fe07c60038be8829b12fc10b89ff000e18640878d3904ae191c32b8197029a07c21e7c0fb0a6a12fc05982c50c52082c349887d008a30f42f589e50d321b544dc89b10dce25c41e783ad1afe07dc57b46e7875e07f42a1839518f207c2349cc41038207145c8462981f602cc3148971079e0eb42e48dc6879f0e441e74629999a250a1e8c6e9157a2ca21e7c583095a14d425f85c91b8e2a8c0fb83cf041e15cc2ba85db082a0fea1e7c1f10dce195c0cc86751b6109de10b8928821f0b1402185f881f712ac07d83af021e25d44c782cd1469043e07d83af075a10bc12f84fb11ae14bc6bf8dc703ee17040f986ef0b5903ee55f88db09f60f441e7842f04be2fec63889f30d261a3c34c82770c5226ac32c81f5017622cc07d845905ae0b541b9810e957f0b141ca89d91b4a126a551c52f182922fe2e4850c8ce317240d6850c8c332f3c42545a7834e1724283451b9b2222fc28d867107a618640f788b9115a169c25184c311aa33fc64b88d7075a2e6c2e48c808b4f18642cd81ef001212a42d383af195a2e12338c51b043222fc1e982c5183a1a0c36f82f50ace146435d451b9b22146c30c81ef0012356228dcc83115a22fc30c8d2d1aca07bc46a830f02c2344c2e486710d022afc52e83410a362a8c2864d65858a1acc27c8b3711a9320e696861903de00246418d5991b22fcc45c4c83917e235c45688d5075e320a696c00903de186451988d8960326744ca8a5d1602053a665c9b9041e370c09c4b8f83821a1c620819304d605dc5c74c819ab2155a5e0cbc102da2cd40ce886c954706645994947928e25141eb821b1b0214c42e4839504ae1a442dd86d715452a2e0bf825494570b1450340f78c4203dc0604a0787aa086c42f89d301f203d45458aea93a70f544e9839893b7155c2a781f70af207c45158564926724cc5e7884e915715e427a46198c32236a447c3d3199626fa0e2c229038a056a436cb8d0581186645f81ef0c32276c44782c510da3204447486d917e0f544ed81ef001221b437c84fb140e367445549db8c3234ec43688bf058a276c640c3d511b2086c6c349db83de002437c84c709f60b1435d8cad11ad21b643688b8917f36ec463486d858a3202417c3d307291a761e982191b15186646d84fb0d3a20bc6b281ef058a1862356c3d30d591866217825f0c320a5c4de849b13660eb46b98b23041e128c2978a6910d920be27d89db105e097c21781ef058a18646e288be93b7)))) (q (q (ReplayFast.packedGroup 6 0x116413e810c959328c41918ac89a0b06dc2eb87650ef60ab42f14d0388f20d9a67fc271053e064a67bc4b90a662ada679c04310552aae1dd8a8715560bdc6734aab85ca0b8c002849f07512a1e1d183a5093e2aaa4eac4af13aa307c1288a87151133c620b849899c30b3c23d843e99b30024243847f01a1281613582c08b8f09f42e344eb83ce13ac5e144e789ce2812668c47d025d28660748499048a11fc06b40e784a6109c07347d1854204c23e2c0c50f87122409647b3943228923d8c463070612623d6c7ad0f861ecc05d87b08f8702d405b87d08f5b1f143d680b90f8533362438bb2999309fc14f82c09533005c264815702b2268c54c82a51af933161db8498817f08741ec80be995b049c08f8081032e2e9c1384a2d945a2baa650c90903fa23c248bc8f503fa245a458c8a902c622c23f3c1610fcd326e10b82191131325e24183f8951b0d34175431b863604ba472c1fd11c918be0fe88ec830f18bc0c346898d361a22517c479145d282e2648c6f1876282a4fcca8d023627e2547c47908b60edc6b8849914122a3a640c0d101ae10846404c8d823e03424f5c4c1142a18741f78ac5036211e45248c3b086e1262320c15313d603020bac4fb0c8105c60b8817505812dc60fe87f096a30dec19782e694ef11fc173837b104529261d38cd90565152629983bf0a9120961678a768dbb0cb401d4549904a0e9a287c0070951139622d849d0932288423c857718e60bfc12384e50a91136624e830708f230ec1d387b71919135e26486dd0d8215ec524850f09b2135c0ae830902b231b410783cb14bd29262bd84c90dba1b042b085630796083c182815906122d4234fc50d03c62f0a061c6911942030c34f41af835e079c54c40a5814a29245b84c89823e294c641c0d1190309140744c79815a004419183ef06020c1424e84a318be1b8430e8b5d06f60edc50546f9859612e437c4c73898a15c262fc49d05f20b9a52cc4bd14b11f062fd865715d51eae3d587c0983b14e41d14bd985962f62542c4c1150930562ac8ce497f7071c59042e1800a0b825f4c3d5134922fe25988be8f5f06d43d74bdd8a6a15d25ecc4b509512abe0d38aae977f07f45a24bb5842e359a345c2cf0d15268668486831a051f3e0af813a8f5f0b1c4d0814e8f471f3c3d1801f0f5d1b1e36386528f9b0b1c3e64ba986b22692170c2e107512e4603b89f7029d2e3e0af8cf48abb0ebc664429b8aba0a6a3ebc01700151f360018cc48f971f343eb80b70f951f3605c80b50f992e162bd8b2e967b1b6c4de47a1804600843d0460784321ba22c0c6070b012ce60ef818896632f642cb4b1d88ce330256bcbdd007d2afe0ac81d902b52af623285b89243106c21083a68d3f108465b440f856e0ad4101431b854e034c0954093881e008426a831b0125122e4908dbd12d910ce245869f08652abe25b8144954712742824a9d870a0d4254cc4bd028929a61168231098e055a499c38d126528fe2648c0c877b0ef449847c784821f1a51ec2c90bf528ae2e48c330b7611ec22d8440944713042544a2188b611ec24c4a0782be2cc409d49ff92ba10bc4b249f3923224f4217893493b70d94066848716162eb24e9c5d30a0d27160dd8b589347005c5da497d9296254c217891c929311742214947810634cc0434945890e01f4095493383d20292498c533075122de15281dd058122d62118592915f1424282828f147921de29983bf074d0bc618982f090d711dc24c4825904a1b822c8c591084e034c06882a7045d217e12082470aa1213e13f8202904b0bac5cf83a890471b841738415177d17662ec82d289df0c9456b84ee901f040c23e81088ddf01046d046e783ee2c6a08cc11900f11b5610b86bf834e359a315c4c70c551a5616385fa8d270b1c178467b800a2c72338c4b30ce1197e15f8a3e8c5312b45514619895a371a2fbc4b31b55111e25b8d9c879f0b3c59c42d18972111a13bc0110d7d09b62998aae8363130464d41418982322207ec00b094a03f207ac0f5058a0b4445786831456050461e8865038a23620a0c0f507aa0b44187867b115e19fc31089b11a86085c45c410f829227140a240fd94d2310434381c5053a09b207ac0f5118d03e629884b318c503d607c84c9059a0b1408780fd01ea011461e885f1ac20ebc4c68d3f141d03d607c82c5021e03f46ba80f50282132416688870cbe22146a58a0e828326241eb821b1b1235d444140fd81d606c40a0804501fa217c4c841b1899236fa0a0c887104a2222087c0f909920b34162814117e6043c61e8d6d1ac1043e07c8141059a2fcc680853509920b340878da9163e21d20a0c2c5028203f446d414181f2219426480eb1b7d043e61a888481f322e408782cd01ea146c16283cf1312002c0a08257032e06540da819917522ccc02180f9002621620a0c21719e218a2087c4c5059a03d40d885350952043c12b88d5059a146c0058197032a05040da819904ee24a445b8cbe84ef2ccc456410f83620b3429a84c5186a0b340878b1f075e358432c8d4704ee07d20d8c1b10beb097c46d41b191b613140d88393859a0cee2628c34836310bc08783af18e60e4c6b0865703ea085c45981b0821f253c10b810f13ce215a168c0f511a90a2e2e485b884232aec2fa8c6a83e312cc50741c5898e0704682869281f7) (ReplayFast.packedGroup 6 0x2d42144c005011202141be828915f9120e2bb857319ba36fc241841909310df61be8afe8633146c46041db83b62f4a0eac37509a6075434283188407080c2aa4441973e0e242844427852214321edc38d1b010e1610b883a86a3082412a42af8de21712144c38705cd0a1e0fe88cc84fb2ad455440e78cd60504073424d87b617fa100c2ad053e16ea080c47d0542040409741e9890235da0d0c37b1aca2834145417395820a74117410d90f6146c440407b8fca2264458403d9b4e00f429884b30b92153c126807a81ff124c24b8350812f078c296407b850e0684160826b0b76065c1568ae8807b14c425985c90a9e22fc28383850fce0b3c01e809709120abc03d85bd0b9612642c28a4680f700f445f87e7059e025c157848909661724283807b0a62153c1c282cd0512002416580071b4e093413f82c10a52079c0f484270b5200ec2b58db0812f172429885bb0516117423e8101088101ee01e85c90a6201ec2dd8b75051501ee01e87e70966172428385310a9e369c1268c0108b22ff403d826703ba2b4203dc03d08b203ac29884b30b92153c45f8507070a1f9c16682cf05120b2c29d859b0b7a172c07f8351008e01ec3cc810d0e7501ee6d3803d055e14c425985c90a9e09345fe88bf0a0e0e143f382cb0b960d4400384590b7a03fc04b82c1040212940b9805d00f6056c24484990b0a0b343fc85d882e709342e4853104fa16f42dd847b0ad616a201ec531096617242a788bf0a0e0e143f382cd059e0a2400484a51b4e09340b9803d04fa16f42dd847b0552311a13ec27f053a22dc13e8a6882e70e142e4853101ae05cc2dd84f30f8d05ce12682a90ad6139c0b985e8851310640a2828b0ad229120a2c45d10d500f66d38531096617242a7824d117e141c3f38289028a00f2144c2cd070a1724298828909d216ec2db847906c116de044808503b63322274c385059611741a882cf0012300423d85b7010a110402b810285130a2c6198c0104fe0a8c044808503b60b020a2c2cf059a0ffc20c8c450ad20a2a01ec8bf0966172428383850a62153c274803d0c3216345208d78807b22fc25985c90a0e0e1401e81e70a5900f629884b30b92153c45f8507070a1f9c16682cb084e001c0a2803d0511109e2118338807b00ec01e8933084e0d22144c7e70596001c45f84b30b92141c1c285310a9e369c12685df08ba0a241a845df89661724298854f1b4e09344278c3289d31f9c25288bf0966172428383850a62153c6d3824d09d2123c2fb85770b2d13a63f380070966172428385310a9e369c12684e90a5205142ef847b109e16ea2efc28b1866177c5e847a78f561ea405d80b90f4d207e17482028ff31fe41ea83d7119d1fe61c888948fcf12cc2988dd7095117de2478dc48bb30f2c29885f7074e12cc28788bf0b92141c1c283410a9e369c12681f708f612642c68427084616143f3803d0dc20c142c885d911920f6440f893f132634bc4b345d991e623e448188fd0bb21fe26ecc45d08f211026ebc8bf0a6212cc2e4854f0a0e137c2edc38516b505ce25985c90a6212440b9847b0b761f1c0d0850709e714a45ad4173849a12cc247828b18660aa42ed87c7162608bc294817309e515661ac84fb0ab20bd26eac4c507da0bfa372c6e5136936766ce822988761262111c22904460b026e9c00d165527e60db89f89ba300146ac83048c5b01143164acd8cea27645664dcf896e2f3a6e6c095128d277655784eb13b9372e166811d00153726264815685e30b1c1784b5186422d4232dc5c90cb522ee16385fc8a9312e42a4443d859e10f4005489982be059445d48959122225444c4dc782ca239244ac3d31129203e004880e9b8b176c2cb82bf0a591f9e0f381828fcb1fbc3f387e48cd7109c1298596830f07ec335410d830e04326e1c017029936fe248849707f536f61ae8dbb863a0c026dbc8b50b260edc3704da78a6212cc6d34db196d2034a6d5c2c909f10a2e298828a9b372d941fb84c50a6e35fc5b580ad1a5a18745478d9a982b0b2460a4931877e24c26cec2b3075231461f38beb8776126251dcbeb14750e2e62887c686fb0df41c5808496a312bc182830316a212bc6ac4d9b97f20cfc4f5c0ad13d500d62648c6d006a0562170c4b9077e14cc17182e10dc1364605683e101be034a528c7b314a20a0c08b4d8d81a62da42ba4cb3870232ca312ca5f0182189436f4d8b88ee110a6c0c3870a1135fe0028d7d898a0fb46bdc2b31ae70e9c1838c3b08f2116c5fc84989adb13ec24d4d698a6e0fb465847c784fe1f1a6b2c47906f612626b1c4230b29356623f8822882b12bc0088141152228c4602841508c611fc5a8849894470c8426083ed0609246e1668a22866b12fc48d40c385960cd40088a910186002a531ca6114c62baa5e6c10b020a0a0c5e64cb380fe32ca58bc57b162d352e26481589a93086455d4ccf8626333c37d4cd599aa009a6a3cb531ad2299a6a1c51109b52c2e58580d69a6f00f401b838b06711f4608287d1021130c618b8165027630c426e4b8584322e1221ecb05087a2d4c137805b021134560ca819304d2098c68a45d98622057c2ec4d3387c6358a697c31702ca1762696c3ef09b134560dd82c097d71aa427c44d9893e13641594b57860e30ec50647c383b62faa22cc2af0f8509f60f38b56821b)) (q (ReplayFast.packedGroup 6 0x741718321063a0bdc1f783e707da126402685330b9e2dba026c44919da0b8c16282c9116a235c46c88d50af61e3c3c487910e4e0db420683430d120ed200ec4b50b3a20a400e82e7063a314417b401d852212d42ce8a311052001400a82df002e2b1c1818b7d094613140c282f707de0f9c1dd839b077e30e424c859300b60074415804f009a06d403488d501261c0c38384d50e25024e1ed81e1014202246a9819680d30e6c3e88087071a10f4457404f858a0b1c380872f0e2e1ce41c6841103aa1cf2026c8d5115a22e40b08b33009e1d4a00ec8290b3a2b1c18184c50b260f9c24c84a307de30e45be818501160e3c29582fd0fa2184c00e81b5038e02d4149829f032a066427f804d107e21545998842809b022c02687050f0e1e2c13980f1089e098200ec08b00d2007402687870efe1d1438f80ef003e1ff200ec7d91042210c0db801c80b7016c2134069858e1cbc39c873f0e5a1cc40e98069012502d665a81c7056a0a9420781170e6a1ccc38b872d016a328217ec087010a338c1558db5058208cc1a842f78592234a148c4b50b3a0bdc3348ab305c61ca41bf829107020dac24a82fd058a1c54384870108ae0d0c34686f71052151c1e3839d0a1d1c5625a859d05ee2acc171872906ba0bf451882c30b8e0e7425445c78592214c409808d1101151e29d82c30b8e151c38a4729896a167417b82e308fe20a416484990776234a382c77d0e0a013439b4331868e0cc400886688b3b0b1c463450b8e521674395429180b60a442854829858e231c16483dd11a5112e2258432904f005c3d447b98596278a37ac1a70d991ae61df803c87d714e424c8ab507d60aca31cc61d07de128c18345e597fa120a2e2c4c9074e213c15945a5898e312c1f6884f074d0f1623183c48b3f371c5b8456182c6136a0b4c16902d60b022a2c919126a03d44784543859225721a8c59306a115060f7849f175514f623f808488ab2e9c1604385836a2d621a2ca7514f90c56552819684eb09d425a884884eb09d4259885684eb247c255885503fa24cc13a8a830ca6194436b8ca7075a0ebc41681ef093e0e9c1e58a5f1052160441842758956215448f827502c2057424e820f02b2209a13ac315075a09d218ac4ab10aa247c49985e503fa2d1409d8639136226d435e86350dae26e424f84b303de0c541c883a7070a07bc24f83a7061220a41e5820f058a2eb41f685f716fa2ec44188257093e086c2b0854109f216942e085bb10790c5635c82758956215448f89330bca0c540fe813b0c7226c44da86bd0c7619d416282d70a86151413a853d0b3e11542e283450de91ae61d7882c8bcb07f409d863b0cea18d435c8b45041e12cc25581ef093e12743dc8b49075a179441983cb074e21346a58a0115ce2172419c4ab096607f45a2813b0c6a1ae431d867516921ee41d685e5105a212c1d681ef093e0e9c24e83ed14f620c22f2c20f03de127c1c283a7108a086426e857913510e161c282170436210442283ed108d0e161078385109a211441c82190bca21721c2c3850bee2dac420821910a10e16419883504320fb41c24933923e07f42558855061e24cc5a482d5075a24fc4c9820f12ce0584413499383fa07bc24f8a83168a194c0b0899d1326211249fc91f09562154187893305aa0eb45a481ef093e24fc4e183cb074e20b24e1c6c7150524fe48f84ab10aa0c3c49982d5075a2d240fe820f127e259e09d8635133a1ae426e85790af6259c4d4c1ef093e12742ba83a710b9264e1d38967879629fa49fc49d14a924ce68e891f8942127424f8b1f107d23fe00781ef169516060f785808bcb07bc5dd8b63189915be2b785e5060d18ce0db8d5d13ee18ca2c0c3ed09b10ec61888b48847f150c14a823f0b010c361d8830d05a919060f78c928c1718ec3238c9081b7104406d42f580b22b3a125c24b01d1028e1c380a28183105c1fd40718966155c28683ad170501be645889480db0b1c03686410182182c310806f13c901b616388ff0d060bd4038806d135123fe3008c4900d6054a47ec57b167a158a47cc35914c1198610c866081b303645aa48f387720f7c1d146af84ae1aba0e7c31f07ba0c12024c049039e0242466c41b16a904ae309812b090e0c1a45bc24f181d22c60ad8d0d19f60ae411846af893e1abc1cb41ef896a07ba3d0c2190f411ed647f80ab123d1e961eb821b01811e8e0da8b94814f330424a80a683df07bc46047a193862a0a00ec7a30f421e9400e87b4913333fc0ca433595ea08640ae85630af213da154c583066a15d41548c4e912b07f43f3441f8aa2155c20f8b128b43107451040cb854e032a130c5a104c217122efc4790bbe376422e86a490d7065c63b8c28909f116c5fc8a0a907713240088c2b06461fe46ac83028ff3317454b47e782ca04ea272c49f09c91f96515803c8f8b12b45654559858e15623d8c04513f10dde0558c8881270ddc04945ab89f616aa19ac52f06691eae1df8cf68f5312dc5e44799854e1f1239dc00f147d1bc60558c8c835f005c0d74685801e3032335c0ad1589186629b8d7e8bff11746b245f7815a34b22efc41d0f6116d622f85b48bb3130c5d145a9891216a22e5c4c51add16de2988d78890315d424085728ad72dfc6e44569888e002a279ca17029d13a600b89dd1619139e002837d8982) (q (ReplayFast.packedGroup 6 0x27ac1e78233009a2592065c2c512c606d41638957006637244a0821912be064c0cc80fb019507861628963058e255c164895d036a00cc6e489410a66064c4b081990c0e032e0d3892c80670b14164895d036a07844a081b710f6093c0198537019500ce16282c712ae2504164895d058600cc065c22912c500ce26286190b9631cc18285771426002c21184ed01960cfc01980828453057457a82190451093e16281e1128206dc43d82c712ae06d41278301060a0d7c26282779aee065a127c2c50592257416389570586093c10b821911f6258c0568a1f1b35093e0ae815104530c5432241e1858a0b244ae82c712ae0b0c2648c6d03a212a427582c5058e255c0da8bad041e1324686815d0592257429b85390a66258c2b789611ac609cc2bd895f02de2efc49641d183de13620d0c0ad13d103c600281ef05cd03be518849d1855039e262853716ae15c2072c26d00a622d42cc84c50c3214dc12382eb0aee0eec5ab40bb815a3204243847d0c71028e00e8c6d030901d61dd8c5104fa367452482fe80a70edc18f80930f6e0b8a028cc8301ad011e30c858105d5007e16482c7003e25b4023840f071d011e00e82c90512007c44082c712da0e3c0288c2b099213144a58983139e0b24163801f12da0074028838f06460c040238c2b05120d9c242848f0992252c44081b71a060d4c24e80110dc20eb4262898317ee128c4bf863f0c861aa452b8a4d130a06842dc853f130101461c7834d0592007c409897f003a0b1c4b6838f0512028c2e3805302ba014429281e70a0201d41848c6d07b6061203ac4db0c22009a029c2c9058e007c4b680bb071d014614480a3003a007c2e3870d071e039416c870b080a0b7416d83090e220b24429881312fe2204163896d06820b14000815d004e014c306860f03a218544fa86c100a21374229827901ce31bc1a98a0900ea01dc3878471053203bc21886a30d421ad434d857d0765039e0ae801f05920c2440982890b8e009c307864700020d044298053033232544a540e58512028c00f85c70e220b244bf801d058e25b41c78c6d0e0e0bf42698703030a094425e801705d206242a581df029102ee0f08702803f167400f838f003a015c2ce801f015e0e3c1cd80bb076e011c1a58d9d0876128c17f8487069a2f3205dc057015e0e9c251830480af02bc1cd838305b20c7c11483a4808f0d1c1c74035841e035a00fc59d003a0e3c14480f106f6007c6818537098a0dec62583a303de0b646e8401f871e2a241c780f106f60d4c14484270592007c07383671a06123c242836b196e038c0728035025630ac19182bf049e128c61782b3022e220c45186331299007e1c780f10512109c00f887117660a244438883071e123c243847906d6164c442857b078d007e1c780f106f60a24213801f002230ac19182770cda127425184c909c60b44370894505ea34ac54782b306ce36dc0238057090a02ec119812b0f960d0c22487a708220dd43c987470ebe09e4302412b9216008c148401f81e20a241c78427003e0b6c16c82dd05f228241d2812b06d622d405d88d71126079646a81e5073b15ec46c41e5876a1e5a05dc2c90e4e1c64011811b124e228c2bd89248047242c483857b1211007e078837b05120e3c21382d118da0d9c666848f090a164c119801f0e561c7438c87210abe02ec485401f871e0b4446b80230512242c48388f70fee058c2bd87850eb6007c0f2871281e303c4180402391b2008c3a382330891008e08d80b70ffa2474491878100462b72078c38f18de0a24213838305b20c7c191839d060e038c25184c5074608cc65c8a4308f623640788879111221c410e804c81e308cc22780f1043a1d0c3b880b70e3903c648e821b01e1113e119890d11ee08646824449817202dc3a1442787de02b42138a150602128c16c83a6884f02b41f7837b084e0b642ef83a4884f0c142518d030c390a2616282891181103e00e8a888697118c66242898512103c1a5859c881f0a2400e82f7058e103c23183b71ae2231a207c37b01260e941d384790bfe128c0e7836087b72b4c36643c78f2e1c9c1dac0b70e990d2e18f834b1ae10a2616282890a860b24163896d003a0c0416c828905920b1c4b683b516ca260c1628543152a25fc1808c6f060e0c2416d83231296128c4098219078d0ed616482c50a860b1c4b68a9512fe24141da830905b60b64191801d102631bc183894b0946131410b8983078f2aec5978b850c8a15e44c089b113310ed616482c712da0e8600e8300873b2ad460e42898b3a00741c78301060e0c7c16d82d90646128c1d383a3148611f41a682888737117423183a4871f0b14460438d8022284a1b6c8d104be227a1b5c3bf0a660e8a1a8c2b3074a14cc65e43438f2a02dc3a543398a161c8a17ec7110e0e133c3894293811a057c5c842918f3e1e5c2af877884e71e7c3b585150f3909861c1833883d3175c51641e182ca058c49a8a99129507560f783a118c5074e25c853316de11a422f87aa822f045c3ce878509a61d6a08bc1170ea2133c3ac411789aa13443c140f182361d0a05ac5bd03d216e2050c31d05c60dec54b4093800a07bc3704069815a100202dc4c11541013e2608824809b175c3bd401d858a2304164859d105200741a3834b09320f9c469401d8b3a12d44148a310522) (ReplayFast.packedGroup 6 0x42d74175800205d2218c00113dd109e0008d22884700043dd44218002354220ec00118fd104600086ee881f00046c34409800217e2202c00119750fce0008d8887b7000468c43c78002269a1dac00118790da600083688767000453243a5800217ba1d1c0010bd50e8600089ac873f00044f2439d80021aea1cdc00113790e3e00084f8870b00044cd43798002126a1bac0010d65000e0008002869700042a643438002287219cc00113650c7e00089cc863b05fc01b431b800231ea170c3bf05c20b44171847712910c561df88771262074c6c54303802230ac1918a7706050bfe0008b8e85fb0004549426d8a722f62050c0a104d90be600085fa85ef00044db412b8cde0eb4095417390be05ca03ac07506090bd61c88531007a1f941d68257111d0bae1f7861d015a35ca173c16105850b960fe87ce85bf0eb401e42dd819e2f5406942db898e15cc24085e702b50b661d781fd1abe3262164c0011b92352c0da820f06d2361c1a98cd6858b0044262832305890b1e2628005058b0c143fc83f310450b0e0008a4e856b086435f429b862227ea14cc0011b1d0a4e29982cf153d0a460008b46851f003c2b44151933a26541798c1b02a10a2653a813c84fb22ac2b2426d86d609b40e785ff060d02861f683e707ba12e41df81d30142126213cc4c9185909de0008da0846b087435f40fb9b5a03ea03ac075060508a600b837c840f14dc2d241e5895a246a0d7c4bf104a12ac29a85c90b06170c3f2862909ea14a43e3827f049215cc2ee82c0830b10d41de413186120f2c16840398842107401c412b87de02b41d241178be20542077cc670071039e441835912dd039623b8cf0817310642c28590816f00044f6407b980e042a03ac3dd1ae1014e18d80d0808f0c4c32a8b4e806700042fe402398760d9c681835080030b1400088c0803f23fc34240018002167200ec5711aaa15da000c2f70066007c029804700ea000451183ed0c32366c13680e3003a124418e8dbd1baa2c3463682e501de16642a58247056e0afc09881c700f632843b1401d85ee000429b83ed003e014c00e81ef189613941d3401d85ee000430c83ed1446007c02982eb05ce03940734001803a02dc6dd801f09d2007c17b804700ea000402980e3151209b42c980b718de045c10488d50466008c03d85a902561e5439280b90eed04ae09585130f1e13443aa412b84ee1d7208bc01f05ee09b4019852d05720af415f81dd035e08d410687670e361d9405c8022816f0bdc00f80b7092a2aac22f801d1512074408b80970a19045e00f82f7003a014c05b83bb03a20bac1718495045102de00e801f05ee07840298d71008e01d400080e31512164c0778499141a340c2a08487016e132454c856b1b921ef41048cb3004609e41e785d3022e1c7c39287270e321bfc39583390e4211341bc84090535045e0f288d6816f007c17b80531512164c02380750002038c0198233025601ec00b89a3177a2bb410382b7038e1d9c38d80b70e8101ee03d87ac81df2a24023831d06fe045c46a4001803e0bdc023807500a600cc00083ef00a22a24136859301460d4c24380ef093235c41b1837f18762c3463681170be62054441894d10aa0a4c49b40ef85ee007c029804700ea014405183ef151200cc1dd8bf70da202046e4807b0e9d028e05683ef142a0c0431c84a3063a11f45f583a680a30fbc0568050810f03a407182450341011e043801f05ee007454480ef030a07440518053008e282c54382df18c60bdc161839f0015011e043801f003a2a2407781850992011c13e80b3116231bc0e08bf6808f007c00e8a8905ee014c1368c9f008e039e1dd80e684fb007c00e80ef1512021c05182f704da06141048c6f16120c740298c9f004602b4069827d00a232b406640239942008c3b742798e921e4c05b872284ef13443cf4273900a20740b08800849f0fdc06b41e38d3e2a8a0f0c4b9077e09b451c82e281970054030404d84be07ca019c59d03c6078400f8033003a03bc02680cb183e06d46e482c912fe252c40981630eb2145c28a81970eaa1d7415185b11749078e01984b5009a007c28241e1806612d4026801f0a0a06d412781e10b62065a0f0c01f0066007425a804d00a6078c18e822905d60eec0658c1f01ca039c13681e0849f007c019801d096a013402981e3063a08a417583bb0196307c07280e704da174c15a85e303c3078446a422984da12d400282df04fa2a1c2848505051e31520f1c01f0066007413684b5036a013407882e3115e141455485b5032d078602681b504e60e7446b407580a600445188ac9064600ec62f849f03de0e0403a82e481971e8c019801f003a03bc54481850066021e00f84e8809b013401981e1002a00445b381e30712032c0da82c7128606dc43e80870452020a065c0330196078e12783a1049e078c1bf8033081e14b2127c03303c2004400a8b67009a06d41638943036e21f4043808306fe08a6243836083c300cc00f81e10cd1078e0f18b4283c300cc2ce80cb86420e145e1404d803a013416381b51b92231a026c4eb18da1672019c01d058a0b244ae82c712ae0b0c0e88033098a304a019c2c5036a0b1c4ab80331b9225040db887b009a16a4044835f04ed01360f082c512c60b1c4ab82c912ba06d40198dc91282074410c80cb0982))))) (q (q (q (ReplayFast.packedGroup 6 0x6d40cc888704320f4c0a986e90c8a22142968a0e86af0d5c03684af059628cc165890b06de16c440c436f96a6066453381b515610d5e2cd83d30a861a044ec8ad915f620bc1cc836f06ae102c22545438c8e150a26cc2f90c8e13640fe84af059628cc2a1897300b626322a1c2191a2111be16b863a889b0b34255804f1466260a1cbc96d0d1625ca1b9cdd312362eec5b48c4c85af19d44ec82d705aa0e541b9839688671fac6e988c6880f18ec2a1437388de113420383730865136626c8b528a87351409e4405859616c203dc03500f6228217fc26f0c62299a03dc14b04de299c5a98b2d1b6a075c0e382ab00f5080629885c9040100d62ee82ff00690e860f78d9485ff0bfc4328005008a0e844fa84050a860d640db815d0d26345c03b45cb8f42235a17fc86503de002402282f90c8e172c4bd82fe8bbb00d4432804505f2195c32381ef001228cc2e3c66111b116ce46384151181157e18880030f9a19dc2a5c3cb15e232722a3c3b707d5150629c861d07de10e41d380531902310c15b8cd087c714e430e83ef08720f8c6584035806a2192210cc81074d10162a3840510290bae29c8a8483e30fb46258d69074e125c6818b06823313041e7406f8c021964330403580de046401a8a79112500d608c8045074a185c1ac80348233011408c81f1074a26544498d0711a907c608c804503e20bfc26282ea85ff10144b741f1808a0e944ca85ca823314e408c8421112504664f588c6806b06dc08c804506b226942b283cb006901e64ab88491ba62022037c1f1110201bc0f880791b060e7c1d289b1132a19844c185350a1a260425682fe8a4312fc60841f183e221921d1c7c300bd07c603781f100f1025e25a82e280f301141d2861706b206dc53c84050aca269403c8097120d07c60f8806e867712bc17141f1895607c429a82ff897e2c8c3648045074a0d640db8565134a2c0410783cb0a4a14842bb428b8a1a19844c641f1808a0e9430b8d090d060d640db8a790aca269457d80791216025e10783cb13c101be04b806f1b0607c443f828b0a7e222a145c2cd1b06016c6e9888d05fe1f7a139c00d180a050436e847f013a0d9a0f8c06f012e07c41458dd304e6150a145c54112ed07c60a584ab0a96360c1da850d0cee25e4338803d06820d341d682d712b101be145809701d60cec5368b2104ae06d443e88831ba61f740378b4f110a19144d881f08677052c25583a3123621f2145c0970516157c1668045147a195c536854104ae26d44df8987067626222afc045147a191c642896e85170a2c0a584ab0a97246c1d1c4ab035a29b45908b5f0b66071c2948506851712ac0228a3d07460b2c14543a3808a0e8c4d58a3d0cae03ac4ab82df061229b4286825712e226fc0d7897285bf2d2416a82df12e10f1e2608a0e812f0f1c44083c7012e23242f1854b0abe2172139c14b02be09ca2a5c5e30a96260a1e3c0970b7e0f1c410884b0bc628f432b864710b2171c57085dd10ad0f1e1e388648bbf126c6a443c7812e16fc1e384230cae191c25a85c70bbd178e29a84c517b1177e20285470b960b1440a45dd8dc613142e5c405139e26222e3c4b50596105402d8a330a8e205c5708818878f12d416583c6831f06d40c745c38612009a1e3c423051615044b7428b8cae03ac519897315c226fc4b882570a621f92126c2cd00b5025e04b88c083e30b3429887e503e2095c26289bf110d025e46988c7012e16fc1cf89d7049a368c1cb424d953600f204bc5bf085610b4214839f13ae0e8c4d582f90cae170c16b82d506820dcc12688d7012e2192126c6d9080e03d4570824c812f0b341e381f1051630cc2e488bf098a2a8c15185e90922025a2e1c3ad075e00f446b45bf808a35aa2dec2cd10aa016c42b4421808a1082279c31302c613ca2dccbf1074516d60fe8a0680db0f5410b806c8ac3057c58c4511862615842888a5c8b6302ac4f145af842e104220ec219083916a65cd82c118522d622d2c0950071016602c81da8b3b243c51a89108b271a043054591856e04ba2a6cd4314b9143617c865703fa14344da44df905e2a0456c43c79542128c24e803d0b920eb42a68341117e2a8c0cc84df14b60f1a2bec03d075a20ba0edc1db032515c60af86488adf010c2104543808a150a1f1c3e301be014a17fc1fd05fd15ae10b841c89cb139409c455f808a157a2b2c04504ed157e17c8d308a9b01142f6454b843210422a3c15f0a87126c5924541808a14fe17c8d128a5b128c4eb85be8a2b0e6c28a834287d702b41f5452b836e293228bc503113114564d88c2285b714bc16d4513839e285463c89db00a1143653983c68a0307f4280450b837e05c216dc58305b5093e62b822b16822d941278487161d141610d8338868b0d1437d42eb8a720baa280c2f91a1d13fe4eb839a89f307f417c8ca489eb2b341bc420b9736271410582c104461f4a07bc17901ed079629981e4819b0334028412b87de28543e48c3b1a060c240954431843610c2192c499064a01d2276cd5f06f113ae44a84e58c7a0e72271c99d06e9136e29b8493091e110c47944d983320f1a269c2f91a41134629b8bd8899f07f41d78b1a897b0b3c60c449b85f2191a242c375166e0e3a000c001147511ee0008cf488e3000447e4457800235b2229c0010f81113e0008b168893) (ReplayFast.packedGroup 6 0x2a2407dca9507ce2fdc5d9836706fe07844ea40d9815e123408984370fa102d62128376812300d4456406d875a1b3c49d405b800a016a01ac03500d90126057843c806b00d406c8539059e012421e88a10a7e33cc29386cb118202443f54035806a03ec06c8539059e01240b088c7087a18741f78d7d086a10e450888d9075a035410c88c1168a08440fe87eb016a235a07dcd57112501266ab80491a79036602488d281ab14e430e843507de36f42a340b587720fac6b883270601012601a8049016a035410b80fb00d9035606a88d51b2614fc34186c3073a2e6c2888d3b01d6001467983730fd5035646a88c7074236bc46c40b580da02d429f8d4705be228205ac8c1016a01b40b0830f1a26364c34086c30a9a0e7205ac06d016a231c6e987eb0c1619d45e38c6b068219c46d140b5905601b46898d47016902fe59688a0816b34e4450406d8092235202dc5a519d1012602481ef0012016c51988d90432359c031c1990dd2235a02dc04903de002451988d900b6012400481ef146601b429880050432349c34080b5017e018c1df83ab012608dc1978ab4817f2a441df88d2816b012410c8d670332349c03680b5017e02bc45082f90432279c67940bf8ac2204a05ac04900b60864693806d006a234c05680af1142188c34088c1112634e462d80bf10560c2406c405b80b60122036c049001214c40f780350722016c519806d02fe172401e82ff1a4a0f04058828703da0e2c1258429016a16dc09480d482ff01240f780091466016c0368a91075a1a7446c406d8a36258c10c8d2713b215f202dc00900b6231a024c04916a6299c0368199036a2ac43f5406d809200d421e817f16a606642cd88d30f7203ac46088d71b4607f4036417f8a6209bc2e4803d186605fc2dd83370b4105fe53381c30b520bfc0bf8520835f13041f3832480eb1ecc2338a5080db11bc09e4049809201b425782cb146601d40af88d90d72172a03ac7b90fd501b602487b900da12bc1658a3300c7260c2b88812809323040248075114214e404880630fd5054e25f84bc8123182c0a986750a95018e16786cb059e12ac5198cf305f2195c32385c6809301b44ae88a1006a01b403a8063035e204c0af83110c16054c340860f0cea0be469c8ceb0052009c64e82d306e211cc2068451009202440e48ab0835f2e6c0d780430866214a0d7c2f90006143432386570cee2604330803d13060d3c0d7407580da133403a820112ba20244ab82cf0a72057c2608d7b07da258c3d089690951080603688a104020b3400582cd00b60a2c335861919360bd2145c2cd00b6204c4c0815f0f421132100c80b0c16080469c884a840327241cb4075806a01b446384c1180a0cb40a0835d11a614e403a83ed158610d423280b480db01b445082af040212bc165828b00861ee451982e50617086417acd6703321ba458c815f102d0a2e51e86470cae28cc14542018402010c29886b705ea0b962938858840314c43dc8a3d0cae191c35b82010cc22062157c2af05bf010c293882a855f0b7c157841508150abe16582ae85bf14ec26682df0086149c1b742df8a620b2c54282af93c60d5a13dc2571372334a0f6c531072200f43f28287075a095c373406d80da228401a82df03da2024100804310922c8413d81b50b6a258213dc2ed05ea00f433889630c9606ba0f6c59b03da010c172844b19520c7432986570ca2265433a89b90d52324440b81fd099e2d241868ae3182e10b4215830b04f60aba225c7d910ae07f40af855c83db0e4451e863b0c8e195c0f6860b03e626d40fb8287102d0b7e450803505be010c5cd882b086700341b9c095035a045218ec9b511ad0b961c8853105ca095c3f242e5872200f414383ad03ee07cc60b8657033219d45c188be85bf28f431d86470cae07b428682df11ad07b612b8195032e06640da81ec85bf0e440f981f7050f12b429885c90fca1544135858f0b5109360fe86e480db2284036824d12ae2024166815f00b625840fe850d0f42346c4e0804312c623ec10788490a6a0dca126c31d050e1304415824d1b46357c31d843305ca235a143c84b1016182c33a82df13ce2c841848219036a25cc50381af050d0c76021831d081714341008816863b010c256831d06af0804405406d8b6600d445080f500da20ac0218357118e13041e3cda300063582036c00d1ba601b4480436f8b7a212a1abc4ad118e0c7616683c6840328f430541538b26265a036cc77012a04540cf806d01ba0c72036cc77140a21aa01ac035114201b40a98d4710d1054e0368035114201ec057886700f6146c036800510c20df40a9886280db00d44508b2d00da00d445082010082351c42a420180f60be401a88a100da02ac0a5853f14ce2d4c28681d7038e0804694891480db00d4450807b00da02bc20582f90cae191c05580af0012143469486610b3901b601a88a100f601b4002837d06ae0dbc020884a86df00d4450835709b101b601a88a100f601b41b780af081602bc29f88dc86df146c6a388c280db00d4450807b015e01b41b7840b8082214a1b7c1ef00120be4323865714661984452406d8a360e6417c86570c8e146c0f7800906de28cc330806d0f690e66020884886df07bc0048a3305f2143432386570cc2256c02d896a82a700d445082cb095e09bc5338b531466)) (q (ReplayFast.packedGroup 6 0x15e40578305133d028e13c8030814322e404fc53900620b343df40318062219202bc201110d00c6050811b0062028c05083210982015c478809f043a1044559883e8147028404f8219014605d449e40a3813e028449b814b0062053419386b9127215ec10c814b068219144ca86db06ea01242b188a10a321ec2050c0a104022362050c031014203ec54440a1813e00d4018820101420fbc05685f718f2015c43b84a3074e0eec1db8c8101761264051837f06f622ba050c035017a228405780a101b20ef448640a1897202841df887703a60f741f382fb05c6126206cc36f006a262c4e3898e817b00d40a580bd121a08641b1409f813e036408dc201127503662ad809f006224a426480d900ae05fc49b84c9014224e449e88f101ef086c2eb84fb08e10366264826d0061027e06c803101ee08044a8817f006208044c884c9014226344c484fb00ae13ac04f881881ef00c407b85e312a103de29c84c917b1036601880d9009203dc26083210f92156c0bf895306ce23da07bc0d9009202bc01880f712a6253427d836711ee0fbc63c8877100613ac4a740f7809202bc01884c901de0284293889301ee046c020885a823703dc317843081b32284018811b01b206dc095834b12a504ae09588a0836f07bc29c8c63066d046e022855b09820bac0bf805702350366450855b0062036418a812b12a6253c0c3c4fb020104ae2ad8031099203bc04f88b1036a224c2648045043618b41d240d9808a00c40a680d9029a14e426485c501420f2c02282df09f2242208dc35111ed040612f82f681b30ca419340bd843a159203dc1b709f602da018c86503aa00c403d8619000a24ec49688f107de17dc0e484a3098213241d3893712520eb410c821102ea1ffc49e804902020f8a03dc6191276086c03d89290aca2284024839680f7186449d821b0166001403d893d09f60eac20782c911420f2c0ae85c518da14cc06c83091272113c49b407b800a14e402485c5055e2282018c1d50c320014018807b036e236c27d8175016e086464d81611b3e0722039c25f076500c601881d50c3200140398951128223dc1f780bd12a613ec09584a30c3a0e9c21483ad076619bc12b8309032e0c040da835306d102f61f781d5000a14e4577834e80e703bc449403183aa1864018895104360d8c4a9804911420114194403183aa01cc30c8031114202f446c80f789f61414164839d04ae057453840bd816618640028965132202f44c580f70a66263c0fe850d0af60104618885b001a206a07bc21b09920b342e286ab0796331c4c740bd89920b3407b403183aa186401883cb05c231ba039c619000a14e42e283cb0062012445040318992011408d83b5063a0fcc1d2867706a60d6c1aa820f0436084c30b861f16fa352c0ad8963017a0c240ae8031036a0b54169847b103201cc228840d011e061a1dec21902e90eae022825f08a50dce4d8839a864b13ec23a42e1972a0d4c17041d5864a075459580af015a22841b988711b2e356c47d437386e621921cbc35712790dce02283a5132a0dcc12f840911710dce6ae895286e3254c2d7885a86df08740ba436784360d8e0ba88b886af085c0ba41d583aa0c9459580af114216fc1ab81ef09920b346094357872234f446c835185f2195c2fa8aea869713ec1ed41d587222cac69e8b2b142622840ea8c6f06a62194643834a869f187421c8053124214e41f783a70c3a10d411b85f702020f22194c34f06510c965958325015e22841948045015a0c9c1a7c2f90c8e0cdc1a0cd5d12510cde01a88b8865321e401a8874864f23c401a88f6864b2cac0f784c9079d0c761f986f306950c3e45481fd1179080629b84c504010c3618686410e750c360b6865f09922c5457c8158860f097c18f41cf801e1ea2087c013034a043a0b9c4b70a720fbc056861d15de10e402989210202053465841018a7217240b98539020105260a38b390291038e00b81a709d22abc50d81e716ed015e63c80ad07de30ec50a8057039e2fdc24380e301a10c162e082b3085216aa043c3cb081d015e50a87c9015a0fbc63c81cf00ae014c043859101d10b8e1a382e285cb07f400042e1836a0d2a16fc21b07e5068629b81a08463132429b8201859a06862c084a881df132450a83ef187602b41b38d0306a21324100409f89920b340e78c2b0606004419183e703de2df407786cb06ce027c632416f9712132416684b7034e12a45fa85070a1211a46298bb70ba5055e0098a12829b0fbc0568c7915de1502080c3ef0c3a06845778be7020216ea066c17b1772053430c815709820ca40668a1482af2ee4260816f02ae0a941188241034e2d82163c537163d0abe1e583f2855312fc154428b83de0b1a143c4b905c102ee1f780ba83a70efc0e9420b8986082a13dc477145d092e25985a6847723fc5e042378a6e35f201ac1330069061e11d818681c7286407141af87ba06ba103c38f04f60bda100c3ef060e0c1402b851281f7288c26080fa80470fbc056802281ef27f406cc0af040e0ca4260849f0a66080427780f7059e02bc00580d907ce10ec1a840d98932036400c41c987de008e011830680af0fbc63c81cf00ae014424381c882ff13240bf42018b2a26ec0bb8d4a83c302bc0f041ed8436103a0f0c437077907261b184371555070e17c845682ff) (q (ReplayFast.packedGroup 6 0xbc0188393129d00c61278393121100be03e802f01d6008c264895112fa01cc4a9402f80fa014446c802f131e097c21783b2805f23040758023005e021c4be895304be1122017c031005e309469980510b2e0de41c282991abe27c40fb83ad0aa6170446d842f0b5500c602880f50046047400d8031014101f64608079059a008c08e86cb00fa00c442b407d859a283c26488b8809f23dc39d88f0805f013c017407980a201f403c808903de0b34365849d015202d41d78d61116609d205ac1ef059a1b2c24e84b310ae02ce02183c6815300d427d896480f301e40f782cd0d9609d4021847480f307bc00d82ed06f2109c03c407d80a201f405480b3096e24a2059c941093e127416680d9197e27f41d781fd159a253465386570da61a3c35789b4815302a4255849d00a203ac0118d4f11fe24dc2a2824f1a8224ec56684d681531274028808103de006c1768079008612cc280896080fb01f4044c8ff115901f6028807d128212741bc8acd197d01f603e8051093a02066d48d3e80fb34041ed887a80f70c7c12f898480af0b040df8bee80a3008c469404f82820cb460280570d2100fe25b8d98805f008c0a0832d180a0ff434881790bb203241398ad68047008c01f88a0804700bc02783ef00461bc404480b518d900fe02780ad059a01ec3eb804f00fa13040d88a15005e00fc0278051004501f6011804f005e01ec05e803f01d617dc0d38bdb032633fc0de82bb04fe06240a1407b805e01ec02780ad07de2a2443b803f00fa0334054803f009e02b411b80b31312206407d893a80f700bc040804f015a08dc06a803f0166040449d898d030e01ea080c30b11c20c1c49e40fb931a01ec27d84ea81ef13ec40d40f389f60c1a040c02f01aa00fc03e895301b224a4080894e805f008c02780ad046e0fbc166802f0102228402780ad046e00fc01788b911b202a66d285f5063d0226011804f015a08dc1f782cd023e28943788a53048a08bc15c82a5053a0224041867b06ba02a2040c11f144a1bc452980dd005608bc152808280a332b4028402f809e0fbc6368c6f015a008c166800b143e00bc6e4808101a1035601f804f015a0fbc01185330cba0e9c13d8b11023e320205ec04f07de008c63780bd03622b540408050819b013c1f78a89007e0364066838f073626e44d8804d01a903be3788a53048a2e2c11740d5925625543f38806819b013c1f780ad10ee0c3a05ec04f015a0fbc01184c918de31b419f835f09262fe421286f10d4901f66ba8022807f008c02780ad046e0fbc16685390cd62bbc2e283a7075a035445080bd019a01f401f8cb11242034c10788d504221faa01fc07d007d033602780ad07de14e42e288b8817b258c4a0895f006a24b45148a271092202402185de80fb013c056802307de14e41d38aa9086a17dc1dc83eb1ae20c041c483831b7100fe011804f015a0fbc29c83a701aa171411b8cb11b22037c19580d10602049c03e822f048600fa027c2cd009e13140d0405782f2176451b8056813f0b34147404f813e02f402786d51215013e05e809f019a013c0f280ef11ea365c48b851481df027c05e80cd03ca085c49d83d1131903364858217131224ec01a8161132213ec16140bd813e008c0668950813f03cc05e809f009e03ba079c0bd004635d447b40bd813e02f411a821b01e6130416684ab173a01bc6b386df073a06644708b1902ba0bd40a0832d079609f2079c4c100460b3429c84a900de07bc0e886df079606bc2b38495086a175455e8ac2817b027c07980f7017a2f6a079c09f01e603de0118d75009e0362079c21b0522027c07984c11b82008a079c1e5061d03be6cb841c8177180431e816115ca063c09c409f813e086405d806f1ace06640d3839d11c2323c58c40d989f6254a066c4c91b8102f612b85048177027c4498035043201246b388a113ce069c2b7883e813f008c6ba88b8810f175c4a9407f9702141a02bc07f007d00c602180328047008c02b809f004600c4043887101de0ad443c4087804600c410d80d9004621ec05d8889043602cc2ad8031019a0c3404380bc8177008c10d80310176036635f88788177012445085390046086c059855b00620b3426480cd061a318c36288830fba07444428317079629ec3128653074a03cc57540238046027e0188017059a15a203dc90d1b362642011c09f00f602ec0a984c10046242a05dc0bb01b1027e04f835701b1027e018807b0962033404f80d9042e043c1b840d9813e00c403d80cd0962254c5e788430082070a04fc03100f612c408c407b80620b3406c80f7023603ec04f890b132217dc01884fb00f60de40ae8b3f0846216208dc0fb01ee027c01882cd01b20d5c4c840fb81ee03ec04f814b0062046c0b9890a81f7012445080b3008a027c07d811b8a7200c416684c507421bf40f840fb993609da07bc09f01770ad401840a1859a1fdc3658836813f028401882cd013e02ec4a880d9898a0b1a05dc23112c600c4118899109f60e741bc83b518162284020815710b1027e0508031059a027c4a880a3898a2f7a050c03101420fbc2fb88b909921a1405e40a18142028c05d88f7129a253c07b8952817b13246c28c6e817705bc01840a3814200c429980a311ee254c2eb84fb04360dd41cd8505081e0a4436b86ed04be0f2c0fb85631142) (ReplayFast.packedGroup 6 0x123c20d8b0a80cb016c485405780022284449804507aa2ea2000c001115901462e8807080030004463404b89f61452017cc2500ad00060008864804b0c5c3078675004e012c5e3400180a20004059802f004900c60b280b0804b23043f588db0062132416688d7004a30d446c402589f613242eb845705920e1401982990c1e188c0ae8a5703f207ec012835300ce170c5be40258a46147c03580650372072c3d28025004e189c06d40b1808202c2059c02f000202cc07e410789f602ec42d40fd9b4a00ca07dc015096a2a3207cc28308d902fe00a8548816302342dc40a3875e0b5a017c8ad005e231c00481ef000a008c2648dcb141e02c408680a312c214344248045017d02c6432800903de139c2648a0f004620ec05888a116a60664054863b05f202ce02080bb105502c6022850d11ad00be45688c7005e219426486e3059a235c286804100160054415402f918e03e401188c1005e234a052c2cf1739028e264887b008213e407c896081330714015402d9182028c3f5402b805622b40e081970162064c12b8199049a235a015c019005a02b401188ad0d0e095c015402d8032008c16788ad172e002c343810704ae00b4015c0a51b2e13ec4c8897514c60f6404c40199aea0064456802b016207040c981990d0e095c12688de803300640e0802b032606643438257038a02c4456824d1319006601580190382064c0cc868704ae02cc058c0b101f502ce497824d12e100660e0802b14ce0f4c00c80b3038222b40c981990d0e095c2d180fc80330f4c00c802a816307045cb84a30d0e09ac5d381c51a02168c2e4811a803304740e0811900161a1c13585a904ae00645d7820f03ea195c4ec80b1072900660e08018823b0704456819303321a1c12b85a30f7203f607d824d130e0d1440b40fb83821a1c13585a901fa2e5c2518ba71a02168c2e4885f0aa203ec0aa411b82e205541c5841e821f1724259853110be099c56040b1875a00f46d188c0815304e42cf813c805700ac6a688ad014b0704343819304ae0664087402b9aea231c05288db01d600ac05488d919fa02c2052c02b11b634ec34381c504ae029446c4119894a2e5a087c38f19960ce207ec251048e0552027c12d14dd00ae6ba804f005603f45cb81078382130c3438ba7020d00ae027802b172d013e46981c5009e236c46c88c711260f4c0f6402b99fa07042528687174e002c13882b705720a745c6812700560602083c271056e0ae45c682a114d5013e0e08a4b023e339c041838106c2123c23c847f009e02541bb4101812a003401b40fb8492062c331820d03ce196a040c0ad010102ce05980b081e300442a440199642006203ac9950cc1013e027810a80ab118421f402d9426015408f8b8701e200b403a84a31881026628c8a2c80eb292c08f807508f22e1c04c836081e329bc5c3838116e5015608f82cf144a29bc5c3838100aa0d8421d87b281b30d641b440d5938a0322066c19f0325032655384c300ad02f610d8d1e817700541a68ab3035a0e8c59040b581be0f9437840b38d0e09ac0e08ba702e2055411085a8815310bc12f86ac814b0f640f440a3862202861ba899d05e62bcc337409f939e316403140898986209203ac2cf00ea0ea2043c3f114a500ae06780d701be00ac29e83f88103131c29b822b07e2363203ec67d00ed01b611582da80c70d64295405b86b22bea02cc69909bd013e1318b26807f073c000c0011142013c01f8059004624d40088323059a101400588f101260a2c0364059807e00d40a5804f0022105419180011142008c1668405001607bc078809305160c0c03e80871936234c02c80a51b6a2f2c0448b8100c62dea02cc05b00b100fe01f804f915a013c02888c10102027c46c88d502820f2c1fb8893042e0e4c6d186eb11ad027e0b088d9098a0b641c988d6810300d410c8daf11aa05041e5840f11b5013e02880011142020404f88b9009e236204fc8a1117222b426482cd118200c446b8a0f11b636d4164850b1729020602888b9115a127404088c081130b34008800b0646024c1d680f100fa118c011828b07820f0c6b8812506020f2c5b68395020e1a6412b8659193607d2043c03918d101f624b838718d101e616680a2809f36d43158b9480030004008832300a2008c166804f013e002c0f78093058a0eb403e803500f236cc027802300a2000404f8011059a002c0f782c50646024c1d6807d006a274446d407d92762744048893c80f300d41d68297085e236a027c001007f004401182cd001607bc41d88b88003014403c88c100020b342628023023a1b2c254852f016620aa000c001118200fc0278073806a369201fc0510002230401f804f859a008c08e8a27115900fe01a803f02820f2c027899109fe3022027c035043231d446d403f873a236401a831f04ae097c05d898a800322e403c80010e7622b2000c001118222e416684c900f200fc5078da4807f0144017c03111ad000603c805101d6230407a802f009e000412788b8800301e402888c1005e01cc1d7807d12522544007817b129a00040fb803e80fb132427a40739172008c07582cd09921cec49d8939141e27cc039893c805f230403c8051059a00bc1d781fd18e200c44a9807d12f6254203ec031075e0b944a684c109e900c62648da8805f014446080f501d6)))) (q (q (ReplayFast.packedGroup 6 0x20ac03e86bf19e601041078217043222844328893010e236203ec1a700fa07dc0a1815d0f5e064a03ec1a71842134a03bc15d1396050a038cad3057e2bb40a4406d83b2071a02cc059117d01ae29b83f108410196247841708860daa02dc0170a91016607f83c480af0fc4016402582c6009202ac21702a100b6299802d0565014610b8116809716fc45040498562042c08185e100a900be614802f0325006e1ac801a8087175c56d4031808622ea017c197033a09a4160402d8a5e0aa2001c65f0005000609980008057026400140298056000a00cc0190005009e1318b9280370104675808d00f900561ec86c715d5000e456800190ca009c000801b002a000c02280288007000c34186950cae18ec46082cf005e131c61a8cab005900be34a86570c760e4401784c30bb202241498cab036a01ac06c898c805f2304001868318062352016c3251806263c1058986804f01240008015005a1294263802711a6010428d86cb1055009e0018683004d00b60248015000200b40258045138a22846da8031005e088c087889311a60f542ac88da80971a540018ca50d0619dc0fb80270a5e271402581ab00a1009e01388d2805b01240008015005a1a044ec8b23114227146da8031005e088c02b898311f2241202bcda317da0192016c63b0cae00b2025c2230061012600d88c080630564285815a805301044508b4d1055009e02d88d8803721940148015071a228400082ed06ca004406180270036052c05e84b51b6e228459186570c760d644d0820911ae07f44da8a83027a04ec3ea825d04b208f40e684d502cd00a6432801500520b2c36581ef01860cc41a681ad16b61422014c001002a234c0148041105500a634a86570c76004401484c70df200b665588d6805312d400188d90d060162013c4c709a1005600a8864804313ec44440158062005402b8001004e008429980af09f600b2013c3590a6600840248029103614ec1498027131500a605789650abe206a010c0af10ee0efc05f83cb160a156442d804117510056000803100ae00846d2801510260de40198681008202cc42980bb12b900566d2804b00e201dc01980410052032400a806d06b23054449401585da257c42a80e70596005460a8a25120d01de075837900660d643408041182a02cc42c8c7d0a4e258a038c3790d02016a025c81b06b215641c28c1507960f4c52b87f71032315c11584c70a5e342a014c3790d02183c025402780820594189807714ba066433c867f1a2a065430489b90d4e26c411c8257004e00a43f384dd03ea023c20981fb0336193c32686030cce08542bf4021800200c4010805680970594189802700ce2972010c0210082012c038820b05fd01de66786fb02ca0c4c0338cd480e32d4c0cc8359199e2cb442a404b965a1f62010cb5314ce06640da86950c7604e41ac83a50c2e1a4c03b80210fd500c6432804b0a1a0104000803100ae01240408da505ee0de412b8a6d00e102060188057009207f40838206809700c402b8049131e205c0008057015e13ec1ba8033133a010405988570a4e2582018c8650096000402b80310162028c040895d10263534064c4e3016502060a581fd010218ec32b8ca281030d640fe868100b62974672808109f636ac17b829113720a5412d813d0276073411e821f0c361992051c0d50d020d6452e80a312ba02cc40940a38cea1a042cd80eb19ca028c1d8831311f6257c63b826f19b60322051c0a3101102c60188961102e2cb44c780b1016500c60a5803101b61a5406a83a5133a0d6452e803309f6020206dc04107321f6406d885281ab07f4203407186b21a0417c8a5d00820e6418887d8809702ec038800100ae03540fe850d0082012c42d40d5859612d45f981fd16a614340cc8041027a214c42c83590c6a267457d40718176015c0008031902e36d44c08857008200c44c380d506b201c206dc31103fa15741d883af19de0a6c4ef81650cee19cc1e686590d7a26d411f8a8280630c4c01840bd808a26840988ba881670d64675404d83fa0132058c4fb09c502a643880f510f5020640d831112c901c65f4890880af015c450804510c9015e0e1800100ae21bc3fa88a7076a1a0c022835913422ea41788ceb06120f2c47488c5098613e447682d111c6016c5f488ef00da226a035c985014a263a02bc865114201c402b8001008a2c8c03584a3098602040568ba907961084554847d19a2014c15b892101d102063f680b111b901ae4698539010202b40358221044e195c1078a8303ea095c0548ac1033206440dd85cd058101c64508001008a0e7c31080db098e130c05980bd00e1036e00080571646195c31d8af703fa036c12b8197032a06ec0cc813902ba056405481ab044502a631d80a90a62172456040a991be022405440db9646195c31d804503ea036c107815b02b22afc0df815d027206645cc82c104a22f741e58ba881b72c8c32b863b008a07d4107815b02b22afc0df815d027206645cc82c102ee02cc2298071912e02c43f040578002015c45080451a121a0c06d80fd04ae2c8c32b863b1a121a0c57b81fd00e208841138195032e06ec0d582c081fb2c8c32b8d090d0601140fa89b5041e01c406dc4c70986016c059c8e70fe602c61ac82f080e301ac00481ef17e6283c02d88ea80d7056c16e88b701d2) (ReplayFast.packedGroup 6 0x8643b9877507a6122a004c2cf00120b3404280d708fe0fe2013c095059e0064004810116aa00dc5ff80d3004e00e6051822e806f04a466c8084803b00740108375073a196403a88d8804f002406e824301a5007600e81ad16bd0076012800d004e00dc00e803b0072115201dc027032606640fb8041115900e611280dd013e2a2a00ec027032600dc012800d007200ec00e83f507ca04bc02280dd03520b02022c2cf0032002416582cd1a6e033c1128182803b002425384a5008a014c068848f09120072022c02100360b3c22284a5114222b425380dd01be2d8c1608205003a15d414682810f32083c05380ec807700e40cc803700360094167801900120b2c25382cd094a003401d82c103060a341408103101e042421f84930b3234dc06280c70ae900ee1658025094e0b34252800d044a037404f857507ca34dc0ae802109ca22b201cc037004a0b2c25382cd094a00340d482c1044a037404f857507ca012469b4037857e06cc01b809b057e0af4013800d0072011c0be8045007500e625384a1001a00e42c28202808f003404d805f004a002416582cd04c200ec0ae8047069204841fa80d7041e0084161403781360af400d84a1001a00dc0ef81e700fe017a01bc00d004e026c01d8025006e037c0cf804585960b340f5805f0a520982013c01b004a0b2c16684a1001a009c15e809b03ae07640ee80370076017c02e80df04c211ac27889d2804f011445680250582009c5c988a104ae018401082f707b62212030c2cf00320b040d4800d17260a0c030827f050a002416584a7094201b42ab80b9078901b61608b93050a09fc2a84049857e0b3c16584a709420924201855108ca337a022c025094a129c006809f044a15d41f2801b0012037403c8481036a1284022806d08be116c0244045804a03740da800d013a011401b409d804a03740da8009094e1284006809d0932044c084818d00c2118c2348049984e082412a804582ba008405b4025859e006401282b7057e01140248bfa814f0b9c472409f85960b3412882530b16162469b4049859e129c16684a50092029c2ba848107f60304466404984a2094c08040458092242c167801904660b341ff8217008a1dca012c025007a2c82048c3d304321dca024c0210839009616780250122006411982cd07fe326c3b982cd008a012404f83d31201027e16782cd120621cc04f891280930b3c16683d907ae25b2022c2cf1216260c16683d512e500964568045004a0b3c00c84a7059a129401a8049012a26bc0418123045a2e942414049804a02c401a8045004a0b3c25382cd094a00342f2804901520334160406d859e129c252806c81530b3c00484a7094a044408181050502018422e806d887e338423b857680930b3c25382cd094a179401a8045004a00241348048808b0094036801b008901b616784a7059a129404a8dcd0106028c22c8482808b00944508021008a129c25282cd059e11140588197174e09c415185730aee10641fd847f00da22ec245406d8ed21e6c28e878c804b0b3c00c800d007a006c0548027004a06540ed806d01c100961678009094e0b3425281d7031a0b0415282ab055a009201ec00d185206a401e8194815306d40d688a1008a065444c827f0159011616782cb008a02a46c140ad893622b445082cf088a02cc56f80ac8167008416782cb08ea27fa012c0250aee042c20c8c448163065c5d38193053a32ba056c76d0eae04d43b040a7848a090c08040a3854a0a9c0414019894212943428018813300841ba408f80420e3a044c02106f1020601082fc806300840184073804215aa020c021068500ce0198021804201cc45c4021810200ac0d38cf9096e2f3c0258b530042010404440818056069c25b8b89032606540df825717c202041428169028607dc269408d802e00d446d406d853e01b2045c94b000e00d449a4073800e01cc456408989f6216a043c1a71a29003e00981a5167611b40538114800705b447f823b001e051c001824103820552040c4b7034e2de45eb407d97122f941328a0480f3089416e4077859e12fc609407182c2057c406406b800222b2023c2bd03be0452000c0471172071400040678a6e2c0a02cc533077e02b41d3893107c201641a3814480b3025c19784e101ca173c5514047826600a445c403d85062272017c5d109fa207c12484f6803700d400bc8ad000f001c00b8393005d001e0038017003600be15a88d8800f373c00b80070b92038c01e4007918e209c00388c0804b0a94661401b897614bc25f850f0f51001e0d380170976052c003807d00961ea40c98899037a003c15d818918c1001e0d3801709761ea40ca8193001e095c0da86bf00fa2ed41078219000e016407b8d97169e13cc02386470116019c1a980250d2e2082003c1a7032606d43d4800f000e36d422384bb10aa241c40a8989003614bc61a8883005e2dec08f8a5303fe161c2e7806b19be155202cc01709760e7405b865900ed015e0568056807b069c01e8059088e069c1258185153a22fa00bc081002e008c46088d31b461afc10c88d9098a01e46d284ec802f02040a581a7096e00fc00b82290dea01c452c40819b9e235c0e784b70102231c41388c110561fac28d83af062233bc35f807d1406224c1078cf300820f2c06b88a1023e2192040c8c711a6)) (q (ReplayFast.packedGroup 5 0x32443fa4017895e02644ca803b0db6023c4dc8023000601dc64887f30fd2010c3f040138102000a007c017000700cc03588b91712006400180211a0223fc007801f0096069400980f9113100865e788b9004a00645c4804b0232008400540258006006445c82b705762f1413886870095000e00c88b900fa0adc0b5800f167e000c0258cf9038205541108947187e12441c0804e801f22e415d80191712340447f800f0095006645c81a7004a127468a819502d6095c00c40259172069c01682bb17c6083c0ca8257004900b604388b880030004016402b800200f2014c0010f71002e000800a804333e409f81a310d9007e5f2802a801300040044005805203ba000c03700e634f40178001003e001418c837d002e235200fc8c71a76146c44988c10156007c018882a803f03ec1a68a6d035a2c7406540178042005a00cc0190285005600a801f006e21da00fc0150a660efc00f804108ee0ea401bc001005f111c456401f806e007c2cd83bf082e0f841748287005200ba020c533006e0104022834709310116011849300d22d72020c015077e1b4403540158296005401b8023014a01642654015829600dc00f83bf004600bc0208a91008a0efc0a58041152200bc00388ad006e007c2cd828711420c2412f801502be0144449401584be206400a87f6808b001c456859b008a057c3fd80f310210116448836d00a1010601b853300460b2c26586aa805f00dc29983bf004602bc49883a708ee100401784cb014900de00f853309720efc0118041015e019c0f0843b01e20e9c02d842907960f7c456849902a602941a3856d0002025c0f18555061211042e081f703320a241798071026e18d431b899513e2053c0da819704ae00da020c1530972007c2cd8533077e02940208877155a111c2ed8045184e155c61b8506808b174428b4041803e166c26d853309720efc1f4856d0a9e173c2218499068e2ada00fc041003e016c015401f808214cc1df8023000a024c55c804500560e0c25c8dc30d620cf400f8b35098e140c598854e808b0efc04980af0d72124c0324041811a22e2017c4b90666163419d854f005e155200cc1f7003207ca010c021090900f601080a0807700841cd403980420e1201bc0210b59009e010851e804b008419c401d80420c6a00dc0210a2900660108372801b00841ce40098d9612845e7806b003a0094004801b012a129c252800d003200f411280dd013e00dc2f38572803302544d78cad0105002600e8095004a0b3c00c82cd004e037406f80390012047c64b803b006a022c4978091127500ee01082cf114200ec03d8982807723641678445059a) (q (ReplayFast.packedGroup 3 0x44658153119d000600180050016003c00388ad006a235469a88d711b2000402b84bf0b060f2c04c80551125001600288c10006003c0058013002214cc46b40118046235446380110055004e046800280230c2404c899500761b6c01c8a570bae086419a840f0a4a0bbc013400b8006001c00e88ac800b000c00388ad002a002c008800500261fc2002c003000e22b400780230016004400f8021006a00e401d801714ae26c436d801300321fcc00180350fea001c02682190fc62e841e5800480431fbc2b888e6803f003c0a988d480331fcc3f487f500c61f6a005c2cf0015005e04c8995011e26e40018035002e) (ReplayFast.packedGroup 2 0x3000a001c456800d0002003c04087eb007e231c00588a1001201bc46c4009800602043f5803f118e00ec4d8809911aa12fc00488931652085c1ea8d3511ae160c0a84009800602043f5808900520024415801b003a108c43281f711ae02d43e2400b80620024415400591a600060028023001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19821 : (runProg 6 (evenMask 217) (s19821,get4 s19821 0) p19821).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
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
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h37 h50 h51 h55 h57 h67 h69 h74 h85 h89 h101 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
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
  have u54 := (R u118 Z2734 118)
  have u16 := (R (R (R (R Z6201 u10 10) u37 37) u74 74) u101 101)
  have u80 := (R (R (R (R Z6202 u10 10) u37 37) u74 74) u101 101)
  have u64 := (R (R (R (R Z6203 u10 10) u37 37) u74 74) u101 101)
  have u128 := (R (R (R (R Z6204 u10 10) u37 37) u74 74) u101 101)
  have u25 := (R (R (R (R (R Z7240 u10 10) u37 37) u74 74) u89 89) u101 101)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s19821 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z6799,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1351,Z2240,Z3328⟩,⟨⟨Z346,(R (R Z7145 u37 37) u101 101),Z346,Z346⟩,(R u96 Z1547 96),(R u112 Z2433 112),Z3649⟩,⟨⟨Z660,(R (R Z7362 u37 37) u101 101),Z660,Z660⟩,(R Z1813 u67 67),(R u118 Z2776 118),Z3979⟩,⟨⟨Z1036,(R (R Z7800 u37 37) u101 101),Z1036,Z1036⟩,(R u112 Z2065 112),(R Z3077 u64 64),Z4567⟩⟩,⟨⟨⟨Z160,(R (R Z6893 u37 37) u101 101),Z160,Z160⟩,Z1394,(R u112 Z2281 112),Z3427⟩,⟨⟨(R Z400 u80 80),(R (R (R (R Z7194 u10 10) u37 37) u74 74) u101 101),(R Z400 u80 80),(R Z400 u80 80)⟩,(R u96 Z1601 96),(R u113 Z2509 113),Z3737⟩,⟨⟨Z763,(R (R Z7453 u37 37) u101 101),Z763,Z763⟩,Z1847,(R u55 (R Z2812 u51 51) 55),Z4099⟩,⟨(R u118 (R u85 Z1125 85) 118),Z2125,Z3115,Z4737⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6962,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u96 Z1440 96),(R Z2343 u101 101),Z3500⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R (R (R (R Z7249 u10 10) u37 37) u74 74) u101 101),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u113 Z2604 113),Z3799⟩,⟨⟨Z928,(R (R Z7589 u37 37) u101 101),Z928,Z928⟩,Z1924,(R (R Z2968 u50 50) u57 57),Z4199⟩,⟨(R u85 Z1186 85),Z2176,Z3158,Z5132⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z7043 u10 10) u74 74),(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1490 u21 21),(R u112 Z2378 112),Z3596⟩,⟨⟨(R (R Z612 u74 74) u80 80),(R (R Z7276 u10 10) u74 74),(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,Z1756,Z2660,Z3860⟩,⟨⟨Z993,(R (R Z7745 u37 37) u101 101),Z993,Z993⟩,(R (R Z2024 u101 101) u119 119),(R (R Z3020 u51 51) u57 57),Z4352⟩,⟨(R u96 Z1241 96),Z2219,Z3256,(R (R Z6748 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6840 u37 37) u101 101),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1357 u74 74) u89 89),(R u48 Z2248 48),Z3351⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R (R Z7151 u37 37) u101 101),(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,(R u96 Z1557 96),(R u112 Z2437 112),Z3674⟩,⟨⟨(R Z669 u69 69),(R (R Z7374 u37 37) u101 101),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1818,(R u118 (R Z2783 u117 117) 118),Z4015⟩,⟨⟨Z1040,(R (R Z7806 u37 37) u101 101),Z1040,Z1040⟩,(R u112 Z2073 112),Z3087,Z4611⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R (R Z6908 u10 10) u74 74),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,Z1404,Z2295,Z3445⟩,⟨⟨(R Z405 u80 80),(R (R Z7202 u10 10) u74 74),(R Z405 u80 80),(R Z405 u80 80)⟩,(R u96 Z1605 96),(R (R u113 (R Z2521 u81 81) 113) u117 117),Z3759⟩,⟨⟨Z768,(R (R Z7493 u37 37) u101 101),Z768,Z768⟩,Z1852,(R u118 Z2879 118),Z4115⟩,⟨(R u85 Z1129 85),Z2134,Z3125,Z4909⟩⟩,⟨⟨⟨Z250,(R (R Z6993 u37 37) u101 101),Z250,Z250⟩,(R u96 Z1450 96),Z2348,Z3506⟩,⟨⟨Z548,(R (R Z7258 u10 10) u74 74),Z548,Z548⟩,(R u49 (R u1 Z1679 1) 49),(R u113 Z2617 113),Z3824⟩,⟨⟨(R Z934 u81 81),Z7604,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u118 Z1966 118),Z2986,Z4235⟩,⟨(R u32 Z1209 32),(R Z2188 u74 74),(R u118 Z3189 118),Z5242⟩⟩,⟨⟨⟨Z308,(R (R Z7047 u10 10) u74 74),Z308,Z308⟩,(R u85 Z1506 85),(R u112 Z2388 112),Z3616⟩,⟨⟨(R (R Z617 u74 74) u80 80),(R (R Z7282 u10 10) u74 74),(R (R Z617 u74 74) u80 80),(R (R Z617 u74 74) u80 80)⟩,Z1762,Z2672,Z3868⟩,⟨⟨Z1016,Z7756,Z1016,Z1016⟩,(R (R Z2029 u101 101) u119 119),Z3031,Z4404⟩,⟨(R u96 Z1247 96),Z2227,(R (R Z3262 u119 119) u128 128),(R (R Z6755 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z6854,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u25 Z1363 25),(R u48 Z2260 48),Z3359⟩,⟨⟨(R Z377 u16 16),(R (R Z7179 u10 10) u74 74),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u96 Z1561 96),(R u112 Z2474 112),Z3699⟩,⟨⟨Z705,Z7381,Z705,Z705⟩,Z1822,(R u55 Z2790 55),Z4035⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R Z7817 u37 37) u101 101),(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,Z2083,Z3094,Z4663⟩⟩,⟨⟨⟨Z183,(R (R Z6915 u10 10) u74 74),Z183,Z183⟩,(R Z1409 u89 89),(R Z2317 u37 37),Z3465⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R (R Z7209 u10 10) u74 74),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,Z1624,(R u113 Z2552 113),Z3765⟩,⟨⟨(R Z775 u80 80),Z7533,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1857,(R u113 Z2924 113),Z4135⟩,⟨(R u118 Z1140 118),Z2150,Z3135,Z4940⟩⟩,⟨⟨⟨(R Z269 u2 2),Z7007,(R Z269 u2 2),(R Z269 u2 2)⟩,(R u96 Z1457 96),(R u48 Z2359 48),Z3553⟩,⟨⟨(R Z560 u67 67),(R (R Z7264 u10 10) u74 74),(R Z560 u67 67),(R Z560 u67 67)⟩,Z1712,Z2646,Z3847⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R (R Z7610 u37 37) u101 101),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R Z1972 u101 101),Z2994,Z4275⟩,⟨(R u32 Z1216 32),Z2202,(R u118 Z3202 118),Z5357⟩⟩,⟨⟨⟨Z320,(R (R Z7060 u37 37) u101 101),Z320,Z320⟩,(R Z1515 u89 89),(R u48 Z2405 48),Z3633⟩,⟨⟨Z628,(R (R Z7312 u37 37) u101 101),Z628,Z628⟩,(R (R Z1788 u3 3) u51 51),Z2676,Z3874⟩,⟨⟨Z1021,(R (R Z7773 u37 37) u101 101),Z1021,Z1021⟩,(R u48 Z2039 48),Z3046,Z4491⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z2231,Z3320,(R (R Z6761 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),(R (R Z6861 u37 37) u101 101),(R Z87 u74 74),(R Z87 u74 74)⟩,(R u25 Z1375 25),(R u112 Z2274 112),Z3385⟩,⟨⟨Z386,(R (R Z7186 u10 10) u74 74),Z386,Z386⟩,(R u32 Z1580 32),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3706⟩,⟨⟨Z724,(R (R Z7403 u37 37) u101 101),Z724,Z724⟩,Z1839,(R u55 Z2801 55),Z4055⟩,⟨Z1095,(R (R Z2109 u9 9) u57 57),(R Z3104 u128 128),Z4688⟩⟩,⟨⟨⟨(R Z189 u67 67),Z6925,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1413,Z2333,Z3493⟩,⟨⟨Z522,(R (R (R (R Z7219 u10 10) u37 37) u74 74) u101 101),Z522,Z522⟩,(R u96 Z1645 96),(R u113 Z2556 113),Z3773⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z7543 u37 37) u101 101),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z1865,(R u113 Z2936 113),Z4151⟩,⟨(R u55 Z1168 55),Z2165,(R Z3152 u117 117),Z5061⟩⟩,⟨⟨⟨Z289,(R (R Z7014 u37 37) u101 101),Z289,Z289⟩,(R u25 Z1472 25),(R u48 Z2364 48),Z3561⟩,⟨⟨Z565,(R (R (R (R Z7270 u10 10) u37 37) u74 74) u101 101),Z565,Z565⟩,Z1749,(R (R Z2650 u50 50) u51 51),Z3854⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z7734,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,(R u55 Z1996 55),Z2998,Z4299⟩,⟨(R u96 Z1232 96),Z2209,(R Z3234 u64 64),(R (R Z6723 u37 37) u101 101)⟩⟩,⟨⟨⟨(R Z326 u3 3),(R (R Z7099 u37 37) u101 101),(R Z326 u3 3),(R Z326 u3 3)⟩,(R u32 Z1533 32),(R u112 Z2429 112),Z3642⟩,⟨⟨Z638,Z7325,Z638,Z638⟩,Z1797,Z2680,Z3879⟩,⟨⟨Z1025,Z7779,Z1025,Z1025⟩,(R u48 Z2050 48),Z3052,Z4503⟩,⟨(R u25 Z1309 25),Z2236,Z3324,Z6772⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R Z6810 u37 37) u101 101),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,(R (R Z1354 u74 74) u89 89),Z2241,Z3333⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z7146 u37 37) u101 101),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,(R u96 Z1548 96),(R u112 Z2434 112),Z3651⟩,⟨⟨(R Z665 u69 69),Z7363,(R Z665 u69 69),(R Z665 u69 69)⟩,(R Z1814 u67 67),(R u118 Z2780 118),Z3987⟩,⟨⟨Z1037,(R (R Z7801 u37 37) u101 101),Z1037,Z1037⟩,(R u112 Z2067 112),Z3080,Z4575⟩⟩,⟨⟨⟨Z161,Z6898,Z161,Z161⟩,Z1395,(R u112 Z2285 112),Z3428⟩,⟨⟨(R Z401 u80 80),(R (R Z7196 u10 10) u74 74),(R Z401 u80 80),(R Z401 u80 80)⟩,(R u96 Z1602 96),(R u113 Z2512 113),Z3741⟩,⟨⟨Z764,(R (R Z7462 u37 37) u101 101),Z764,Z764⟩,Z1848,(R u55 (R Z2813 u51 51) 55),Z4103⟩,⟨(R u85 Z1126 85),Z2130,Z3119,Z4785⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z6963 u37 37) u101 101),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u96 Z1444 96),(R Z2345 u101 101),Z3501⟩,⟨⟨Z541,(R (R Z7251 u10 10) u74 74),Z541,Z541⟩,Z1659,(R u113 Z2605 113),Z3800⟩,⟨⟨(R Z931 u81 81),(R (R Z7597 u37 37) u101 101),(R Z931 u81 81),(R Z931 u81 81)⟩,(R (R Z1945 u37 37) u54 54),(R (R Z2970 u50 50) u57 57),Z4207⟩,⟨(R u85 Z1188 85),Z2179,(R Z3181 u64 64),Z5196⟩⟩,⟨⟨⟨Z300,(R (R Z7044 u10 10) u74 74),Z300,Z300⟩,(R u85 Z1500 85),(R u112 Z2385 112),Z3613⟩,⟨⟨(R (R Z613 u74 74) u80 80),(R (R Z7277 u10 10) u74 74),(R (R Z613 u74 74) u80 80),(R (R Z613 u74 74) u80 80)⟩,Z1759,Z2661,Z3861⟩,⟨⟨Z999,(R (R Z7746 u37 37) u101 101),Z999,Z999⟩,(R Z2025 u101 101),(R (R Z3021 u51 51) u57 57),Z4371⟩,⟨(R u96 Z1242 96),Z2224,(R (R Z3259 u119 119) u128 128),(R (R Z6749 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R Z6848 u37 37) u101 101),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,(R (R Z1358 u74 74) u89 89),(R u48 Z2253 48),Z3352⟩,⟨⟨Z353,Z7152,Z353,Z353⟩,(R u96 Z1558 96),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3675⟩,⟨⟨(R Z670 u69 69),(R (R Z7375 u37 37) u101 101),(R Z670 u69 69),(R Z670 u69 69)⟩,Z1819,(R u118 (R Z2784 u117 117) 118),Z4023⟩,⟨⟨Z1041,(R (R Z7807 u37 37) u101 101),Z1041,Z1041⟩,(R u112 Z2074 112),Z3088,Z4615⟩⟩,⟨⟨⟨Z178,(R (R (R (R Z6909 u10 10) u37 37) u74 74) u101 101),Z178,Z178⟩,Z1406,Z2302,Z3446⟩,⟨⟨(R u65 Z443 65),(R (R Z7205 u10 10) u74 74),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u96 Z1606 96),(R u118 (R u113 Z2549 113) 118),Z3761⟩,⟨⟨(R Z772 u80 80),Z7500,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1853,(R u118 Z2882 118),Z4119⟩,⟨(R u118 (R u85 Z1130 85) 118),Z2135,(R Z3126 u57 57),Z4915⟩⟩,⟨⟨⟨Z251,(R (R Z7001 u37 37) u101 101),Z251,Z251⟩,(R u96 Z1451 96),(R u48 Z2349 48),Z3510⟩,⟨⟨Z550,(R (R Z7259 u10 10) u74 74),Z550,Z550⟩,(R u113 (R u65 Z1695 65) 113),(R Z2626 u119 119),Z3828⟩,⟨⟨Z936,(R (R Z7605 u37 37) u101 101),Z936,Z936⟩,(R u118 Z1967 118),Z2988,Z4239⟩,⟨(R u32 Z1210 32),Z2189,Z3190,Z5248⟩⟩,⟨⟨⟨Z314,(R (R Z7050 u10 10) u74 74),Z314,Z314⟩,(R u85 Z1507 85),(R u112 Z2389 112),Z3619⟩,⟨⟨Z618,(R (R Z7290 u10 10) u74 74),Z618,Z618⟩,Z1763,Z2673,Z3869⟩,⟨⟨Z1017,Z7766,Z1017,Z1017⟩,Z2030,Z3032,Z4411⟩,⟨Z1250,Z2228,Z3317,(R (R (R (R Z6756 u10 10) u37 37) u74 74) u101 101)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R (R Z6856 u37 37) u101 101),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u25 Z1372 25),(R u48 Z2261 48),Z3373⟩,⟨⟨(R Z378 u16 16),(R (R (R (R Z7180 u10 10) u37 37) u74 74) u101 101),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1572,(R u112 Z2477 112),Z3701⟩,⟨⟨Z706,Z7382,Z706,Z706⟩,Z1828,(R u55 Z2795 55),Z4039⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z7821,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,(R Z2105 u9 9),(R Z3099 u128 128),Z4675⟩⟩,⟨⟨⟨Z186,Z6919,Z186,Z186⟩,(R Z1410 u89 89),(R Z2319 u37 37),Z3488⟩,⟨⟨Z512,(R (R Z7212 u10 10) u74 74),Z512,Z512⟩,(R (R u32 (R Z1642 u16 16) 32) u64 64),(R u118 (R u113 Z2553 113) 118),Z3767⟩,⟨⟨Z883,Z7536,Z883,Z883⟩,Z1858,(R u113 Z2927 113),Z4139⟩,⟨(R u118 Z1141 118),Z2157,Z3138,Z4946⟩⟩,⟨⟨⟨(R Z270 u2 2),(R (R Z7009 u37 37) u101 101),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u96 Z1458 96),(R u48 Z2361 48),Z3555⟩,⟨⟨(R Z562 u67 67),(R (R (R (R Z7265 u10 10) u37 37) u74 74) u101 101),(R Z562 u67 67),(R Z562 u67 67)⟩,(R (R Z1735 u2 2) u50 50),Z2647,Z3848⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R (R Z7611 u37 37) u101 101),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,Z1977,Z2995,Z4279⟩,⟨(R u32 Z1218 32),Z2203,(R Z3207 u128 128),Z5603⟩⟩,⟨⟨⟨(R Z321 u3 3),Z7061,(R Z321 u3 3),(R Z321 u3 3)⟩,(R u32 Z1522 32),(R u48 Z2406 48),Z3637⟩,⟨⟨Z632,Z7313,Z632,Z632⟩,(R (R Z1789 u3 3) u51 51),Z2677,Z3875⟩,⟨⟨Z1022,(R (R Z7774 u37 37) u101 101),Z1022,Z1022⟩,(R u48 Z2041 48),Z3047,Z4492⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z2232,Z3321,(R (R Z6762 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z6862 u37 37) u101 101),Z141,Z141⟩,(R u25 Z1376 25),(R u112 Z2275 112),Z3395⟩,⟨⟨Z391,(R (R Z7187 u10 10) u74 74),Z391,Z391⟩,(R u32 Z1582 32),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z3710⟩,⟨⟨Z735,Z7404,Z735,Z735⟩,Z1843,(R u55 Z2803 55),Z4067⟩,⟨(R (R Z1119 u21 21) u54 54),Z2110,Z3105,Z4708⟩⟩,⟨⟨⟨(R Z190 u67 67),Z6930,(R Z190 u67 67),(R Z190 u67 67)⟩,(R u32 Z1414 32),Z2334,Z3495⟩,⟨⟨Z531,(R (R Z7221 u10 10) u74 74),Z531,Z531⟩,(R u96 Z1648 96),(R u113 Z2557 113),Z3774⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R (R Z7544 u37 37) u101 101),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z1866,Z2946,Z4168⟩,⟨(R u85 Z1175 85),Z2167,(R Z3153 u117 117),Z5067⟩⟩,⟨⟨⟨Z290,(R (R Z7015 u37 37) u101 101),Z290,Z290⟩,(R u25 Z1473 25),(R u112 Z2375 112),Z3572⟩,⟨⟨(R (R Z588 u10 10) u16 16),(R (R (R (R Z7271 u10 10) u37 37) u74 74) u101 101),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,Z1750,(R (R Z2651 u50 50) u51 51),Z3855⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z7739,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,(R u55 Z1997 55),Z2999,Z4303⟩,⟨(R u96 Z1235 96),Z2214,Z3249,(R (R Z6731 u10 10) u74 74)⟩⟩,⟨⟨⟨Z334,(R (R Z7129 u37 37) u101 101),Z334,Z334⟩,(R u32 Z1534 32),(R u112 Z2430 112),Z3644⟩,⟨⟨(R Z641 u9 9),(R (R Z7354 u37 37) u101 101),(R Z641 u9 9),(R Z641 u9 9)⟩,Z1799,(R u55 (R u49 Z2692 49) 55),Z3880⟩,⟨⟨Z1031,Z7784,Z1031,Z1031⟩,(R u112 Z2058 112),Z3054,Z4511⟩,⟨(R u25 Z1312 25),Z2237,Z3325,Z6784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z6811,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1355 u89 89),(R u48 Z2243 48),Z3335⟩,⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z7149 u37 37) u101 101),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,(R u96 Z1549 96),(R u112 Z2435 112),Z3654⟩,⟨⟨(R Z666 u69 69),(R (R Z7370 u37 37) u101 101),(R Z666 u69 69),(R Z666 u69 69)⟩,(R Z1815 u67 67),(R u118 (R Z2781 u117 117) 118),Z4007⟩,⟨⟨Z1038,(R (R Z7802 u37 37) u101 101),Z1038,Z1038⟩,(R u112 Z2070 112),Z3081,Z4579⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),(R (R Z6903 u10 10) u74 74),(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,Z1396,(R u112 Z2286 112),Z3430⟩,⟨⟨(R Z403 u80 80),(R (R Z7200 u10 10) u74 74),(R Z403 u80 80),(R Z403 u80 80)⟩,(R u96 Z1603 96),(R u113 Z2513 113),Z3756⟩,⟨⟨Z765,(R (R Z7465 u37 37) u101 101),Z765,Z765⟩,Z1850,Z2840,Z4107⟩,⟨(R u85 Z1127 85),Z2131,Z3120,Z4816⟩⟩,⟨⟨⟨(R u1 Z205 1),Z6964,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1445 96),(R Z2346 u101 101),Z3503⟩,⟨⟨Z544,(R (R Z7256 u10 10) u74 74),Z544,Z544⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2615 113),Z3821⟩,⟨⟨(R Z932 u81 81),Z7602,(R Z932 u81 81),(R Z932 u81 81)⟩,(R (R Z1948 u37 37) u54 54),(R (R Z2971 u50 50) u57 57),Z4219⟩,⟨Z1191,(R Z2184 u74 74),(R (R Z3182 u54 54) u64 64),Z5202⟩⟩,⟨⟨⟨Z303,(R (R (R (R Z7045 u10 10) u37 37) u74 74) u101 101),Z303,Z303⟩,(R u85 Z1501 85),(R u112 Z2386 112),Z3614⟩,⟨⟨(R (R Z614 u74 74) u80 80),(R (R Z7280 u10 10) u74 74),(R (R Z614 u74 74) u80 80),(R (R Z614 u74 74) u80 80)⟩,Z1760,Z2668,Z3864⟩,⟨⟨Z1005,(R (R Z7747 u37 37) u101 101),Z1005,Z1005⟩,(R (R Z2026 u101 101) u119 119),(R (R Z3023 u51 51) u57 57),Z4375⟩,⟨(R u96 Z1244 96),Z2225,(R Z3260 u128 128),(R (R Z6750 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z6850,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1359 u74 74),(R u48 Z2255 48),Z3353⟩,⟨⟨Z354,Z7155,Z354,Z354⟩,(R u96 Z1559 96),(R u112 Z2472 112),Z3677⟩,⟨⟨(R Z695 u16 16),(R (R Z7376 u37 37) u101 101),(R Z695 u16 16),(R Z695 u16 16)⟩,Z1820,(R u118 (R Z2785 u117 117) 118),Z4027⟩,⟨⟨(R u85 Z1070 85),(R (R Z7815 u37 37) u101 101),(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u112 Z2076 112),Z3092,Z4632⟩⟩,⟨⟨⟨Z179,(R (R Z6910 u10 10) u74 74),Z179,Z179⟩,(R Z1407 u89 89),Z2308,Z3452⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z7207 u10 10) u37 37) u74 74) u101 101),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u96 Z1607 96),(R u113 Z2550 113),Z3763⟩,⟨⟨(R Z773 u80 80),(R (R Z7523 u37 37) u101 101),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1854,(R (R Z2891 u119 119) u128 128),Z4123⟩,⟨(R u118 (R u85 Z1131 85) 118),Z2136,(R Z3130 u57 57),Z4921⟩⟩,⟨⟨⟨Z262,Z7002,Z262,Z262⟩,(R u96 Z1452 96),(R u48 Z2350 48),Z3528⟩,⟨⟨Z557,(R (R Z7262 u10 10) u74 74),Z557,Z557⟩,(R u113 (R u65 Z1701 65) 113),Z2628,Z3830⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R (R Z7606 u37 37) u101 101),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,(R u118 Z1969 118),Z2989,Z4243⟩,⟨(R u32 Z1212 32),Z2191,(R u118 Z3193 118),Z5271⟩⟩,⟨⟨⟨Z315,(R (R Z7051 u10 10) u74 74),Z315,Z315⟩,Z1508,(R u112 Z2390 112),Z3620⟩,⟨⟨Z621,(R (R Z7291 u10 10) u74 74),Z621,Z621⟩,Z1765,Z2674,Z3870⟩,⟨⟨Z1018,(R (R Z7769 u37 37) u101 101),Z1018,Z1018⟩,(R u48 Z2032 48),Z3033,Z4452⟩,⟨(R u25 Z1255 25),Z2229,Z3318,(R (R Z6757 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R Z6857 u37 37) u101 101),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u25 Z1373 25),(R u112 Z2269 112),Z3375⟩,⟨⟨Z380,(R (R Z7181 u10 10) u74 74),Z380,Z380⟩,(R u32 Z1573 32),(R u112 Z2478 112),Z3703⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z7385,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,Z1830,(R u55 Z2796 55),Z4043⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R Z2107 u9 9) u57 57),(R Z3101 u128 128),Z4679⟩⟩,⟨⟨⟨Z187,Z6923,Z187,Z187⟩,Z1411,Z2327,Z3489⟩,⟨⟨Z518,(R (R Z7213 u10 10) u74 74),Z518,Z518⟩,(R u96 Z1643 96),(R u118 (R u113 Z2554 113) 118),Z3769⟩,⟨⟨Z894,(R (R Z7539 u37 37) u101 101),Z894,Z894⟩,Z1860,(R u113 Z2930 113),Z4143⟩,⟨Z1148,(R Z2158 u10 10),Z3141,Z4969⟩⟩,⟨⟨⟨Z284,(R (R Z7010 u37 37) u101 101),Z284,Z284⟩,Z1463,(R u48 Z2362 48),Z3559⟩,⟨⟨(R Z563 u67 67),(R (R (R (R Z7266 u10 10) u37 37) u74 74) u101 101),(R Z563 u67 67),(R Z563 u67 67)⟩,(R (R Z1736 u2 2) u50 50),Z2648,Z3849⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z7622,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,(R u55 Z1987 55),Z2996,Z4283⟩,⟨(R u32 Z1219 32),Z2204,Z3211,Z5629⟩⟩,⟨⟨⟨(R Z322 u3 3),(R (R Z7087 u37 37) u101 101),(R Z322 u3 3),(R Z322 u3 3)⟩,(R u32 Z1523 32),(R u48 Z2411 48),Z3639⟩,⟨⟨Z633,Z7318,Z633,Z633⟩,(R (R Z1791 u3 3) u51 51),Z2678,Z3877⟩,⟨⟨Z1023,(R (R Z7775 u37 37) u101 101),Z1023,Z1023⟩,(R u48 Z2047 48),Z3049,Z4496⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z2234,Z3322,(R (R Z6763 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨Z158,Z6863,Z158,Z158⟩,Z1380,(R u112 Z2279 112),Z3399⟩,⟨⟨Z392,(R (R Z7188 u10 10) u74 74),Z392,Z392⟩,(R u96 Z1599 96),(R u113 Z2506 113),Z3716⟩,⟨⟨(R Z748 u16 16),(R (R Z7415 u37 37) u101 101),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1845,(R u55 Z2807 55),Z4075⟩,⟨(R u85 Z1122 85),Z2112,Z3108,Z4711⟩⟩,⟨⟨⟨(R Z191 u67 67),Z6931,(R Z191 u67 67),(R Z191 u67 67)⟩,(R u32 Z1418 32),Z2340,Z3496⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z7224 u10 10) u74 74),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,(R u96 Z1649 96),(R u113 Z2558 113),Z3793⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R (R Z7545 u37 37) u101 101),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z1869,Z2959,Z4175⟩,⟨(R u85 Z1177 85),Z2168,(R Z3156 u117 117),Z5116⟩⟩,⟨⟨⟨(R Z294 u69 69),Z7020,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u25 Z1478 25),(R u112 Z2376 112),Z3579⟩,⟨⟨Z599,(R (R Z7272 u10 10) u74 74),Z599,Z599⟩,Z1751,(R (R Z2652 u50 50) u51 51),Z3856⟩,⟨⟨Z989,(R (R Z7741 u37 37) u101 101),Z989,Z989⟩,Z2010,Z3005,Z4311⟩,⟨(R u96 Z1236 96),Z2217,Z3250,(R (R Z6740 u37 37) u101 101)⟩⟩,⟨⟨⟨Z335,(R (R Z7137 u37 37) u101 101),Z335,Z335⟩,(R u32 Z1535 32),(R u112 Z2431 112),Z3645⟩,⟨⟨(R Z644 u9 9),Z7355,(R Z644 u9 9),(R Z644 u9 9)⟩,Z1808,(R u118 Z2774 118),Z3881⟩,⟨⟨Z1034,Z7794,Z1034,Z1034⟩,(R u112 Z2061 112),Z3067,Z4519⟩,⟨(R u25 Z1316 25),Z2238,Z3326,(R (R Z6785 u37 37) u101 101)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z6817,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1356 u74 74) u89 89),(R u48 Z2247 48),Z3339⟩,⟨⟨(R (R Z349 u67 67) u69 69),(R (R Z7150 u37 37) u101 101),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R u96 Z1556 96),(R u112 Z2436 112),Z3660⟩,⟨⟨(R Z668 u69 69),(R (R Z7371 u37 37) u101 101),(R Z668 u69 69),(R Z668 u69 69)⟩,(R Z1817 u67 67),(R u118 (R Z2782 u117 117) 118),Z4011⟩,⟨⟨Z1039,(R (R Z7805 u37 37) u101 101),Z1039,Z1039⟩,(R u112 Z2071 112),Z3082,Z4603⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),(R (R Z6904 u10 10) u74 74),(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1403,(R u112 Z2287 112),Z3434⟩,⟨⟨(R Z404 u80 80),(R (R Z7201 u10 10) u74 74),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u96 Z1604 96),(R u113 Z2518 113),Z3758⟩,⟨⟨Z767,(R (R Z7466 u37 37) u101 101),Z767,Z767⟩,Z1851,(R (R Z2866 u54 54) u64 64),Z4111⟩,⟨(R u118 (R u85 Z1128 85) 118),Z2133,Z3121,Z4904⟩⟩,⟨⟨⟨Z247,Z6969,Z247,Z247⟩,(R u96 Z1446 96),(R Z2347 u101 101),Z3505⟩,⟨⟨Z545,(R (R (R (R Z7257 u10 10) u37 37) u74 74) u101 101),Z545,Z545⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2616 113),Z3823⟩,⟨⟨(R Z933 u81 81),Z7603,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u118 Z1962 118),Z2978,Z4231⟩,⟨(R Z1199 u119 119),(R Z2185 u74 74),(R (R Z3184 u54 54) u64 64),Z5236⟩⟩,⟨⟨⟨Z304,(R (R Z7046 u10 10) u74 74),Z304,Z304⟩,Z1502,(R u112 Z2387 112),Z3615⟩,⟨⟨(R Z616 u80 80),(R (R Z7281 u10 10) u74 74),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1761,Z2671,Z3866⟩,⟨⟨Z1014,Z7752,Z1014,Z1014⟩,(R (R Z2027 u101 101) u119 119),(R (R Z3025 u51 51) u57 57),Z4399⟩,⟨(R u96 Z1245 96),Z2226,(R (R Z3261 u119 119) u128 128),(R (R Z6751 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z6853,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1360,(R u48 Z2259 48),Z3357⟩,⟨⟨Z359,(R (R Z7174 u10 10) u74 74),Z359,Z359⟩,(R u96 Z1560 96),(R u112 Z2473 112),Z3697⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z7380,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,Z1821,(R u55 Z2789 55),Z4031⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R (R Z7816 u37 37) u101 101),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,Z2079,Z3093,Z4639⟩⟩,⟨⟨⟨Z182,(R (R Z6914 u10 10) u74 74),Z182,Z182⟩,(R Z1408 u89 89),Z2314,Z3456⟩,⟨⟨(R u65 Z450 65),(R (R Z7208 u10 10) u74 74),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1608 96),(R u113 Z2551 113),Z3764⟩,⟨⟨(R Z774 u80 80),(R (R Z7531 u37 37) u101 101),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1856,(R u113 Z2921 113),Z4127⟩,⟨(R u118 Z1134 118),Z2144,(R Z3131 u57 57),Z4938⟩⟩,⟨⟨⟨Z267,Z7006,Z267,Z267⟩,(R u96 Z1456 96),(R u48 Z2352 48),Z3530⟩,⟨⟨(R Z559 u67 67),(R (R Z7263 u10 10) u74 74),(R Z559 u67 67),(R Z559 u67 67)⟩,(R u113 (R u65 Z1705 65) 113),Z2645,Z3842⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R (R Z7609 u37 37) u101 101),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u118 Z1970 118),Z2993,Z4259⟩,⟨(R u32 Z1215 32),Z2193,(R u118 Z3201 118),Z5330⟩⟩,⟨⟨⟨Z316,(R (R Z7052 u10 10) u74 74),Z316,Z316⟩,(R u85 Z1512 85),(R u48 Z2402 48),Z3632⟩,⟨⟨Z622,(R (R Z7292 u10 10) u74 74),Z622,Z622⟩,Z1770,Z2675,Z3872⟩,⟨⟨Z1019,(R (R Z7770 u37 37) u101 101),Z1019,Z1019⟩,(R u48 Z2035 48),Z3044,Z4459⟩,⟨(R u25 (R (R Z1275 u9 9) u17 17) 25),Z2230,Z3319,(R (R Z6758 u10 10) u74 74)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R (R Z6860 u37 37) u101 101),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u25 Z1374 25),(R u112 Z2273 112),Z3384⟩,⟨⟨Z382,(R (R Z7182 u10 10) u74 74),Z382,Z382⟩,(R u32 Z1575 32),(R u112 Z2481 112),Z3704⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z7395,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,Z1834,(R u55 Z2797 55),Z4051⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R Z2108 u9 9) u57 57),(R Z3103 u128 128),Z4683⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z6924 u37 37) u101 101),(R Z188 u67 67),(R Z188 u67 67)⟩,(R Z1412 u89 89),Z2328,Z3491⟩,⟨⟨Z519,(R (R Z7214 u10 10) u74 74),Z519,Z519⟩,(R u96 Z1644 96),(R u118 (R u113 Z2555 113) 118),Z3771⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z7540 u37 37) u101 101),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,Z1863,(R u113 Z2933 113),Z4147⟩,⟨(R u55 Z1167 55),Z2164,Z3147,Z5060⟩⟩,⟨⟨⟨Z288,(R (R Z7013 u37 37) u101 101),Z288,Z288⟩,Z1466,(R u48 Z2363 48),Z3560⟩,⟨⟨(R Z564 u67 67),(R (R (R (R Z7269 u10 10) u37 37) u74 74) u101 101),(R Z564 u67 67),(R Z564 u67 67)⟩,(R (R Z1737 u2 2) u50 50),(R (R Z2649 u50 50) u51 51),Z3852⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R Z7733 u37 37) u101 101),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,Z1995,Z2997,Z4296⟩,⟨(R u96 Z1229 96),Z2205,(R u55 Z3222 55),Z5666⟩⟩,⟨⟨⟨(R Z323 u3 3),Z7092,(R Z323 u3 3),(R Z323 u3 3)⟩,(R u32 Z1532 32),(R u112 Z2428 112),Z3641⟩,⟨⟨Z634,(R (R Z7324 u37 37) u101 101),Z634,Z634⟩,Z1796,Z2679,Z3878⟩,⟨⟨Z1024,Z7776,Z1024,Z1024⟩,(R u48 Z2048 48),Z3051,Z4499⟩,⟨Z1307,Z2235,Z3323,(R (R Z6771 u37 37) u101 101)⟩⟩⟩,⟨⟨⟨⟨Z159,Z6867,Z159,Z159⟩,Z1385,(R u112 Z2280 112),Z3424⟩,⟨⟨Z398,(R (R Z7193 u10 10) u74 74),Z398,Z398⟩,(R u96 Z1600 96),(R u113 Z2508 113),Z3735⟩,⟨⟨Z761,Z7451,Z761,Z761⟩,Z1846,(R u55 (R Z2808 u51 51) 55),Z4087⟩,⟨(R u85 Z1124 85),Z2119,Z3114,Z4727⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R Z6951 u37 37) u101 101),(R Z192 u67 67),(R Z192 u67 67)⟩,(R u32 Z1420 32),(R Z2342 u101 101),Z3498⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z7225 u10 10) u74 74),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R u96 Z1652 96),(R u113 Z2603 113),Z3794⟩,⟨⟨Z921,Z7550,Z921,Z921⟩,Z1870,(R (R Z2967 u50 50) u57 57),Z4179⟩,⟨(R u85 Z1185 85),Z2170,(R Z3157 u117 117),Z5122⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z7039 u10 10) u74 74),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u25 Z1485 25),(R u112 Z2377 112),Z3595⟩,⟨⟨Z600,(R (R Z7275 u10 10) u74 74),Z600,Z600⟩,Z1753,Z2659,Z3857⟩,⟨⟨Z992,(R (R Z7742 u37 37) u101 101),Z992,Z992⟩,Z2021,Z3018,Z4347⟩,⟨(R u96 Z1238 96),Z2218,Z3253,Z6741⟩⟩,⟨⟨⟨Z336,Z7138,Z336,Z336⟩,(R u96 Z1546 96),(R u112 Z2432 112),Z3647⟩,⟨⟨Z648,Z7360,Z648,Z648⟩,Z1812,(R u118 Z2775 118),Z3975⟩,⟨⟨Z1035,(R (R Z7797 u37 37) u101 101),Z1035,Z1035⟩,(R u112 Z2064 112),(R Z3075 u64 64),Z4555⟩,⟨Z1348,Z2239,Z3327,(R (R Z6798 u37 37) u101 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19821 ok19821)
