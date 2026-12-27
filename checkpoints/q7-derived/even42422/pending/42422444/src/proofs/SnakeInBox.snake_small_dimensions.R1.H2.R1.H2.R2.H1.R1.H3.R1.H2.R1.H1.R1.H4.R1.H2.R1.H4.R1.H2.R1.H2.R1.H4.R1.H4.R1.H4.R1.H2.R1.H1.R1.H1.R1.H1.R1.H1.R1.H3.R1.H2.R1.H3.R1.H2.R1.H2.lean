import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s35451 : Store4 := (node (node (node (node (node (node (lf 2113546) (lf 3309875) (lf 91266713272358) (lf 2113546)) (node (lf 89464347826477860678582280) (lf 9298140883638609985564) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14832738501) (lf 141296371384328) (lf 14832738501) (lf 14832738501)) (node (lf 9150666052579047833768) (lf 9224470989938833129480) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 17043571204107) (lf 3228003) (lf 9224471030620763357266) (lf 17043571204107)) (node (lf 168229171789875) (lf 9298275992726942973982) (lf 168229171789875) (lf 168229171789875)) (node (lf 102762974726248130400632900) (lf 141298384551956) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9298276040563618382004) (lf 945832894810177548) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 118207768879251) (lf 8855139796094808195088) (lf 118207768879251) (lf 118207768879251)) (node (lf 104466222637210) (lf 9150548925446248644652) (lf 104466222637210) (lf 104466222637210)) (node (lf 51133398278171) (lf 115459526115378) (lf 51133398278171) (lf 51133398278171)) (node (lf 1144052860663316666) (lf 9224480000436622770190) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 85837127663781805736230924) (lf 8043681219631762702360) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515681) (lf 7896161328929044070458) (lf 1515681) (lf 1515681)) (node (lf 778321) (lf 639585915219591176) (lf 778321) (lf 778321)) (node (lf 3244301) (lf 747680008763654166) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1188989886728962057) (lf 3195205) (lf 9003056034351061729318) (lf 1188989886728962057)) (node (lf 3959808011) (lf 8043564129339985739806) (lf 3959808011) (lf 3959808011)) (node (lf 5436465225) (lf 141296639574028) (lf 5436465225) (lf 5436465225)) (node (lf 17114734767) (lf 76969169551372) (lf 17114734767) (lf 17114734767))) (node (node (lf 113261375783055) (lf 3539313) (lf 113261375783055) (lf 113261375783055)) (node (lf 34638307680279) (lf 9150422822457658785832) (lf 34638307680279) (lf 34638307680279)) (node (lf 1761367) (lf 747686058896179222) (lf 1761367) (lf 1761367)) (node (lf 140204444672183) (lf 1044913185855012878) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 84628054144109948558278664) (lf 7379472327789397770256) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12685107381) (lf 8855337970971087274030) (lf 12685107381) (lf 12685107381)) (node (lf 14698569883) (lf 141300398391364) (lf 14698569883) (lf 14698569883)) (node (lf 139104664395965) (lf 84669643309076) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 86441664369572614550798358) (lf 7822131141761518780444) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 125908377247941) (lf 9150539933640156676168) (lf 125908377247941) (lf 125908377247941)) (node (lf 1777873) (lf 74774038609928) (lf 1777873) (lf 1777873)) (node (lf 3211543) (lf 8560235088593331830806) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1006739467) (lf 3391821) (lf 115455969345586) (lf 1006739467)) (node (lf 1433647) (lf 8043600158137004769310) (lf 1433647) (lf 1433647)) (node (lf 16174948553) (lf 1157559254048997388) (lf 16174948553) (lf 16174948553)) (node (lf 13577380161131920359472) (lf 9224047653772882788364) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 79724190736521) (lf 3187075) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651826838) (lf 9372062974519473537064) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415255) (lf 747686059164614682) (lf 135804250415255) (lf 135804250415255)) (node (lf 113643749955258445950943320) (lf 9224065669270903930894) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 32437673615371) (lf 9297996761853464100880) (lf 32437673615371) (lf 32437673615371)) (node (lf 4228309023) (lf 9372080995515052818484) (lf 4228309023) (lf 4228309023)) (node (lf 14832853197) (lf 1157562557281550418) (lf 14832853197) (lf 14832853197)) (node (lf 2105473) (lf 137447141163028) (lf 2105473) (lf 2105473))) (node (node (lf 1319071) (lf 8043564128240474112028) (lf 1319071) (lf 1319071)) (node (lf 7047028805) (lf 9372026966613175435342) (lf 7047028805) (lf 7047028805)) (node (lf 1876165) (lf 9076491713382424199176) (lf 1876165) (lf 1876165)) (node (lf 3490077) (lf 747682207786909722) (lf 3490077) (lf 3490077)))) (node (node (node (lf 86321394720901) (lf 3473751) (lf 9076843027138708570180) (lf 86321394720901)) (node (lf 3288670225) (lf 9371864810638310735902) (lf 3288670225) (lf 3288670225)) (node (lf 1089990970954121427) (lf 945844441963970574) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 1675407239156768852) (lf 9076545758776975998988) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 46732801155093) (lf 3473791) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622825) (lf 9371765739143089799212) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 1157560354500165658) (lf 5973385241) (lf 5973385241)) (node (lf 69827377979483) (lf 882783599538503694) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 837756402579759250) (lf 8043492068447412797464) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1056831) (lf 9371909859828724056118) (lf 1056831) (lf 1056831)) (node (lf 6376054815) (lf 1157562559563251828) (lf 6376054815) (lf 6376054815)) (node (lf 3285391) (lf 135247849947156) (lf 3285391) (lf 3285391))) (node (node (lf 30239724216359) (lf 8855274910680699322396) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262142083443753096) (lf 9372081028500401651824) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404873) (lf 7748515291257270468616) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162411) (lf 9224254827052323602458) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1122437) (lf 3359031) (lf 7748515307749944885286) (lf 1122437)) (node (lf 11342766217) (lf 6862945487022662680606) (lf 11342766217) (lf 11342766217)) (node (lf 990906280989720716) (lf 1157540562082611208) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1007723) (lf 5682236762817187397644) (lf 1007723) (lf 1007723))) (node (node (lf 43433863553039) (lf 3211625) (lf 1126027458379612264) (lf 43433863553039)) (node (lf 33538661834773) (lf 7379481348182792060968) (lf 33538661834773) (lf 33538661834773)) (node (lf 119311307530437) (lf 115459526115348) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 1044912086612508684) (lf 2023543) (lf 2023543))) (node (node (lf 100615985488019) (lf 6641539514444890226704) (lf 100615985488019) (lf 100615985488019)) (node (lf 137451571470490) (lf 9150666019036560490540) (lf 137451571470490) (lf 137451571470490)) (node (lf 67626072694811) (lf 10805411890) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732084845) (lf 882787994900283412) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1302559) (lf 8043744270026546003992) (lf 1302559) (lf 1302559)) (node (lf 2105505) (lf 9298122885732774887482) (lf 2105505) (lf 2105505)) (node (lf 729169) (lf 7231763262812585050120) (lf 729169) (lf 729169)) (node (lf 3293455) (lf 882787994900512790) (lf 3293455) (lf 3293455)))) (node (node (node (lf 92919001325701) (lf 3342661) (lf 1107976775717978150) (lf 92919001325701)) (node (lf 1342104577880981514) (lf 6862999530218191224862) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 7583965261) (lf 1157509776025010188) (lf 7583965261) (lf 7583965261)) (node (lf 15503843503) (lf 76973061865484) (lf 15503843503) (lf 15503843503))) (node (node (lf 9346855575561) (lf 3342709) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 8043681228427855724584) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426915254295) (lf 882794047717539862) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310192311) (lf 1125977980355641358) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 101715094462601) (lf 8855211853688846254096) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058221) (lf 9371909855430677545006) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 1157560357318737988) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 91262820859924) (lf 2089087) (lf 2089087))) (node (node (lf 105014032031887) (lf 9150296715071022415900) (lf 105014032031887) (lf 105014032031887)) (node (lf 954875284611965060) (lf 9371909869724328706120) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1712289) (lf 6124994647185017716744) (lf 1712289) (lf 1712289)) (node (lf 3424537) (lf 1044917584170647574) (lf 3424537) (lf 3424537)))) (node (node (node (lf 122891) (lf 3457359) (lf 127550597431346) (lf 122891)) (node (lf 11879702695) (lf 7379535385880762466334) (lf 11879702695) (lf 11879702695)) (node (lf 50033618231379) (lf 88520215658510) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153054011328954544) (lf 7748326142271943819276) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 97316510998665) (lf 3309947) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639541) (lf 6715425585324827770924) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068439) (lf 882794047985975322) (lf 135804653068439) (lf 135804653068439)) (node (lf 113643749955257345633878072) (lf 8560036925811680657422) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10404224882845128286218) (lf 8043744265628499492880) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8523341855) (lf 8855274924974350483510) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 1108013060339974248) (lf 16980353237) (lf 16980353237)) (node (lf 1056881) (lf 1107993268392067092) (lf 1056881) (lf 1056881))) (node (node (lf 12148121769) (lf 8043591149838238384156) (lf 12148121769) (lf 12148121769)) (node (lf 5973286921) (lf 9298276022413756923988) (lf 5973286921) (lf 5973286921)) (node (lf 2023655) (lf 7748380183268449107976) (lf 2023655) (lf 2023655)) (node (lf 3473695) (lf 882790193923768346) (lf 3473695) (lf 3473695)))) (node (node (node (lf 112711552868493) (lf 3490139) (lf 1126007667170312260) (lf 112711552868493)) (node (lf 11879702697) (lf 9150512888952648220702) (lf 11879702697) (lf 11879702697)) (node (lf 1089990970954113170) (lf 88520216379406) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 136905641320629) (lf 1044912086343630860) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1243039680132481045) (lf 6346364587667236257808) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 33539064487963) (lf 8043618180232095678508) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384981) (lf 882796790993436705) (lf 14564384981) (lf 14564384981)) (node (lf 69827243630683) (lf 8560235084195285319694) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 981886983952621714) (lf 7379454317788934766616) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1056817) (lf 9372062982216054931510) (lf 1056817) (lf 1056817)) (node (lf 14967070935) (lf 630578715964833800) (lf 14967070935) (lf 14967070935)) (node (lf 3350935) (lf 1126035154961088532) (lf 3350935) (lf 3350935))) (node (node (lf 161631833538599) (lf 7822320292945868685340) (lf 161631833538599) (lf 161631833538599)) (node (lf 1687756) (lf 88521021857818) (lf 1687756) (lf 1687756)) (node (lf 132506789388457) (lf 8560235080896750436360) (lf 132506789388457) (lf 132506789388457)) (node (lf 3309867) (lf 9076743924857162055706) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1613957) (lf 3375425) (lf 9076680881059448520742) (lf 1613957)) (node (lf 15637815465) (lf 6641602572536254922782) (lf 15637815465) (lf 15637815465)) (node (lf 14027448463) (lf 1157559253780561928) (lf 14027448463) (lf 14027448463)) (node (lf 68727060930605) (lf 7748272099076415275020) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9961593105863934074890) (lf 3244397) (lf 1126035154961088620) (lf 9961593105863934074890)) (node (lf 16443187381) (lf 7379517376979811090472) (lf 16443187381) (lf 16443187381)) (node (lf 134704738771141) (lf 10805411860) (lf 134704738771141) (lf 134704738771141)) (node (lf 69826975031351) (lf 1107962482066817036) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 963857191877664914) (lf 7526983229984559317008) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094124077) (lf 6863008546213539004462) (lf 4094124077) (lf 4094124077)) (node (lf 12765696388745191374874) (lf 141303753916466) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 68727329366077) (lf 1098960780235292692) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 34636696870927) (lf 6198817663272125448220) (lf 34636696870927) (lf 34636696870927)) (node (lf 1459212463857270853) (lf 9298140900131284402234) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827033) (lf 9002650693891923230728) (lf 1827033) (lf 1827033)) (node (lf 3457297) (lf 1107967979624480790) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110511187435657) (lf 3260743) (lf 9224480013630762303526) (lf 110511187435657)) (node (lf 1342130966965370890) (lf 7822230222052832739358) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 7583965201) (lf 882782501436162060) (lf 7583965201) (lf 7583965201)) (node (lf 131956832059566) (lf 6124994649384040972300) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 26939175837705) (lf 3309943) (lf 26939175837705) (lf 26939175837705)) (node (lf 135802102669463) (lf 9298113868637915480104) (lf 135802102669463) (lf 135802102669463)) (node (lf 7986667603) (lf 88520753250326) (lf 7986667603) (lf 7986667603)) (node (lf 9372063017957968232630) (lf 9002686725987477143566) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 7969822190145161576584) (lf 7379517363785671557136) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16980091053) (lf 9372080992216517935150) (lf 16980091053) (lf 16980091053)) (node (lf 6241869853) (lf 1157552661676752978) (lf 6241869853) (lf 6241869853)) (node (lf 14093889002893577273406) (lf 1107976775717404692) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 8191210140627843104918) (lf 7379454319987958022172) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5839118409) (lf 9298276015816687157320) (lf 5839118409) (lf 5839118409)) (node (lf 1990885) (lf 9224047651573859532808) (lf 1990885) (lf 1990885)) (node (lf 3195163) (lf 1107967979624955926) (lf 3195163) (lf 3195163)))) (node (node (node (lf 24740957921293) (lf 3277139) (lf 137447141638194) (lf 24740957921293)) (node (lf 12819226767) (lf 7896044219945569435678) (lf 12819226767) (lf 12819226767)) (node (lf 185823505596499) (lf 725164211931660302) (lf 185823505596499) (lf 185823505596499)) (node (lf 16846348531) (lf 9076491715581447454732) (lf 16846348531) (lf 16846348531))) (node (node (lf 7674638256168252850312) (lf 3441021) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639157) (lf 7600869300864496861228) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568621101206) (lf 1044923634571608090) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 136905641238745) (lf 9224119712466432475150) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 87421711769747) (lf 5829873772398985314328) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819292319) (lf 8855337975369133785142) (lf 12819292319) (lf 12819292319)) (node (lf 16980353181) (lf 141303619682412) (lf 16980353181) (lf 16980353181)) (node (lf 2105585) (lf 1098993765584617492) (lf 2105585) (lf 2105585))) (node (node (lf 12148121733) (lf 7896026204447548293148) (lf 12148121733) (lf 12148121733)) (node (lf 128107132035269) (lf 9150666042126304673878) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 9076545756577952743432) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211559) (lf 1098962979258777626) (lf 3211559) (lf 3211559)))) (node (node (node (lf 112711552966797) (lf 3408225) (lf 1044950569519480914) (lf 112711552966797)) (node (lf 11879686289) (lf 8043744273325080887326) (lf 11879686289) (lf 11879686289)) (node (lf 51132995625029) (lf 1157560353694859278) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028053) (lf 1125976880844259340) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 47830836387863) (lf 5829873768000938803216) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341787) (lf 8855337969871575646252) (lf 4228341787) (lf 4228341787)) (node (lf 14564368585) (lf 1157540564095877158) (lf 14564368585) (lf 14564368585)) (node (lf 13946297033705294348346) (lf 9224317870850037137422) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 51129237069845) (lf 6862999526919656341528) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564849) (lf 8855337977568157040698) (lf 1564849) (lf 1564849)) (node (lf 14967038159) (lf 630578717978099720) (lf 14967038159) (lf 14967038159)) (node (lf 3514795) (lf 8559982887014198624278) (lf 3514795) (lf 3514795))) (node (node (lf 126455515512999) (lf 9371864809538799108124) (lf 126455515512999) (lf 126455515512999)) (node (lf 44535388872717) (lf 725156514947497992) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803273) (lf 9224317867551502254088) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457325) (lf 9224416956638909235226) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 40134926082057) (lf 3506497) (lf 9002956955159259398182) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 7895981169550786134046) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1695887) (lf 725157614727577612) (lf 1695887) (lf 1695887)) (node (lf 13429734148749316948012) (lf 9076437672385918910476) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 113811198713999) (lf 3441009) (lf 113811198713999) (lf 113811198713999)) (node (lf 31339772796967) (lf 9371765736944066543656) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269854716114) (lf 135250735710228) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1684415537855774774) (lf 747675606019375118) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 1253401) (lf 9150296708473952649232) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 8043618181331607306286) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356819) (lf 1157540566109143108) (lf 138003676356819) (lf 138003676356819)) (node (lf 114852675792886373586534460) (lf 84665750994964) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 52228882882575) (lf 6862900449926877265948) (lf 52228882882575) (lf 52228882882575)) (node (lf 117111747322053) (lf 9372062984415078187066) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810649) (lf 747672307484491784) (lf 1810649) (lf 1810649)) (node (lf 3195157) (lf 882787997585014806) (lf 3195157) (lf 3195157)))) (node (node (node (lf 900803498022609028) (lf 3424585) (lf 1098986069003108402) (lf 900803498022609028)) (node (lf 11068532865974057410572) (lf 9297969747952281223198) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14027448465) (lf 1157552656979132428) (lf 14027448465) (lf 14027448465)) (node (lf 62129722695761) (lf 8559964867118130970636) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 82209907356971112272592904) (lf 3449251) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135801968320663) (lf 9150666016837537234984) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376054807) (lf 1107974029086474262) (lf 6376054807) (lf 6376054807)) (node (lf 2039929) (lf 7231817309306648477710) (lf 2039929) (lf 2039929))) (node (node (lf 50029859676187) (lf 7379535378184181071888) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228341807) (lf 8043618184630142189620) (lf 4228341807) (lf 4228341807)) (node (lf 8389369933) (lf 1157559258746617938) (lf 8389369933) (lf 8389369933)) (node (lf 17114816703) (lf 127550328553492) (lf 17114816703) (lf 17114816703))) (node (node (lf 270367) (lf 6862963500321660567580) (lf 270367) (lf 270367)) (node (lf 21878194248) (lf 9371927886321861476428) (lf 21878194248) (lf 21878194248)) (node (lf 15638241477) (lf 7748326140072920563720) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 747682203894595610) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9887652997286160605194) (lf 3424597) (lf 9076743947946906239044) (lf 9887652997286160605194)) (node (lf 3288719377) (lf 9297996769550045495326) (lf 3288719377) (lf 3288719377)) (node (lf 133604958691475) (lf 88520215904270) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727597867093) (lf 7748380185467472363532) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161240211) (lf 3359103) (lf 14161240211) (lf 14161240211)) (node (lf 12416622761) (lf 8855247897879028072492) (lf 12416622761) (lf 12416622761)) (node (lf 8120901719) (lf 1098966830100152346) (lf 8120901719) (lf 8120901719)) (node (lf 9445854497302006923448) (lf 1107963581577969678) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 120407060603027) (lf 8043483061248158040088) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325151) (lf 9371900852629469298742) (lf 17114325151) (lf 17114325151)) (node (lf 8523604059) (lf 141304022384748) (lf 8523604059) (lf 8523604059)) (node (lf 3219847) (lf 1099005860212703252) (lf 3219847) (lf 3219847))) (node (node (lf 125355869667460) (lf 7600896313666168111132) (lf 125355869667460) (lf 125355869667460)) (node (lf 128106595131529) (lf 9372026973210245202010) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361844068098120) (lf 1044909887320375304) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3424553) (lf 8560172040397571784730) (lf 3424553) (lf 3424553)))) (node (node (node (lf 918828892453732493) (lf 3514795) (lf 1098993765584830546) (lf 918828892453732493)) (node (lf 16174686353) (lf 9371927861033094037534) (lf 16174686353) (lf 16174686353)) (node (lf 64327672045637) (lf 141297310679060) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664461493) (lf 9002893890470824935436) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1252047979033067543) (lf 7379400270195359711248) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8254873651) (lf 8043708252224643252268) (lf 8254873651) (lf 8254873651)) (node (lf 14564270233) (lf 1157560355305472038) (lf 14564270233) (lf 14564270233)) (node (lf 139105067229403) (lf 1107963581578444814) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 51131384569877) (lf 9371765728147973521432) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548465) (lf 7822338323837052616762) (lf 1548465) (lf 1548465)) (node (lf 14966972575) (lf 630578721870413832) (lf 14966972575) (lf 14966972575)) (node (lf 3211529) (lf 9224065673668950442006) (lf 3211529) (lf 3211529))) (node (node (lf 26940786663433) (lf 9298122869240100470812) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124504285802504204) (lf 141296371138568) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 9150666052579048063176) (lf 1098953083654602760) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162419) (lf 9076897047244492931098) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 1204357) (lf 3326259) (lf 1098969576328544294) (lf 1204357)) (node (lf 10920940896786848227336) (lf 9371927859933582409756) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 13758931085) (lf 882794046778015752) (lf 13758931085) (lf 13758931085)) (node (lf 9150666052578913616040) (lf 9224479997138087886856) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 43431850270731) (lf 3260771) (lf 9224480037820018114642) (lf 43431850270731)) (node (lf 168229171806259) (lf 9372080983420424912926) (lf 168229171806259) (lf 168229171806259)) (node (lf 102762089264516544363790356) (lf 10804936724) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 9150688575524852891828) (lf 9002956940865608237068) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 100615985504407) (lf 9150287701274697891856) (lf 100615985504407) (lf 100615985504407)) (node (lf 137451705696443) (lf 9298122878036193493036) (lf 137451705696443) (lf 137451705696443)) (node (lf 67626206978075) (lf 141301337702450) (lf 67626206978075) (lf 67626206978075)) (node (lf 1135045111048782010) (lf 693636807732150292) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 990895282853224602) (lf 7822338305145354944536) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 2105529) (lf 8043735281518988918842) (lf 2105529) (lf 2105529)) (node (lf 1056863) (lf 5534662808028219293704) (lf 1056863) (lf 1056863)) (node (lf 3326221) (lf 9002758787979561713686) (lf 3326221) (lf 3326221)))) (node (node (node (lf 84122371432581) (lf 3227973) (lf 9076843010646034153510) (lf 84122371432581)) (node (lf 7181131823) (lf 8855220868584682405918) (lf 7181131823) (lf 7181131823)) (node (lf 7583965263) (lf 725162012774154252) (lf 7583965263) (lf 7583965263)) (node (lf 16174932143) (lf 882782497342128140) (lf 16174932143) (lf 16174932143))) (node (node (lf 927837191354318991) (lf 3178869) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 30239992635415) (lf 9371783751342576058408) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254355) (lf 1157516373765963798) (lf 65426915254355) (lf 65426915254355)) (node (lf 136905775308983) (lf 78072573493262) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 84628054252200188107210772) (lf 7822194185559232315408) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685107373) (lf 9150485876150976970798) (lf 12685107373) (lf 12685107373)) (node (lf 138003407855771) (lf 1098986072023400516) (lf 138003407855771) (lf 138003407855771)) (node (lf 1153060609606975708) (lf 1098962979258581012) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 86441664369572614550798350) (lf 7895918118056491204636) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 117111747289221) (lf 9298113886230101524552) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105561) (lf 1107960283042840584) (lf 2105561) (lf 2105561)) (node (lf 3277079) (lf 945838392368316438) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1812045835) (lf 3457357) (lf 1098993765584617522) (lf 1812045835)) (node (lf 3154436111) (lf 8855256897381701435422) (lf 3154436111) (lf 3154436111)) (node (lf 14027399313) (lf 1107974028415385612) (lf 14027399313) (lf 14027399313)) (node (lf 111225898279994892218925104) (lf 6125012663782550487052) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 97316511015053) (lf 3219847) (lf 97316511015053) (lf 97316511015053)) (node (lf 3825655833) (lf 9372080988917983051816) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068499) (lf 1157516374034399258) (lf 135804653068499) (lf 135804653068499)) (node (lf 113643749955258445950943288) (lf 747675606824828942) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 50029859659787) (lf 9371783738148436525072) (lf 50029859659787) (lf 50029859659787)) (node (lf 8523341879) (lf 7379535399074901999670) (lf 8523341879) (lf 8523341879)) (node (lf 16980353243) (lf 141302814310504) (lf 16980353243) (lf 16980353243)) (node (lf 1056895) (lf 945863679390810132) (lf 1056895) (lf 1056895))) (node (node (lf 1319069) (lf 6862999529118679597084) (lf 1319069) (lf 1319069)) (node (lf 4899512329) (lf 9372081009808703979598) (lf 4899512329) (lf 4899512329)) (node (lf 1908967) (lf 9224065665972369047560) (lf 1908967) (lf 1908967)) (node (lf 3522845) (lf 9002758790178584969242) (lf 3522845) (lf 3522845)))) (node (node (node (lf 112709673787525) (lf 3539287) (lf 9224416979728653418564) (lf 112709673787525)) (node (lf 7583703081) (lf 7896134291938117009438) (lf 7583703081) (lf 7583703081)) (node (lf 981902380739747986) (lf 1157540562485264398) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1675405039931916340) (lf 9224119711366920847372) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 46732801187861) (lf 3506559) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622809) (lf 7379535393577343860780) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 1125988427864424474) (lf 8120901705) (lf 8120901705)) (node (lf 69827377979451) (lf 9002893891570336563214) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 981871590655615122) (lf 8855148807692109463576) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 499761) (lf 9371927874227233570870) (lf 499761) (lf 499761)) (node (lf 8523604047) (lf 1126035157578367094) (lf 8523604047) (lf 8523604047)) (node (lf 3293443) (lf 137447141638164) (lf 3293443) (lf 3293443))) (node (node (lf 1324087980348211239) (lf 9150422815860589019164) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14698537165) (lf 9372081032898448162936) (lf 14698537165) (lf 14698537165)) (node (lf 136904835915977) (lf 882780301003620360) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195179) (lf 8560235090792355086362) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 13221568645) (lf 3522871) (lf 8560172046994641551398) (lf 13221568645)) (node (lf 15637749927) (lf 7379454321087469649950) (lf 15637749927) (lf 15637749927)) (node (lf 1695823) (lf 1044923633363648520) (lf 1695823) (lf 1695823)) (node (lf 68727060930667) (lf 6124958620587021942796) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 43432789794827) (lf 3309929) (lf 9076897090125446414440) (lf 43432789794827)) (node (lf 64324987412501) (lf 8855220874082240544808) (lf 64324987412501) (lf 64324987412501)) (node (lf 134704738771155) (lf 115457378631700) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827109511255) (lf 9003056020057410568204) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118208171532435) (lf 6715326490739862650896) (lf 118208171532435) (lf 118208171532435)) (node (lf 137451705688218) (lf 9372026947921477763116) (lf 137451705688218) (lf 137451705688218)) (node (lf 12765570287955625000986) (lf 17247862834) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 68727732084797) (lf 945838390622994452) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 17044242358287) (lf 9150548914451132366872) (lf 17044242358287) (lf 17044242358287)) (node (lf 9445588753034933305504) (lf 9371909862027747311674) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056857) (lf 7748272096877392019464) (lf 1056857) (lf 1056857)) (node (lf 3375377) (lf 945838390623223830) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110511187370117) (lf 3162439) (lf 1125991174495895590) (lf 110511187370117)) (node (lf 1342130966965370924) (lf 7379508364282998194206) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5436448785) (lf 747686058225090572) (lf 5436448785) (lf 5436448785)) (node (lf 17114456239) (lf 1098955282677137420) (lf 17114456239) (lf 17114456239))) (node (node (lf 26939175854093) (lf 3211639) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407757334) (lf 9298059825442386935848) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6376054867) (lf 945844442500841494) (lf 6376054867) (lf 6376054867)) (node (lf 135805189939383) (lf 6124994650483552600078) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 828750302635278472) (lf 9150359758868735950864) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12685058205) (lf 9150666020136072118318) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 1126007669787672644) (lf 6241869909) (lf 6241869909)) (node (lf 14093889002893577470046) (lf 945847186716147732) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 105014031999119) (lf 9297870667660967264284) (lf 105014031999119) (lf 105014031999119)) (node (lf 1026932878649892996) (lf 9150566955237920948296) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9445732885817342951584) (lf 7748308125674411048968) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3473689) (lf 9003056025554968707094) (lf 3473689) (lf 3473689)))) (node (node (node (lf 221195) (lf 3162451) (lf 1099005860212703282) (lf 221195)) (node (lf 105015105872015) (lf 7527109338470707314718) (lf 105015105872015) (lf 105015105872015)) (node (lf 1522266157846528083) (lf 141296773791758) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16577896691) (lf 8559982881516640485388) (lf 16577896691) (lf 16577896691))) (node (node (lf 6493974569610265067656) (lf 3375485) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3825541145) (lf 6862999537914772619308) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568621101266) (lf 882790198017556506) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 136905775554793) (lf 747675610717143054) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10404368998033204142090) (lf 9150548910053085855760) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819325111) (lf 9150422830154240180278) (lf 12819325111) (lf 12819325111)) (node (lf 14832803997) (lf 1157560359734657128) (lf 14832803997) (lf 14832803997)) (node (lf 2105599) (lf 1126007667169984532) (lf 2105599) (lf 2105599))) (node (node (lf 11611218053) (lf 9371756723147742019612) (lf 11611218053) (lf 11611218053)) (node (lf 7047028745) (lf 9372081013107238862932) (lf 7047028745) (lf 7047028745)) (node (lf 1892519) (lf 8560036922513145774088) (lf 1892519) (lf 1892519)) (node (lf 3490079) (lf 945840589646479386) (lf 3490079) (lf 3490079)))) (node (node (node (lf 95118293049477) (lf 3539291) (lf 9076897070334237114436) (lf 95118293049477)) (node (lf 11879702673) (lf 9298086841542593069086) (lf 11879702673) (lf 11879702673)) (node (lf 1744981) (lf 141296774512654) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 76973062111244) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1243039680132513813) (lf 6862873421732043227152) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 67624059232283) (lf 8855274919476792344620) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384969) (lf 882796797234806822) (lf 14564384969) (lf 14564384969)) (node (lf 69827243630651) (lf 945833994321805326) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1286173) (lf 6641602569237720039448) (lf 1286173) (lf 1286173)) (node (lf 96718788214909369626001440) (lf 9372080996614564446262) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070927) (lf 5534653800828964536328) (lf 14967070927) (lf 14967070927)) (node (lf 3416479) (lf 6125012669280108625942) (lf 3416479) (lf 3416479))) (node (node (lf 100617059377319) (lf 8043681221830785957916) (lf 100617059377319) (lf 100617059377319)) (node (lf 1786060) (lf 141302814277665) (lf 1786060) (lf 1786060)) (node (lf 136904835899593) (lf 945830695786921992) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326251) (lf 1044919783193903130) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1122313) (lf 3408193) (lf 9224254833649393369126) (lf 1122313)) (node (lf 12416524425) (lf 6862963501421172195358) (lf 12416524425) (lf 12416524425)) (node (lf 14027448463) (lf 1157560353292206088) (lf 14027448463) (lf 14027448463)) (node (lf 62129722466349) (lf 8559928838321111941132) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9961593105864873598986) (lf 3309933) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16443220149) (lf 7896026211044618059816) (lf 16443220149) (lf 16443220149)) (node (lf 134705007206597) (lf 17247862804) (lf 134705007206597) (lf 134705007206597)) (node (lf 1684415537923154006) (lf 1125976880844734476) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 963870386017198226) (lf 7895918111459421437968) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4094124061) (lf 7896026214343152943150) (lf 4094124061) (lf 4094124061)) (node (lf 14832853203) (lf 137449758998578) (lf 14832853203) (lf 14832853203)) (node (lf 114852675792889672658419772) (lf 1107967979624251412) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 52228882915343) (lf 6346391615862070296604) (lf 52228882915343) (lf 52228882915343)) (node (lf 178125984563269) (lf 9371927876426256826426) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827025) (lf 9076437670186895654920) (lf 1827025) (lf 1827025)) (node (lf 3490065) (lf 1125982378402398230) (lf 3490065) (lf 3490065)))) (node (node (node (lf 110512261177481) (lf 3293511) (lf 945863679390810162) (lf 110512261177481)) (node (lf 1417261) (lf 8043591150937750011934) (lf 1417261) (lf 1417261)) (node (lf 14027448525) (lf 945844441829752844) (lf 14027448525) (lf 14027448525)) (node (lf 139654084542638) (lf 675616913275142156) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 44531361882121) (lf 3375481) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015642742935) (lf 8855401018067335692328) (lf 105015642742935) (lf 105015642742935)) (node (lf 5839151127) (lf 141297311383574) (lf 5839151127) (lf 5839151127)) (node (lf 9150697582724241866934) (lf 9224047654872394416142) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 972878685320454280) (lf 7600878292670588829712) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16980091037) (lf 9371765743541136310324) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 115459526328402) (lf 6241820749) (lf 6241820749)) (node (lf 14093889002893308837950) (lf 1125991174495322132) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 8191210140627843104910) (lf 8043537106642709839900) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 179226167328840) (lf 9372062992111659581512) (lf 179226167328840) (lf 179226167328840)) (node (lf 1990887) (lf 6125012661583527231496) (lf 1990887) (lf 1990887)) (node (lf 3244315) (lf 1125982378402873366) (lf 3244315) (lf 3244315)))) (node (node (node (lf 42333143965709) (lf 3293523) (lf 8560235113882099269700) (lf 42333143965709)) (node (lf 855780697969049742) (lf 8043618172535514284062) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 120410953392339) (lf 1157509776159227918) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880275) (lf 9224065668171392303116) (lf 16577880275) (lf 16577880275))) (node (node (lf 7674638256168252833928) (lf 3473789) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639145) (lf 7822230229749414133804) (lf 12416639145) (lf 12416639145)) (node (lf 1777753) (lf 1157552657918656538) (lf 1777753) (lf 1777753)) (node (lf 136905641107641) (lf 882783596854001678) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 102815008792731) (lf 6862891440528599253016) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325175) (lf 9150485880549023481910) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 135250735710316) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 1108000964973576212) (lf 3162371) (lf 3162371))) (node (node (lf 15369412781) (lf 8043600157037493141532) (lf 15369412781) (lf 15369412781)) (node (lf 114912455598217) (lf 9372026971011221946454) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642281) (lf 9224119709167897591816) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227943) (lf 1107970178647736346) (lf 3227943) (lf 3227943)))) (node (node (node (lf 774704907479523460) (lf 3440993) (lf 9003056058540317540434) (lf 774704907479523460)) (node (lf 16174686381) (lf 8855419026968287068190) (lf 16174686381) (lf 16174686381)) (node (lf 64327135158341) (lf 1125988427059118094) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028021) (lf 7748515293456293724172) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 47832447000599) (lf 6346382602065745772560) (lf 47832447000599) (lf 47832447000599)) (node (lf 8254906427) (lf 9150485875051465343020) (lf 8254906427) (lf 8254906427)) (node (lf 16711885013) (lf 1157552658723962918) (lf 16711885013) (lf 16711885013)) (node (lf 13946306040904549089338) (lf 1044913186124136462) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 33537051025421) (lf 7379508360984463310872) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564833) (lf 9150485882748046737466) (lf 1564833) (lf 1564833)) (node (lf 17114587351) (lf 7231754255613330292744) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 693636813235109910) (lf 3547567) (lf 3547567))) (node (node (lf 126456052383911) (lf 8043708243428550230044) (lf 126456052383911) (lf 126456052383911)) (node (lf 51132458639373) (lf 1157502079175065608) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905372803241) (lf 1044909887589253128) (lf 136905372803241) (lf 136905372803241)) (node (lf 3506477) (lf 1098962979259252762) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1188972293469110281) (lf 3522881) (lf 9076743931454231822374) (lf 1188972293469110281)) (node (lf 3959808045) (lf 8043555122140730982430) (lf 3959808045) (lf 3959808045)) (node (lf 14966972559) (lf 1157503178955145228) (lf 14966972559) (lf 14966972559)) (node (lf 13429788191944845393964) (lf 675616911396077580) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 113811198828687) (lf 3457393) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339772796951) (lf 7379535391378320605224) (lf 31339772796951) (lf 31339772796951)) (node (lf 1098997070630109380) (lf 137449758998548) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 140204444672243) (lf 78068681179150) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 13745439023113) (lf 9297870661063897497616) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094009373) (lf 8855274920576303972398) (lf 4094009373) (lf 4094009373)) (node (lf 16846151899) (lf 1044942876494856260) (lf 16846151899) (lf 16846151899)) (node (lf 139105067245789) (lf 882790193923571732) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 52231030431767) (lf 7379409283991684235292) (lf 52231030431767) (lf 52231030431767)) (node (lf 125907840344261) (lf 9372080998813587701818) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810641) (lf 74770146295816) (lf 1810641) (lf 1810641)) (node (lf 3277077) (lf 9002893895968383074326) (lf 3277077) (lf 3277077)))) (node (node (node (lf 900812294115631236) (lf 3457353) (lf 1107993268392067122) (lf 900812294115631236)) (node (lf 11879686285) (lf 6863008537417445982238) (lf 11879686285) (lf 11879686285)) (node (lf 14027432137) (lf 88520082161676) (lf 14027432137) (lf 14027432137)) (node (lf 62129722695729) (lf 675616917167456268) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 82209907429036952849072140) (lf 3473785) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 855785096552431766) (lf 9298239969427482083368) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 65427317907479) (lf 1157560354231730198) (lf 65427317907479) (lf 65427317907479)) (node (lf 66528440393833) (lf 7748326143371455447054) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 32437539397643) (lf 7822257235954015617040) (lf 32437539397643) (lf 32437539397643)) (node (lf 4228341791) (lf 7822338320538517733428) (lf 4228341791) (lf 4228341791)) (node (lf 6241755165) (lf 1108000967859552338) (lf 6241755165) (lf 6241755165)) (node (lf 17114783967) (lf 7248166932) (lf 17114783967) (lf 17114783967))) (node (node (lf 270365) (lf 8043555121041219354652) (lf 270365) (lf 270365)) (node (lf 21878194254) (lf 9372026965513663807564) (lf 21878194254) (lf 21878194254)) (node (lf 1908965) (lf 8559982879317617229832) (lf 1908965) (lf 1908965)) (node (lf 3391773) (lf 7231871359099246788634) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9887797112474236461066) (lf 3539285) (lf 9224317900536851087428) (lf 9887797112474236461066)) (node (lf 7583703087) (lf 9371783745845017919518) (lf 7583703087) (lf 7583703087)) (node (lf 133605361377491) (lf 141296774037518) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867061) (lf 8560036924712169029644) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 115459056910483) (lf 3383707) (lf 115459056910483) (lf 115459056910483)) (node (lf 12416622745) (lf 9150395803058917769260) (lf 12416622745) (lf 12416622745)) (node (lf 5973401625) (lf 1157559254988521498) (lf 5973401625) (lf 5973401625)) (node (lf 9445854496202495295672) (lf 1125977980355887118) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 120407194820755) (lf 6862900447727854010392) (lf 120407194820755) (lf 120407194820755)) (node (lf 516157) (lf 8855401025763917086774) (lf 516157) (lf 516157)) (node (lf 6376087583) (lf 1108019659557224564) (lf 6376087583) (lf 6376087583)) (node (lf 3227907) (lf 1108013059601661972) (lf 3227907) (lf 3227907))) (node (node (lf 125356406538372) (lf 7822257242551085383708) (lf 125356406538372) (lf 125356406538372)) (node (lf 1044953874766045380) (lf 9372081016405773746266) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1621357445551554600) (lf 74774038855688) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3457321) (lf 882790196608270362) (lf 3457321) (lf 3457321)))) (node (node (node (lf 918828892453707908) (lf 3539297) (lf 1108000964973789266) (lf 918828892453707908)) (node (lf 32439284441139) (lf 9150666011339979096094) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995510293) (lf 88521021014036) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104664330421) (lf 9076680866765797359628) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1252047979033116695) (lf 7822122127965194256400) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 67623924949019) (lf 8855392013067104190508) (lf 67623924949019) (lf 67623924949019)) (node (lf 16711884953) (lf 1125991177113255974) (lf 16711884953) (lf 16711884953)) (node (lf 140204578857147) (lf 1125977980356362254) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 85835946946058649289785356) (lf 8043618169236979400728) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548449) (lf 8043699252721969889338) (lf 1548449) (lf 1548449)) (node (lf 17114587295) (lf 9002641686692668473352) (lf 17114587295) (lf 17114587295)) (node (lf 3293449) (lf 7231871356900223533078) (lf 3293449) (lf 3293449))) (node (node (lf 57727649128487) (lf 9371909845535072895004) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939109294114897932) (lf 725162012505718792) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579048063144) (lf 1107960283043561480) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195187) (lf 9224480007033692536858) (lf 3195187) (lf 3195187)))))) (node (node (node (node (node (lf 1196164) (lf 3391797) (lf 1107976775717503014) (lf 1196164)) (node (lf 11879653543) (lf 9372026939125384740892) (lf 11879653543) (lf 11879653543)) (node (lf 14832738445) (lf 1157532865501102088) (lf 14832738445) (lf 14832738445)) (node (lf 8255283307) (lf 639588114242846732) (lf 8255283307) (lf 8255283307))) (node (node (lf 25840603766799) (lf 3309923) (lf 1099005860212736104) (lf 25840603766799)) (node (lf 1482805) (lf 6641602578033813061672) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 17247387668) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298262528114529304756) (lf 9076743917160580661260) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118208171548823) (lf 9297861653864642740240) (lf 118208171548823) (lf 118208171548823)) (node (lf 1126004373065261210) (lf 9371909854331165917228) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626341195859) (lf 127554154201138) (lf 67626341195859) (lf 67626341195859)) (node (lf 1144052310303523002) (lf 747680004065902612) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 8117414157133615939724) (lf 9371864807339775852568) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1450145) (lf 8043744288718243676218) (lf 1450145) (lf 1450145)) (node (lf 761945) (lf 6124958618387998687240) (lf 761945) (lf 761945)) (node (lf 3211535) (lf 9076545764274534137878) (lf 3211535) (lf 3211535)))) (node (node (node (lf 92918464454789) (lf 3260741) (lf 9224416963235979001894) (lf 92918464454789)) (node (lf 7181033483) (lf 9150368773764572102686) (lf 7181033483) (lf 7181033483)) (node (lf 5436465169) (lf 1157507577001721868) (lf 5436465169) (lf 5436465169)) (node (lf 17114652879) (lf 945832893064839180) (lf 17114652879) (lf 17114652879))) (node (node (lf 113261375897743) (lf 3277173) (lf 113261375897743) (lf 113261375897743)) (node (lf 65424633258023) (lf 7822320299542938452008) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106587159) (lf 88520752775190) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204310421719) (lf 1098956382188765198) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 84628054252200188107210760) (lf 7895981161854204739600) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685107357) (lf 8855401021365870575662) (lf 12685107357) (lf 12685107357)) (node (lf 16846119067) (lf 1157559257807093828) (lf 16846119067) (lf 16846119067)) (node (lf 1153060609606779068) (lf 1107970178647539732) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 86441664369572614550765582) (lf 8043492070646436053020) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 125908377182341) (lf 8855401035659521736776) (lf 125908377182341) (lf 125908377182341)) (node (lf 1777825) (lf 1125974681820758024) (lf 1777825) (lf 1777825)) (node (lf 3326231) (lf 9002956946363166375958) (lf 3326231) (lf 3326231)))) (node (node (node (lf 106507) (lf 3490125) (lf 1108000964973576242) (lf 106507)) (node (lf 11142112670088899641358) (lf 9297978755151535980574) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16174948497) (lf 1125988426924900364) (lf 16174948497) (lf 16174948497)) (node (lf 16175145137) (lf 693631311784656908) (lf 16175145137) (lf 16175145137))) (node (node (lf 114908697059469) (lf 3244411) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639543) (lf 6641611587432091074604) (lf 8120639543) (lf 8120639543)) (node (lf 122609976631447) (lf 88521021210650) (lf 122609976631447) (lf 122609976631447)) (node (lf 113643749955258445950812216) (lf 7231871352502177021966) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50031738740763) (lf 7822320286348798918672) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228243487) (lf 7896044233139708969014) (lf 4228243487) (lf 4228243487)) (node (lf 14832853149) (lf 1157559260223012968) (lf 14832853149) (lf 14832853149)) (node (lf 1056893) (lf 1044942872669356052) (lf 1056893) (lf 1056893))) (node (node (lf 1319065) (lf 7379508363183486566428) (lf 1319065) (lf 1319065)) (node (lf 7047094345) (lf 9298239993616737894484) (lf 7047094345) (lf 7047094345)) (node (lf 16577798375) (lf 747672308289945608) (lf 16577798375) (lf 16577798375)) (node (lf 3359007) (lf 9076545766473557393434) (lf 3359007) (lf 3359007)))) (node (node (node (lf 95118293082253) (lf 3359067) (lf 1098986069003436100) (lf 95118293082253)) (node (lf 7583703057) (lf 8043708244528061857822) (lf 7583703057) (lf 7583703057)) (node (lf 1089988771796639890) (lf 1044923633766301710) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 1675407238955171892) (lf 882782497342373900) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1243022086335823893) (lf 3539327) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1531963) (lf 7527109346167288709164) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 1157562553523453978) (lf 5973286937) (lf 5973286937)) (node (lf 68727732002875) (lf 9076680867865308987406) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 981886983952629915) (lf 9150296712871999160344) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 466993) (lf 9150666024534118629430) (lf 466993) (lf 466993)) (node (lf 6375989279) (lf 1157562559697469558) (lf 6375989279) (lf 6375989279)) (node (lf 3318163) (lf 1108019656671526932) (lf 3318163) (lf 3318163))) (node (node (lf 161631296618535) (lf 9297996768450533867548) (lf 161631296618535) (lf 161631296618535)) (node (lf 14631420108) (lf 88520216551438) (lf 14631420108) (lf 14631420108)) (node (lf 128108608430249) (lf 9076680864566774104072) (lf 128108608430249) (lf 128108608430249)) (node (lf 3244331) (lf 945840591391571994) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1155205) (lf 3522875) (lf 882796793678037030) (lf 1155205)) (node (lf 128104447402121) (lf 8043537107742221467678) (lf 128104447402121) (lf 128104447402121)) (node (lf 1504253957957607438) (lf 1157552656710696968) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 68726792478797) (lf 639588116256112652) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9961448981879765196810) (lf 3342697) (lf 1108019656671527020) (lf 9961448981879765196810)) (node (lf 11363716799950966136882) (lf 9150368779262130241576) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 121510330785989) (lf 141301337702420) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511223) (lf 9076842996352382992396) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118209782210711) (lf 6862900443329807499280) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548349) (lf 9298276000423524368428) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961242) (lf 134151224066098) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732019261) (lf 1044917583901540372) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 34636696870935) (lf 9372026936926361485336) (lf 34636696870935) (lf 34636696870935)) (node (lf 1613893) (lf 8855419042361449857082) (lf 1613893) (lf 1613893)) (node (lf 106390194915959185433296928) (lf 8559928836122088685576) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3408145) (lf 1044917583901769750) (lf 3408145) (lf 3408145)))) (node (node (node (lf 110512261111941) (lf 3211591) (lf 9076897053841562697766) (lf 110512261111941)) (node (lf 1342130966160048138) (lf 7527082316872943042590) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 7583965257) (lf 88520081686540) (lf 7583965257) (lf 7583965257)) (node (lf 139654084739278) (lf 1107962482066096140) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 44531361898509) (lf 3252619) (lf 44531361898509) (lf 44531361898509)) (node (lf 101717107859607) (lf 9371846801737359360040) (lf 101717107859607) (lf 101717107859607)) (node (lf 65427317907539) (lf 1157540563022135318) (lf 65427317907539) (lf 65427317907539)) (node (lf 9372063017957968363734) (lf 675618012786769934) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 972865490711134344) (lf 9297933711458680799248) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16980091061) (lf 9372026949020989390894) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 1157562556342026308) (lf 6241869901) (lf 6241869901)) (node (lf 14093889002893577470014) (lf 1044926379994693652) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 122606218043535) (lf 9371657643955939688476) (lf 122606218043535) (lf 122606218043535)) (node (lf 1026937276696404100) (lf 9298239987019668127816) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2900074) (lf 675614718144200712) (lf 2900074) (lf 2900074)) (node (lf 3490073) (lf 9076843001849941131286) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1155085) (lf 3195219) (lf 1108013059601662002) (lf 1155085)) (node (lf 12819226791) (lf 7600896314765679738910) (lf 12819226791) (lf 12819226791)) (node (lf 185823237144659) (lf 725162012908371982) (lf 185823237144659) (lf 185823237144659)) (node (lf 16846332147) (lf 693631315676971020) (lf 16846332147) (lf 16846332147))) (node (node (lf 7674566190327676371080) (lf 3391869) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639529) (lf 7379508371979579588652) (lf 8120639529) (lf 8120639529)) (node (lf 999917878962176150) (lf 945844442769276954) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 136905775554777) (lf 9002758783581515202574) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10404369013426366930954) (lf 9372026932528314974224) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12819325103) (lf 9371783759039157452854) (lf 12819325103) (lf 12819325103)) (node (lf 16980353229) (lf 1126027460996972648) (lf 16980353229) (lf 16980353229)) (node (lf 2105597) (lf 1044950569250865172) (lf 2105597) (lf 2105597))) (node (node (lf 15369347241) (lf 6863008536317934354460) (lf 15369347241) (lf 15369347241)) (node (lf 57729259970569) (lf 9298140915524447191126) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 747672312182259720) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 1044919782925025306) (lf 3522847) (lf 3522847)))) (node (node (node (lf 112710479093893) (lf 3318163) (lf 9224471022924181962820) (lf 112710479093893)) (node (lf 16174686383) (lf 7896161313535881281566) (lf 16174686383) (lf 16174686383)) (node (lf 48933972369477) (lf 1098966829294845966) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104664576181) (lf 1098955282677383180) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237015) (lf 7379382255796850196496) (lf 1237015) (lf 1237015)) (node (lf 34638576115739) (lf 7896107278036934131756) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885015) (lf 882796795087323174) (lf 16711885015) (lf 16711885015)) (node (lf 69827243499579) (lf 9002956941965119864846) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 15944730714125) (lf 6862963498122637312024) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564861) (lf 7527172404258653405242) (lf 1564861) (lf 1564861)) (node (lf 17114587355) (lf 5682227753418909384712) (lf 17114587355) (lf 17114587355)) (node (lf 3449251) (lf 693636809342795798) (lf 3449251) (lf 3449251))) (node (node (lf 127005875314855) (lf 7822338307344378200092) (lf 127005875314855) (lf 127005875314855)) (node (lf 1786062) (lf 17247862817) (lf 1786062) (lf 1786062)) (node (lf 136904835899561) (lf 9002956938666584981512) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375405) (lf 9003056027753991962650) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 22541666230281) (lf 3440961) (lf 8560235097389424853030) (lf 22541666230281)) (node (lf 15637881001) (lf 7527046288075924013086) (lf 15637881001) (lf 15637881001)) (node (lf 1827023) (lf 1125988426656464904) (lf 1827023) (lf 1827023)) (node (lf 68726792233005) (lf 639588120148426764) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 96217938927759) (lf 3285391) (lf 96217938927759) (lf 96217938927759)) (node (lf 134153036562613) (lf 8855256902879259574312) (lf 134153036562613) (lf 134153036562613)) (node (lf 9003002018649834406084) (lf 134151224066068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1684415537923153974) (lf 9224479999337111142412) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 963870386419859607) (lf 8043492064049366286352) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107771) (lf 9150404811357684154414) (lf 8389107771) (lf 8389107771)) (node (lf 16846135515) (lf 141304022384690) (lf 16846135515) (lf 16846135515)) (node (lf 114852675792889672658288700) (lf 1125982378402168852) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 52231030431771) (lf 6420178592157042720796) (lf 52231030431771) (lf 52231030431771)) (node (lf 178126521434181) (lf 9150666026733141884986) (lf 178126521434181) (lf 178126521434181)) (node (lf 2105567) (lf 675614712372822024) (lf 2105567) (lf 2105567)) (node (lf 3522833) (lf 7748515298953851863062) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110512261243017) (lf 3342663) (lf 1044942872669356082) (lf 110512261243017)) (node (lf 7315267629) (lf 8855247890182446678046) (lf 7315267629) (lf 7315267629)) (node (lf 14027448521) (lf 1157540562351046668) (lf 14027448521) (lf 14027448521)) (node (lf 139653413453998) (lf 7231799293808627335180) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 44533509398537) (lf 3408249) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802505322663) (lf 9150548923247225389096) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003799) (lf 1098966829831716886) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372063017957162926262) (lf 6125012664882062114830) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1269787) (lf 7896026197850478526480) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 7822257255745224917044) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 141301337915474) (lf 8389369941) (lf 8389369941)) (node (lf 17114816759) (lf 107756703334420) (lf 17114816759) (lf 17114816759))) (node (node (lf 8191210140627843072142) (lf 6420241642551826022428) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 179226167328840) (lf 9372081006510169096264) (lf 179226167328840) (lf 179226167328840)) (node (lf 16242229476) (lf 693629112761401352) (lf 16242229476) (lf 16242229476)) (node (lf 3277083) (lf 9076897045045469675542) (lf 3277083) (lf 3277083)))) (node (node (node (lf 42334217707533) (lf 3342675) (lf 945863681135755332) (lf 42334217707533)) (node (lf 3288719405) (lf 8855274911780210950174) (lf 3288719405) (lf 3288719405)) (node (lf 118211795902611) (lf 747686058359308302) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315731) (lf 747674507313201164) (lf 16846315731) (lf 16846315731))) (node (node (lf 10403111059) (lf 3506557) (lf 10403111059) (lf 10403111059)) (node (lf 12416639129) (lf 7896017206044386557996) (lf 12416639129) (lf 12416639129)) (node (lf 5973401685) (lf 88521021685786) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812360920) (lf 945833992576712718) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 120407194837147) (lf 7379400274593406222360) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819226783) (lf 9371846809433940754486) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 141303753916524) (lf 6376087639) (lf 6376087639)) (node (lf 3187075) (lf 1126015363751493652) (lf 3187075) (lf 3187075))) (node (node (lf 15369347205) (lf 9371765730346996776988) (lf 15369347205) (lf 15369347205)) (node (lf 128107668906181) (lf 9298276023513268551766) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 882780298319118344) (lf 62129453998121) (lf 62129453998121)) (node (lf 3309863) (lf 1125984577425653786) (lf 3309863) (lf 3309863)))) (node (node (node (lf 918820095555379332) (lf 3473761) (lf 9076843034835289964626) (lf 918820095555379332)) (node (lf 11879653521) (lf 9150566932148176764958) (lf 11879653521) (lf 11879653521)) (node (lf 46734814781461) (lf 1157562552718147598) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905641074869) (lf 8560172032700990390284) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 47832447049751) (lf 6715317483540607893520) (lf 47832447049751) (lf 47832447049751)) (node (lf 67624193450011) (lf 7896125292435443646508) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368537) (lf 141298385125414) (lf 14564368537) (lf 14564368537)) (node (lf 140204713140467) (lf 9003056021156922195982) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 51129237069837) (lf 7822230218754297856024) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105535) (lf 9298059835337991585850) (lf 2105535) (lf 2105535)) (node (lf 14967038111) (lf 7748263089678137262088) (lf 14967038111) (lf 14967038111)) (node (lf 3383707) (lf 9002704744784033169430) (lf 3383707) (lf 3383707))) (node (node (lf 126456052433063) (lf 7896161312436369653788) (lf 126456052433063) (lf 126456052433063)) (node (lf 59928551661581) (lf 1157503178686709768) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789159081) (lf 9076842994153359736840) (lf 132506789159081) (lf 132506789159081)) (node (lf 3359023) (lf 1107970178648211482) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1188989885655154697) (lf 3547567) (lf 9224317884044176670758) (lf 1188989885655154697)) (node (lf 3154485259) (lf 6641611579735509680158) (lf 3154485259) (lf 3154485259)) (node (lf 1712209) (lf 88520081440780) (lf 1712209) (lf 1712209)) (node (lf 17114734823) (lf 693631310173995020) (lf 17114734823) (lf 17114734823))) (node (node (lf 95668115996815) (lf 3482023) (lf 95668115996815) (lf 95668115996815)) (node (lf 65424767508503) (lf 8043618178033072422952) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653364932) (lf 141304022384660) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775538391) (lf 882783596853755918) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 31337759301653) (lf 6641602564839673528336) (lf 31337759301653) (lf 31337759301653)) (node (lf 8389107757) (lf 9297996778346138517550) (lf 8389107757) (lf 8389107757)) (node (lf 14967070875) (lf 1157552660737228868) (lf 14967070875) (lf 14967070875)) (node (lf 139105067245757) (lf 945840589646282772) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 86440483642843358226989070) (lf 7526983236581629083676) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 112713432342661) (lf 9371864833728054919240) (lf 112713432342661) (lf 112713432342661)) (node (lf 2105565) (lf 945830694041583624) (lf 2105565) (lf 2105565)) (node (lf 3293461) (lf 9076680872263355498518) (lf 3293461) (lf 3293461)))) (node (node (node (lf 900812294652502148) (lf 3490121) (lf 1126007667169984562) (lf 900812294652502148)) (node (lf 12684992653) (lf 7600878300367170224158) (lf 12684992653) (lf 12684992653)) (node (lf 16174948557) (lf 141296640294924) (lf 16174948557) (lf 16174948557)) (node (lf 13577380161132188991536) (lf 9002686724887965515788) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 82209907429036952849072136) (lf 3506553) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1107989974287311014) (lf 9372026945722454507560) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 7986667543) (lf 1125988427595989014) (lf 7986667543) (lf 7986667543)) (node (lf 66528440393817) (lf 693632415188598798) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 50029725442059) (lf 8043618164838932889616) (lf 50029725442059) (lf 50029725442059)) (node (lf 8523341883) (lf 9371864822732938641460) (lf 8523341883) (lf 8523341883)) (node (lf 8389369885) (lf 1157560358258262098) (lf 8389369885) (lf 8389369885)) (node (lf 17114587327) (lf 134148203626516) (lf 17114587327) (lf 17114587327))) (node (node (lf 270361) (lf 6862972507520915324956) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 9372062994310682837068) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 693629116653715464) (lf 16443547845) (lf 16443547845)) (node (lf 3440925) (lf 7748380193164053757978) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9887797121270329483274) (lf 3359063) (lf 1044942872938086468) (lf 9887797121270329483274)) (node (lf 3288702993) (lf 8043681222930297585694) (lf 3288702993) (lf 3288702993)) (node (lf 120410953375891) (lf 882794047180668942) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528305913909) (lf 747674511205515276) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29139004497941) (lf 3408255) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 9371756731943835041836) (lf 16711622837) (lf 16711622837)) (node (lf 5973385289) (lf 1107974029354909722) (lf 5973385289) (lf 5973385289)) (node (lf 2056315) (lf 7748515294555805351950) (lf 2056315) (lf 2056315))) (node (node (lf 120409073901723) (lf 7379409281792660979736) (lf 120409073901723) (lf 120409073901723)) (node (lf 516153) (lf 9150548930943806783542) (lf 516153) (lf 516153)) (node (lf 6376054863) (lf 1157560360539963508) (lf 6376054863) (lf 6376054863)) (node (lf 3252619) (lf 1126027458379579412) (lf 3252619) (lf 3252619))) (node (node (lf 125356406571140) (lf 7896044218846057807900) (lf 125356406571140) (lf 125356406571140)) (node (lf 972891882211803272) (lf 9298276037806919712880) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1621361843598065704) (lf 1107960283043086344) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3506473) (lf 9002893898167406329882) (lf 3506473) (lf 3506473)))) (node (node (node (lf 7527046286980976582788) (lf 3162467) (lf 1126015363751706706) (lf 7527046286980976582788)) (node (lf 1378133375436881971) (lf 9298239963929923944478) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 64327672045589) (lf 84671052595220) (lf 64327672045589) (lf 64327672045589)) (node (lf 9298276040563618513108) (lf 9224254819355742208012) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 87421443301523) (lf 7895909104260166680592) (lf 87421443301523) (lf 87421443301523)) (node (lf 8254873627) (lf 8043744281021662281772) (lf 8254873627) (lf 8254873627)) (node (lf 9150562459341049888920) (lf 1157562554328760358) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1144052860663513306) (lf 9076897040647423164430) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 85837127663781805736280084) (lf 7822320290746845429784) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 2105533) (lf 9371864826031473524794) (lf 2105533) (lf 2105533)) (node (lf 778333) (lf 9076428662987640897544) (lf 778333) (lf 778333)) (node (lf 3326217) (lf 7748380190965030502422) (lf 3326217) (lf 3326217))) (node (node (lf 57727112241161) (lf 8855419025868775440412) (lf 57727112241161) (lf 57727112241161)) (node (lf 14027432133) (lf 725164211529007112) (lf 14027432133) (lf 14027432133)) (node (lf 8855486620552901755048) (lf 1125974681821478920) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3227955) (lf 882796790993535014) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 9463472261) (lf 3424565) (lf 1125991174495420454) (lf 9463472261)) (node (lf 12416524455) (lf 9372080982320913285148) (lf 12416524455) (lf 12416524455)) (node (lf 114912724033677) (lf 945844441561317384) (lf 114912724033677) (lf 114912724033677)) (node (lf 893035) (lf 5534662810227242549260) (lf 893035) (lf 893035))) (node (node (lf 43432789811215) (lf 3342691) (lf 1108013059601694824) (lf 43432789811215)) (node (lf 31339638579221) (lf 7895981175048344272936) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400518164) (lf 107762944606228) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298276040562678857908) (lf 9224317869750525509644) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 118209782161559) (lf 6346391609265000529936) (lf 118209782161559) (lf 118209782161559)) (node (lf 1126004373065261210) (lf 8855419034664868462636) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 67626341195803) (lf 141302814277682) (lf 67626341195803) (lf 67626341195803)) (node (lf 2072701) (lf 82466727706644) (lf 2072701) (lf 2072701))) (node (node (lf 990895282853224588) (lf 7896134288639582126104) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105521) (lf 9150548933142830039098) (lf 2105521) (lf 2105521)) (node (lf 761937) (lf 639585917232857096) (lf 761937) (lf 761937)) (node (lf 3244303) (lf 9224119716864478986262) (lf 3244303) (lf 3244303)))) (node (node (node (lf 110510650499205) (lf 3293509) (lf 1098969576329019430) (lf 110510650499205)) (node (lf 7181131787) (lf 9297942726354516951070) (lf 7181131787) (lf 7181131787)) (node (lf 5436448841) (lf 725164211797442572) (lf 5436448841) (lf 5436448841)) (node (lf 17114652847) (lf 1044912086343385100) (lf 17114652847) (lf 17114652847))) (node (node (lf 1187857) (lf 3309941) (lf 1187857) (lf 1187857)) (node (lf 65424633258007) (lf 7896107275837910876200) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973401623) (lf 141297310908438) (lf 5973401623) (lf 5973401623)) (node (lf 135805995245751) (lf 1107963581577723918) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 84628054252200188107194376) (lf 8043555114444149587984) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091067) (lf 9150548926545760272430) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956933029675162) (lf 1107993271278157892) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609204125884) (lf 1125984577425457172) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 87421577519247) (lf 8855148809891132719132) (lf 87421577519247) (lf 87421577519247)) (node (lf 1026937276964864197) (lf 9150548940839411433544) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 2105553) (lf 5682272789415183171592) (lf 2105553) (lf 2105553)) (node (lf 3408153) (lf 9224317875248083648534) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1812062219) (lf 3539277) (lf 1126015363751493682) (lf 1812062219)) (node (lf 97318524477583) (lf 9371765731446508404766) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 1157562552583929868) (lf 1728595) (lf 1728595)) (node (lf 16174948529) (lf 7231817308207136849932) (lf 16174948529) (lf 16174948529))) (node (node (lf 114908697059465) (lf 3277179) (lf 114908697059465) (lf 114908697059465)) (node (lf 3825639449) (lf 7600842279266732589100) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164759) (lf 141297579343898) (lf 135804116164759) (lf 135804116164759)) (node (lf 113643749955258445145505848) (lf 7748380186566983991310) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 50031738707979) (lf 9371864802941729341456) (lf 50031738707979) (lf 50031738707979)) (node (lf 8523341871) (lf 8043618185729653817398) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 1108013059601661985) (lf 14832804045) (lf 14832804045)) (node (lf 1056889) (lf 107759387836436) (lf 1056889) (lf 1056889))) (node (node (lf 1319057) (lf 7822230220953321111580) (lf 1319057) (lf 1319057)) (node (lf 7047159881) (lf 9372026969911710318676) (lf 7047159881) (lf 7047159881)) (node (lf 15638257831) (lf 7231871349203642138632) (lf 15638257831) (lf 15638257831)) (node (lf 3408159) (lf 9224119719063502241818) (lf 3408159) (lf 3408159)))) (node (node (node (lf 112710479126669) (lf 3391835) (lf 1107993268392394820) (lf 112710479126669)) (node (lf 11879702701) (lf 8855364983772758523934) (lf 11879702701) (lf 11879702701)) (node (lf 1089990970819895442) (lf 1157552657113350158) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 139104933028083) (lf 945832893065084940) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1243039678521868309) (lf 5756068777307456864272) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 4094124083) (lf 7896044227642150830124) (lf 4094124083) (lf 4094124083)) (node (lf 8120901657) (lf 141298384650278) (lf 8120901657) (lf 8120901657)) (node (lf 68727731871803) (lf 9224254820455253835790) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 981886983818403986) (lf 9297870665461944008728) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1056825) (lf 9372026953419035902006) (lf 1056825) (lf 1056825)) (node (lf 8523603999) (lf 5239505895649074839560) (lf 8523603999) (lf 8523603999)) (node (lf 3326211) (lf 1126034055449444372) (lf 3326211) (lf 3326211))) (node (node (lf 161631833489447) (lf 9371783744745506291740) (lf 161631833489447) (lf 161631833489447)) (node (lf 14631420108) (lf 10805583892) (lf 14631420108) (lf 14631420108)) (node (lf 136905372803301) (lf 9224254817156718952456) (lf 136905372803301) (lf 136905372803301)) (node (lf 3260715) (lf 9002956948562189631514) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 13221601413) (lf 3350935) (lf 9002893904764476096550) (lf 13221601413)) (node (lf 11879653513) (lf 6420241643651337650206) (lf 11879653513) (lf 11879653513)) (node (lf 1712335) (lf 141296371859464) (lf 1712335) (lf 1712335)) (node (lf 68727060930637) (lf 7231763265011608305676) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9961593097067841052682) (lf 3178861) (lf 1126034055449444460) (lf 9961593097067841052682)) (node (lf 11363716799950966136852) (lf 6863008542915004121128) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 134704470319301) (lf 141302814277652) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440148023) (lf 1098955282677858316) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 819742003801809042) (lf 7379409277394614468624) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4094124085) (lf 9372080991117006307372) (lf 4094124085) (lf 4094124085)) (node (lf 12765696389844770185242) (lf 141303619682354) (lf 12765696389844770185242) (lf 12765696389844770185242)) (node (lf 68727329366109) (lf 82470620020756) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 52228882915351) (lf 9372080980121890029592) (lf 52228882915351) (lf 52228882915351)) (node (lf 46734412161093) (lf 9150566947541339553850) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827037) (lf 639585921125171208) (lf 1827037) (lf 1827037)) (node (lf 3440913) (lf 82470620250134) (lf 3440913) (lf 3440913)))) (node (node (node (lf 92919001391241) (lf 3227975) (lf 9224471006431507546150) (lf 92919001391241)) (node (lf 1342130966965354506) (lf 7600869293167915466782) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 5436416017) (lf 882794047046451212) (lf 5436416017) (lf 5436416017)) (node (lf 139654084739246) (lf 1125976880844013580) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 26939175854089) (lf 3277175) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802102669479) (lf 9371864816135868874792) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232641470487) (lf 1157552657650221078) (lf 52232641470487) (lf 52232641470487)) (node (lf 9372063017957968363702) (lf 7231799294908138962958) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 972878685320454294) (lf 7822230214356251344912) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12684992669) (lf 9372062977818008420398) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 1044950573076250706) (lf 8389369947) (lf 8389369947)) (node (lf 115457138711704186634616894) (lf 91266713174036) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7010483411371519295630) (lf 6862945485923151052828) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1026937276964839556) (lf 9372026963314640552008) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1892581) (lf 9076473698983914684424) (lf 1892581) (lf 1892581)) (node (lf 3522841) (lf 9224416954439885979670) (lf 3522841) (lf 3522841)))) (node (node (node (lf 15944059559947) (lf 3227987) (lf 135247849947186) (lf 15944059559947)) (node (lf 11745419407) (lf 7822257243650597011486) (lf 11745419407) (lf 11745419407)) (node (lf 185823505580115) (lf 1157507577135939598) (lf 185823505580115) (lf 185823505580115)) (node (lf 16443662547) (lf 9002704739286475030540) (lf 16443662547) (lf 16443662547))) (node (node (lf 7674638256168252850316) (lf 3416479) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 8120639513) (lf 7527082324569524437036) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571222) (lf 1157540563290570778) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775456473) (lf 9076545759876487626766) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10404369013426501148682) (lf 9372080975723843518480) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819292335) (lf 7896107283534492270646) (lf 12819292335) (lf 12819292335)) (node (lf 14832738461) (lf 1157562558757945448) (lf 14832738461) (lf 14832738461)) (node (lf 2105593) (lf 115455969345556) (lf 2105593) (lf 2105593))) (node (node (lf 12148088965) (lf 7379517370382741323804) (lf 12148088965) (lf 12148088965)) (node (lf 99135754527527676485861384) (lf 9371927891819419615318) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 9002758780282980319240) (lf 1908841) (lf 1908841)) (node (lf 3162407) (lf 84669643505690) (lf 3162407) (lf 3162407)))) (node (node (node (lf 112711552835717) (lf 3375457) (lf 9224480030123436720196) (lf 112711552835717)) (node (lf 11879686313) (lf 8043735266125826129950) (lf 11879686313) (lf 11879686313)) (node (lf 64327403610195) (lf 1107974028549603342) (lf 64327403610195) (lf 64327403610195)) (node (lf 134706483601589) (lf 1107962482066341900) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 30238650343447) (lf 7895891089861657165840) (lf 30238650343447) (lf 30238650343447)) (node (lf 67624193450035) (lf 8043681230626878980140) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564384921) (lf 945847192018108454) (lf 14564384921) (lf 14564384921)) (node (lf 13946306041455445884986) (lf 9076743918260092289038) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 33537051025429) (lf 7822194189957278826520) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564857) (lf 8043681238323460374586) (lf 1564857) (lf 1564857)) (node (lf 14967070879) (lf 6124949611188743929864) (lf 14967070879) (lf 14967070879)) (node (lf 3482023) (lf 7231817313704694988822) (lf 3482023) (lf 3482023))) (node (node (lf 127005875364007) (lf 8043699236229295472668) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 137449759055994) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 9076743914961557405704) (lf 128108474212521) (lf 128108474212521)) (node (lf 3391789) (lf 9076843004048964386842) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 40133852274697) (lf 3473729) (lf 945847188461338662) (lf 40133852274697)) (node (lf 15637749897) (lf 7600833264370896437278) (lf 15637749897) (lf 15637749897)) (node (lf 14966972559) (lf 1157562552315494408) (lf 14966972559) (lf 14966972559)) (node (lf 13429788193594314408012) (lf 9002650696090946486284) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 113810124972175) (lf 3408241) (lf 113810124972175) (lf 113810124972175)) (node (lf 1499191) (lf 9150404808059149271080) (lf 1499191) (lf 1499191)) (node (lf 990910679573217476) (lf 141303619682324) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1684412239320891446) (lf 693632409685622798) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 963870386419851410) (lf 8855148803294062952464) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094074909) (lf 7527109347266800336942) (lf 4094074909) (lf 4094074909)) (node (lf 14967070931) (lf 945863684692525124) (lf 14967070931) (lf 14967070931)) (node (lf 114852675792889672121417788) (lf 747682203089190932) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 34636696838159) (lf 6641539521041959993372) (lf 34636696838159) (lf 34636696838159)) (node (lf 178126521466949) (lf 9372026955618059157562) (lf 178126521466949) (lf 178126521466949)) (node (lf 1826977) (lf 693629111150739464) (lf 1826977) (lf 1826977)) (node (lf 3178773) (lf 8560172038198548529174) (lf 3178773) (lf 3178773)))) (node (node (node (lf 756688309946753156) (lf 3375433) (lf 107759387836466) (lf 756688309946753156)) (node (lf 7315234829) (lf 9150395795362336374814) (lf 7315234829) (lf 7315234829)) (node (lf 16174948559) (lf 1044923633632083980) (lf 16174948559) (lf 16174948559)) (node (lf 1974385) (lf 7748308127873434304524) (lf 1974385) (lf 1974385))) (node (node (lf 82208726765350394861289480) (lf 3424633) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 135802505322647) (lf 9150566937645734903848) (lf 135802505322647) (lf 135802505322647)) (node (lf 7986733143) (lf 1157559254720086038) (lf 7986733143) (lf 7986733143)) (node (lf 9372058511608756486326) (lf 693632411296284686) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 32437673631771) (lf 9371765723749927010320) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341815) (lf 7896044232040197341236) (lf 4228341815) (lf 4228341815)) (node (lf 6241820701) (lf 1098993768604794962) (lf 6241820701) (lf 6241820701)) (node (lf 17114816735) (lf 115454224252948) (lf 17114816735) (lf 17114816735))) (node (node (lf 1318945) (lf 6641602571436743295004) (lf 1318945) (lf 1318945)) (node (lf 21878128712) (lf 9371900864724097204300) (lf 21878128712) (lf 21878128712)) (node (lf 16443580645) (lf 7231817306008113594376) (lf 16443580645) (lf 16443580645)) (node (lf 3293467) (lf 9224480004834669281302) (lf 3293467) (lf 3293467)))) (node (node (node (lf 42334217805837) (lf 3391829) (lf 9002956971651933814852) (lf 42334217805837)) (node (lf 3288719401) (lf 9150422816960100646942) (lf 3288719401) (lf 3288719401)) (node (lf 120410819158163) (lf 1157516373229092878) (lf 120410819158163) (lf 120410819158163)) (node (lf 2007157) (lf 7231871351402665394188) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 3539325) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 8043591158634331406380) (lf 16711622839) (lf 16711622839)) (node (lf 5973401673) (lf 141297579819034) (lf 5973401673) (lf 5973401673)) (node (lf 9445854497302812229816) (lf 1044913185855258638) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 102814874558611) (lf 7895909108658213191704) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325167) (lf 9371864823832450269238) (lf 17114325167) (lf 17114325167)) (node (lf 6376087631) (lf 137449758998636) (lf 6376087631) (lf 6376087631)) (node (lf 3195139) (lf 127550597431316) (lf 3195139) (lf 3195139))) (node (node (lf 125356406571176) (lf 7379535384781250838556) (lf 125356406571176) (lf 125356406571176)) (node (lf 119310502109321) (lf 9372081014206750490710) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500509225) (lf 945830694041829384) (lf 66527500509225) (lf 66527500509225)) (node (lf 3326247) (lf 7748515301152875118618) (lf 3326247) (lf 3326247)))) (node (node (node (lf 918828891648401540) (lf 3490145) (lf 9224416987425234813010) (lf 918828891648401540)) (node (lf 16174686377) (lf 9298140884738121613342) (lf 16174686377) (lf 16174686377)) (node (lf 64327135158293) (lf 88520752545812) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664461525) (lf 882782500026875916) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1252047977422454807) (lf 6862891436130552741904) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 3959840795) (lf 9371864818334892130348) (lf 3959840795) (lf 3959840795)) (node (lf 16711885001) (lf 1157559255793827878) (lf 16711885001) (lf 16711885001)) (node (lf 140204713140443) (lf 9076842997451894620174) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 33537050976269) (lf 7379517368183718068248) (lf 33537050976269) (lf 33537050976269)) (node (lf 1548473) (lf 9371846811632964010042) (lf 1548473) (lf 1548473)) (node (lf 17114587343) (lf 8559919828922833928200) (lf 17114587343) (lf 17114587343)) (node (lf 3178761) (lf 9076491721079005593622) (lf 3178761) (lf 3178761))) (node (node (lf 1384489) (lf 8043735265026314502172) (lf 1384489) (lf 1384489)) (node (lf 12249052440094493409292) (lf 74775447896072) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 136904835670185) (lf 9224416946743304585224) (lf 136904835670185) (lf 136904835670185)) (node (lf 3506479) (lf 1125984577426128922) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1188989886728896521) (lf 3178821) (lf 1044926380263669798) (lf 1188989886728896521)) (node (lf 3959791627) (lf 6862972508620426952734) (lf 3959791627) (lf 3959791627)) (node (lf 5436465229) (lf 76974471151628) (lf 5436465229) (lf 5436465229)) (node (lf 17114734799) (lf 747674506507747340) (lf 17114734799) (lf 17114734799))) (node (node (lf 113260302041231) (lf 3506545) (lf 113260302041231) (lf 113260302041231)) (node (lf 34638307680295) (lf 8855274917277769089064) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098999269854716100) (lf 725164212468531222) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 140204444672215) (lf 945833992576466958) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 48932092846101) (lf 6862963493724590800912) (lf 48932092846101) (lf 48932092846101)) (node (lf 8389107741) (lf 9371783754641110941742) (lf 8389107741) (lf 8389107741)) (node (lf 16846119123) (lf 107762944933956) (lf 16846119123) (lf 16846119123)) (node (lf 139105067049149) (lf 1044919782924828692) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 86441664234464075638292494) (lf 7600770212876601507868) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 117111478853765) (lf 8855392028460266979400) (lf 117111478853765) (lf 117111478853765)) (node (lf 1810593) (lf 1044909887320129544) (lf 1810593) (lf 1810593)) (node (lf 3326229) (lf 9224254824853300346902) (lf 3326229) (lf 3326229)))) (node (node (node (lf 900812294652559497) (lf 3539273) (lf 1044950569250865202) (lf 900812294652559497)) (node (lf 103365905588364) (lf 7896026205547059920926) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027432081) (lf 1098966829160628236) (lf 14027432081) (lf 14027432081)) (node (lf 13577380161132188794928) (lf 9076473701182937939980) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 82209907429036952849055752) (lf 3539321) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1107989974287310998) (lf 9298275998224501112872) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 103367511432038939215151126) (lf 1157562553255018518) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440393785) (lf 9076491716680959082510) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 50031738724379) (lf 9150422809263519252496) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228309039) (lf 9372026952319524274228) (lf 4228309039) (lf 4228309039)) (node (lf 14832853205) (lf 1126015366369067090) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099733975230) (lf 135247849472020) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 270353) (lf 7379481341585722294300) (lf 270353) (lf 270353)) (node (lf 5436416069) (lf 9372081008709192351820) (lf 5436416069) (lf 5436416069)) (node (lf 2007269) (lf 9002704737087451774984) (lf 2007269) (lf 2007269)) (node (lf 3473693) (lf 8560036932408750424090) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9887797121271134789642) (lf 3424599) (lf 9003056050843736145988) (lf 9887797121271134789642)) (node (lf 7583703085) (lf 8043699237328807100446) (lf 7583703085) (lf 7583703085)) (node (lf 133605361344659) (lf 1157532865903755278) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727329169461) (lf 9002758782482003574796) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46731190542357) (lf 3441023) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416524441) (lf 7896026213243641315372) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 1107970179386490906) (lf 8120901717) (lf 8120901717)) (node (lf 69827377979499) (lf 8560172033800502018062) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 120409073868947) (lf 7895918115857467949080) (lf 120409073868947) (lf 120409073868947)) (node (lf 516145) (lf 9298122883533751631926) (lf 516145) (lf 516145)) (node (lf 8523604055) (lf 1126034058066739316) (lf 8523604055) (lf 8523604055)) (node (lf 3260675) (lf 134148204101652) (lf 3260675) (lf 3260675))) (node (node (lf 1368103) (lf 8043618171436002656284) (lf 1368103) (lf 1368103)) (node (lf 1044953874766045320) (lf 9372063014101892137072) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 136905372803303) (lf 1125974681821003784) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522857) (lf 9076680874462378754074) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1171471) (lf 3195235) (lf 9076897078030818508882) (lf 1171471)) (node (lf 168228903354419) (lf 9372026940224896368670) (lf 168228903354419) (lf 168228903354419)) (node (lf 64327135043605) (lf 141297579147284) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513076) (lf 8560235083095773691916) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 100615582834835) (lf 8043483056850111528976) (lf 100615582834835) (lf 100615582834835)) (node (lf 94905178124558541550665754) (lf 8855401020266358947884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 107762944606258) (lf 1794139) (lf 1794139)) (node (lf 1144052860663513274) (lf 9224470993237368012814) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 85837127663781805736280076) (lf 7896107267041817853976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515697) (lf 8043708259921224646714) (lf 1515697) (lf 1515697)) (node (lf 778329) (lf 9224002615577585745928) (lf 778329) (lf 778329)) (node (lf 3178765) (lf 8560036930209727168534) (lf 3178765) (lf 3178765))) (node (node (lf 57727649128457) (lf 9150566931048665137180) (lf 57727649128457) (lf 57727649128457)) (node (lf 14027432077) (lf 1157516372826439688) (lf 14027432077) (lf 14027432077)) (node (lf 9150634525732254580904) (lf 9076897037348888281096) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3277107) (lf 945847186716246054) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p35451 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b248dac657093d18f63a5875116ce1d0431e51b384c6099454c8033126d46c62d18389070604ca8d7c74b0ea22d9c3a68b6b07322d5c3078c0f07b2350a8d6c1350e961d3c5b4875116ce1d345b587410b4e168c2ce838906fa127c0c1865713aa1b248d1816d116e1844307876d15c22d5c3c7840900d224dc8d5c265235310c405f51a78732125a8d2c9d500e2061a880c74b0e9e2da43a68b6b0b46167432b86592201468e18f853d0d921c648d0c8b5233f233c466519da33224dc00a919b826625e28ccc5a707120e1c03480d2904f21b441350cf83922cca66dc74d0e962dac3a78b6916b2196466d90cea32f1dcc3d75195a26222d28c9c393232316b440f88c110f9433e3a5837d0b3a0e240c389d5192e433c0024cdb98821d2c8c78cdb13a9463e2ce838906fa061a66dccdb0e96168c1c4838306fa035414a812f192e2ccc06e897899b7336c0b68c96a19f1d2c2d183890706433c0048b590266037c4bc518d86fa0dd43e88304a31711443afc00110a222543af51898b9218b28c3c1a702c520b62d385a3001e001c1f04753800200843bb87528f9f1f3c3bbc8c10eed1f5e3eb882d0771461606c8004a3071d2c2bb85aaa30314c42aa913aa2ff1d1c26c85550b1945f61b586c722a620528b3c43b22cd44ee89d8180a2f71d2c317517986ea16540d9517782ae00128bac1c3030545ce3a1852b0dda45be2c6916f0e5d45c62c6913522df2364437516d8656070c0ac81828697070c192834b071545ae32685b4a2d3099c11f516787320f728b2c4f10931458e21a856b22ba16ac1f184f1075d19263a884410c91458632882bea2bf1d44324515d8a7e15041d7515b90260daa84dc5ad213608b28a6d14d06d51ad632586ae8d631ac42d986b4a2b31944356515789b244ea8aac77310f543760f582ba8f4343743d051538eda22da89dc58d0f76233c438417ba27605ea8a8c1c30a9e01c40c24877919e215a422c77110ee16323f9c5390c2a08e41fd87f310f221128a7c36b226a453640888d991b623628a5c8c30f41452627b86d88f6722b43d951478b720eb28a2c5f70db5450e1cc8494a283071409885a3071544fe0c0828f0f7a201e45c8806a27b19442da412b838a04aa0d7c1c1035d44ee3e0836b0ee2206289cc8950fcd04c60e281308fa717242da47878fa612be4568786894b12bc252858ca26f1cd42e486b68e671d0c2b18732a26b1d0c39951338e8a14f41b58181102644c646787baa25f1d24320836b1136227440b512d8b1a219446d886ea25716fc2da485d91b62172894c7e1111f23044475127a1ce079243fc87f0b591e8e44a87a2a24b16742ca838906ea056c29380d70361448e2d3859d000a002c550c00708112a7e2d38389070e01a40674a9b8ea21d3c5508a9b0ba22a7a890c86d10651da63eb84510ed2215288fc049048608c288ac00d000944263a8874f22291fae3b487eaa1f31d8c3f450e58ed21f5a86bc7d7077620b63b488348fa3077c3a8874f0e9a1d2c3e886510b921bf437f90d70c5a1ab435784ff05ca102c250829721ca0a0c3fd87598eb220b41dd50e5a222340a3e8c74d0e960df41ba87d10b6243923d8c18b029e024c3d8878591861e123e8c3750ea21d343a5837d0fa243e286ad0d503d11f461ba874d0e960df43e89108a2171d443a785f90bf60ef40fb83b71a730794419886d0fa91f46205910b03be0dd41c182bd0ea21d3c28f841907c61f446708c71008e1d5c3ac882d076e0ef469c8d4b223b170c2fc4d39877a0f041e58d291826002c1d547d18ea21d343a582a50fa21d643fd828304fe0b9437f85b30c9a18bc12081e90faa1d9441983bb096234e41458c8c8fa31d443a787d1105a079c1dd83b703ee12c41de8b650c0634c288dc7ff0ec244663af8000a22f002c0024b658ea21d3c2ea85d716c944562ea85d717a1442e3a6874b06fa0dd48858d030caa4392885cd11222e442c27f9114a22f1d443a6874b06fa0dd487cd0f90c5944562059113896244461dd910f88a2443641688c31099442e3a6874b06fa0dd4884c3010e01441e1cb9105903e1d54881c7530001440624c8b58a1ff003c20183aea1fb42e442550af808642ba87dc38306fa0a523cbc8c10f2d43e62d990e4829b010c0b6814ca1ef0a9487ac4b121c543ce32d865921e30a04870844ea1df21b442950eba1d616b2876c5ad089e43ae44190e9912a2142873c5ad0fa2230c43f50e586021bfa871c45105064386429886d1001437e6ae84731a51437646187faa1b70a94860c5ad21820a0a86cc00f0009435e3a7874b07060dd435686af098e0aea86ac7d10eb21fec14150d381c2325a868c5af0ea21d3c2d385a307ba180a867c5a30b3a004424f50cd82da03aa865c27f0ff61d643e881e6a1930a8c65d50c7854a0a0a862c8830b591dfe460877ea1870a2c2d682812183220c85fc8950ffd42f611990bba13a08ba597c691165d1d6e3ad8000a173230440f50b785ee0a0a85ac0c1014142ce0f490a7a14e1f42858c5ad110a1d8e3b28763000142be0b6805ea15b012c11850ab877642a641690a78eb21d5e3ab8000a14b21fc851c8c3105942862d6909b04611f9645687e48ebb1d7484fc8810b5942762d6909b8fca22b444050998fc6425e46187d0a12b10b413185d50c81424e2d385a307b5) (ReplayFast.packedGroup 6 0xb3c3a88b6702ae2d542e884e3085a169c2ce8409071a07241e78a99107e098c101916d8ee61f7a31ec74b0e9e2da48688979059e14e43a88b6702ae2d542e884e3085a1d345b587410b4e16746a886c90c1e22ec5ab876f107644041e7863d071a1022880c74b21a225e40ab8b550026005c8cc8936a1a314e41fd85a30b3a0e241c1849f093204bc867c01116c7035c0024a47842e076229cc74b0ea22d9c3a78b6902ae2d542e884e3085a1d345b587410b4616741c483830cae291c2db85f90b6619fc8678ae104be184418e8643112e22643b5876d119a22dc38c86c90a7a14bc29c82cf13aa2d8c5ab897922da448c09950cf948e16dc3a7874d0ea2055c2fc85b30cfe2d660e486028c7b01343a5875116ce1d3c5b4815716aa1744271842d0e820b3c36488b70eda18f40de878f13aa019449b8265017d18f6026874b0ea22d9c3a78b6902ae2d542e884e30e9a2dac3a091a30c7a183c49b806916ad291e32b874b0ea22d9c3a78b6902ae2d542e884e30e9a2dac2d3859d1a8618443078ae116ae291c204804d00d201c449b89d5219e18f2523c74b0ea22d9c3a68b6b0e9e2da40ab8b550ba2350c3078b5708061d2c3a88b670e9e2da40ab8b550ba21d345b58d430c222b841c3837d047d0fee3a5875116ce1d3c5b4815716aa17443a68b6b16b219641fd8011075a451c2de8d4487f71d343a58b6b0e9e2da45ac86590ea22d9c0ab8b550ba2169c2ce83fb16ae1024026910121a2291c6a851018b3a169c3a5874d16d61d445b3815716aa0fec5ab8409009a1d3c5b485d11a86291e3088ae100d201c449b89d5148e433e16682c9219e2a62868c7510e9e1d342db867d0b6617e21fdc60f071e34821fcc5bd073700441d741578b4e055c00985a307be173c868838d0e961d445b383f916ae10a43a68b6b0c1e14e43a78b690e820e6c02683fb1082210c3b5876f112e234c321836304be098c38c8ae11532196c867439b8e960fe45ab81570026169c1c4838701a60e6c49b50d182ae004c5a6c5a30b4e0f721fcc15700261d443a785a70b4616741fc8b4d07320f8486885fb0b6e127a5a6c74b0ea22d9c1fc8a9902ae004c3a68b6b0b460e241c18b4d0c2246745704b4d8e9a1d2c5b5874f16d22d6432c875116ce0fe454c85d31a8635442db910087f3055c009874b0b4e168c2ce838907060df41fc8b4d0b9e0f841cc839d16b2324c099897901be046c4ea8cb322f3060c66dc0d500092d361fc8b4d1aa2350c2f78cdb22031d2c3a7874d0b46165433e864b0c9e355469a84cb09622d8266dc3f91a8617bc2f28b4d1aa2168c2ce8399092e310632785b4969b1d2c3a78b690e9a2dac2d1859d0cae19645ac8399093d0fe60ab80130e961d445b3874d16d6169c2d1859d0c22470c5709199126e0fe420483e1009a01c42e789d5148e2d645a691b50c792d360ab80130e961d3c5b485a307120e0c273919a8c7b1d343a58b6b063e14f43a88b67086209940df874f16d21d041c4863c948f1d343a58b6b063e14f43a88b67086209940df874f16d21d041c4865909be18f636488b5116e1dac3b687bb0f1e21cc0bf80bb0b1a04d40c9807f22f2291a1fcc74b0ea22d9c3a68b6b0c222b848e1815700261d3c5b487410b4616741c4838306fa0e341cc8b590cb2137c29a83f90b9e1b2445a876b10ae121c099897901be46921fcc1570026169c2d183de82af1d2c3a78b690ea22d9c3a68b6b0b4e168c31e85cf0ba62a640ab8c0f07c2184430785c115c22d5c0e4839916661a1c32d8c1082af1d2c3a88b670e9e2da431e85d315321d345b591b3006a00cc4bc8937037a10c40ab8b570a72183c1cd804d017e1e343b5884107f10e6e3a5875116ce1d345b5860f187a014c66d41578e961d445b3874f16d218f42e98a99006624dc01a8979005a46e48d985a70b3a055c204839907362d346208ae100a2336e8c789d498831d2c3a88b670e9e2da42e98a990e9a336c0e48686969b1d343a58b6b0e9e2da45ac86590ea22d9c61e8c410c221a1c0e48ae082af1d2c3a88b6708621d3c5b484e7037a1d345b587410b3a0e241be804d017e1e343c787910ed61db43b787bb119a1ea440b8875024a066c4ea807103062b8400280d902ae184418e91011a162d3417c8712833703b43a6874b16d61d042ca838906ea14f418f858d02fe0dac0cd81350362291a31ec74b0e9e2da43a88b670e9a2dac2d385a30b3a18f4308860f15c22d5c8e191b7235e1024026806900e224dc4ea81bf04ca14f418f91a90f1a1dac3dd817f030246b424b84d909ce2d844bc8455224646c28e1c74b0e9e2da42d1838907060b3c8dc919aa36f1d2c3a78b6916b21d345b586590ea22d9c31e861115c246dc6068c110b6e1a1c33e85b3238307242fd51b78e961d3c5b48b5909be1d345b586590e821b2445d876f0fb622dc3b6878f0ea22d9c31e860f16ae184457085a70b3a46cc8d4840907360f646a282030d0e072454c51a9809a01a449b81bf235118f63a5874f16d21d445b3874d16d61d0460791b30c7a22643b688b7237246dc5ac865909be1b228dbc74b0e9e2da460791b91a860f6469083bd08d646dc26c91bf877246f61ca91bba17220aa8dcc2cd059e2a6401a8978a36f303c6a183d90e961d445b391b30c7a22643b688b70e9e2da43a085a30b3a)) (q (ReplayFast.packedGroup 6 0x43461298243165943263a8917a9a5306f409380bf1a1f1ea445c878e99ef169c2d18387070608641ef87ec981f2f4c0798156977b2eec607880b81da1d443a5874d17c21d3c5ef874101fa2ef408080ff01ae035453f8a0517a6055c35884d90d1e0b141a08ce11a7a344409c813721e62e5c362918d117e0aac3b9880a981f00142d183890706001c0994bbd8b3a0e241be8bbb01aa060a5ddc3890706168c0974bb9917a2ede43c87ac973b0f0469484b11a312abe1a0836a94c30c7c0c049cb955e272c1e58d1c83a7343c67b838306ea32dc15d81d2930b1d443a589850ba229824c2c7510e9626145d74b7d96ce21ba5b4c7a9117221ca3b7c76f0f212d9e46d87c496ab049c5ac81809157230c4554b3d8e9e1d343a5864b0d5a1abc33f84a1052e0a14599c44d21c209fa57bccb31a160e0c1ba82bf1aaa0a9c0ab4aaf8786272a3f7cd350962355230ac7510e9a1d2c30a87ef17c12ab66858d5507060dd45db4a618bae2af24f8c5bf03b526162e98aac928f133435648838d1e2f4a3f8c74f0e9a1d2c5f1868f17ad1fbe3098b0e8c2b1d443a586148fdb1d443a786010e962f7c4c68abd175e175c00c8c0c8ec334448648cf88c2b183c30a8b0a8c7b1a3c65d43b38cb6434a11cc3d9075508363a8874f0b8e08342fd41d38546055a0a9c7730f2901963a5874f177a1d345df87511776220c0068065155e174c0a98af703b218442dd8d4282a7054c032874f0ea2074c570823885df0ecc146d0a50b5908e60a9823903a60a143a7874b177a1d445dd8065155e174c3a68bbf06fa0dd46a18b671a0e181c33e846b051a1bfc37e87610602148c698428d9a0e1d2c1be83751a9e0c0c17c8b7c847343ec0a9c74f0e962ef43a88bbb00ca2abc2e98883001a1d345df8b3d03b6196c2df85bb1a890196441800d009a1d2c3a78bbd0e9a2efc3a88bbb0e8201945ce84e3085a17440a98af70392073459e83ab0cb60c6416486c9116a1dac402828d02aa351486885f882ab1d3c3a685a30b3a19fc340864f092d054e12f861116650196441804d0e961d345df8751177601940098033128e06fc1328431017e1e343b587ef02a62cf40e48af70c2218f20a9c74b00ca00d44c28033128e1d3c5de874d177e196c0a940658e961d3c5de874d177e0e0c1be80650cae196c14a8b3c80cb220c006804d0e9e1d2c5de874d177e168c1c4838302aa251c03289f100f614f418f81c9167a0b2411c80dd16a908e60dd913e80cb169c1c3838901a201fc441804d0e961d345df875117761d042d1859d07060df40328af704be184418e8bed181e08e43f687f10eea1dbc3e288d30266324c0c18719130a046c09a857d1966067c0d38a6082ab220c00680a702aa072403b41558e96168c1c48383167a2d540a9c74f0e962ef4164874d177e0c643a88bbb04ca06fc441800d0e8216741c4838306fa0dd42738b6901ba27c40c1919b0ed62014466828d02a60dac40a876d116e1b143449177000a2df406a827b057e055a0a9c74b0e9a2efc3a0919d14c2054c0aa8b7d17720bbc2978714a33b1d2c19d917716f9466e3a7874b177a0b243a68bbf06321d445dd8265037e1d04409836b22ee00145be8151067629825b4c74f0e962ef427382c90e9a2efc18c8751177610c413281bf110601343a0859507120dd414788050ed61e343d388130176048c1b5807f01da065c0da8a6091070e1c1be823f0e961d3c5de87511776220c2e88b9d0ba62abc8cc89470e9a2efc2ce838906fa2bdc3088c3d00a22da28ccc5a707120e1c01980d296d3061c4f8488396d21d2c2dd874f0ea216741c4837d030e27c44418ae18b8617ea441c74b11062cf45b4874d177e1d445dd85a707120e1c0e481cf042e2bdc0698ae1128d44062dd87510e9e171c10585fa91072da42dd874f0e962ef43a68bbf0ea20e0c1ba82850cb6220c6a8867f1a1616cc32585fb1aaa082c5dbcbb719e9220e3a5874d177e1d445dd838706fa220a868c38306ea171c2e28cf71aba2ede15e82a502ad2da61be83870e961d445dd874d177e350c441c611047e2bda43ed191072d214643e85ac8ec31d343a585ad11061d843ff88510502113c17286e70dfe353a5b3c64f1a621d2c647866f07f22edc23a8d1c96b31eec46787a696af1dbc44d4b55826626120e8c1d100092b860b582330c22014403e8c3c93ab1d443a785fb006a17e2301c2170c03180c2d78600939730141e08c0c8d0f1b241e788bb113a20ea340c6870b621a024bcc0e101be272a49bc007000914e604a8b3087f70e1c1c182190337002400241578ea21d3c3a6874b0e82168c2ce8b6b16ce2da40ab8b55085a138c2e883fb0a72066c570825f0c22190c44c876d107224dc4ea83ce926f2d5c026874b21a225e40ab8b550b4e0e241c38013002e034c49b4b578e961d445b3815716aa10b43a78b690ba21d345b5819b15c218443a0825f1667190c44b876b0fde18f618e823883371d2c3a88b670e9e2da40ab8b550ba21d345b5863d0cb62ccc0cd8b570c1e350c54cc7510e9e074c5ac49d5871a127a0cdc74b0e9e2da48688979059e06f40ab8b5509c61d445b3842d22022a64026807100d2275449b826523521e343c787910ed61db43b787bb0f52205c43a819b02492a66880874b0e9e2da43a68b6b0c7a196c59990d112f2) (q (ReplayFast.packedGroup 6 0x67a07ec74b0e9e1d445ef80af17a6067416680fd157906763a5875100562cfc0578bd3116a168c1c48383026600241c1874b0e9e1d445ef84d90e820df40028255052a195c36240fd87120e0c2d181330e961d3c3a88bdf09b221c43a68be10a7a06ec3a0803500522ebc217858d0ac229fc07e8004815f1d2c3a888130e9a2f8418f81bb0e9e2f7c3a08105020e29fc0ab82c506820dac3a5875100562cfc3e381bb016e1d3c5ef85a70b460e241c38383026602bc419894d005e033c3b2860100fe323c61c816d033920ce3a8874b04c2097455e81c9161502be3a8874b006200d44a68261157900ae40987c70f4e1d343a5875117c20c7c0dd80b70e9e2f7c3a085a707120e1c16481d3131a00ac2bf84d909c62f4c5d78bbb020a041c53f815706820dac0d2807f019e253405787510e96168c1c1835f04c202ac55e81a5006a29fc0828130815f1d2c3a8874f17be00ac2718baf09b22f4c2bf87a703a6263416488130f8e1d345f0831f037602dc3a08c25020a041c53f815706820dac0d28261015e2af401a8bf280571d2c3a8874f17be1e9c0e9898d05921d345f0865b116a1d042d1838907061b143648133025e00ac12a80048ecb00bc0188984833f21c43e3874d0e961d445f0853d037602dc3a78bdf0e82169c1c483870d1e055c0818a7f0ac216340cf807f015a033c4a642558e961d3c3a88bdf020203fc5e9868f02ad00ae01580291309074e16481bb09ce037409140b78e9a1d2c3a88be10e9e2f7c0268bbd131a06f427382cf016e2cfc12a876504aa00343a5875103a629fc5de898d037a16741c4837d030604d48bb8833000a2e5c465815906761dd45ec87c50ab60682419c74d0e961d445f0874f17be02dc59f865b063200343a09177000a2e5c0ac8bd90a5e1b9c38a42558e9a1d2c3a88be10e9e2f7c05b8b3f0cb600340e98a7f177a263416784e7009a1d041c1837501da03c40778bd302ae0afc34486a70d8a22d43b587bb063a281412a800501b20ecc41985bd0cfd0c760de853d01ba298212ac59d07120df40c140b7816e440412a85a7063a168c54f83de955f22743ed4a9f955e09540068bbd006e43ec06085bd04aa003405b81d9153e0fe43378b558b9616d2557c25521260c72441c1bd16a90c760068bbd007a1fb212ac00d0e961d440e98a7f016e2ef44c6859d07120e0c1be8295220216fc10481c90cae2c2c557825502ae03bc18e863d0d6a220c08780d50306303e201807a8d6b1d3c3a586b491071d2c3a7875117be168c2ca8cbb099e220a31ec74f0e9a123c327867c863b1d2c3a881d314fe2ef44c6815701de02dc3a78bdf0e9a168c2ca85b30b9a19f424784cb17a6045431e42558e9a1d2c3a88be1063a00340e98a7f016e1d3c5ef8bbd131a0b3c27381bd0e820e0c1be837503d62cb41a2825506d620543b688b70d8a086c3448b97057e336c1804aaf8e961d442d385a307c2272c5d7497986d6049440a880991721ea20e9c38306ea074c40482bf02124452404c809222920ce3a7874d0b4616741d984970d0120263a5875106ea16541c481d3016e0ae40d881350d121d3c5ef8bbd131a0b3c27381bd009a1d345f0874102a2036450283b30a7a0c7c32b817f232a1b120e9c0b70e961d445de898d0e9e074c2e686af0c96194c1d9c74d0e961d445f0874f17be168c2ce838306fa0a5424c83b283a7055c0e991148ecb281429e80dd14c22d6409142ab902a0daa0e9c74b0e9e1d445ef85a30b2a0e241ba81d30d1e2f4c08584cf01b206c20e9c74b0ea22ef44c685a30b2a074c06a80d91976133c3b241d38b2a0e241ba81d3036105462ce838906fa05440c141d381da02dc0ef874b0e9e1d445ef8bbd131a0b3c273874d17c21d042ce838906fa0dd40e981830cae2814362853d063e22cc45a87750ed6202446682ab0e2a0cdc36e87d1860a2e5a05bc7510e961d3c5ef800d016e001406a883314fe0424085815717a61ac43478ce119f234443e8918d1aca0bec5cb48338e9a1d2c3a88be106fa02dc006800501aa16741c48183140a0c7c5de898d03a6195c076874f17be0b3c27381bd0e820e1c1c1837510661dac3d38813116a049436486c50026173c3448219057a2af40ab81ff155d20ce3a6874b0ea22f841be80b7001a001406a859d0712060c502831f0a7a2ef44c681d30cae035c0de804d0e8216543dd88cd02fe1c5409c86dd0a4e2f620e9c74d0e961d445f0874f17be168c2ce838907060df406b80d5052a12640c18b3f178e25e432d8c96816f00343a58751177a26341c1837d016e00140e982950ea21d3c3a6874b0b4616541c183750b7e20cc15d867d02ae03cc5e984550999074e3a8874f0e9a1d2c59f81d30b7e20cc33f41d38e9a1d2c3a88be10e9e2f7c32d81d290671d443a585a30b2a0e0c1ba864b0c9e0b042678c0e8ecb03cc5e943b3978e0ecc59f40b799461d443a5838706ea02dc8688c4e816f328c5de80b7048233dc03f874b0e9e1d445ef8bbd131a0b3c27381bd009a004c00380c1024a253401b80390f5207dc1de876d03ca1e3c3ea80b90eca109441983b699ef090465187510e9633dc2e185bb2216102c31640b78e961d445de8b2d016e33dc2e1862e816f01fc3a5874f0ea22f7c5de898d059e139c0de804d00260304092894d0f5209643b6878f016d) (ReplayFast.packedGroup 6 0x4e45c9476d9872334c0b68c8e8ed70e6420447198e320bf417b8d148eab1dcc3e6471999ca0be4663451180561d3c3a58b990ba62a8a12ac13f026e29e20cec2fd045d02de6798d4b054a341a015c7510e9616741c4837d016e00ac0c38a0481fb185461e40af83760672015c02b01da1d343a5875117c20c7c29e874f17be168c1c4838304aa04d4057801301fa2f1c3b883b389be06ec16780df033b049c5ac817c81fb02bc12a87510e9614445ec85210056168c2ce80fd222e125a07ec5210a4a03b43a8874b0b4616741c4838306ea44940978497093229fc07e898c815f09543a8874b0a222f642908525026a00ac07685a30b3a0e1c1c1837d06ea45044c680af178e067489283b3092e29fc07ec5bd01de03c40ab8bd3057e1f4407e419d8ea21d2c12a8135015e06745e340af8e961d3c3a88bdf070e0dd41be8383005603b48a0898d059e139c2d38389016e034c4a6874d17c20c7c29e81bb0e82168c32c80df015e05f43b587bd0f4e22d43b681270d92216400b85cf090e2ebc1c683e0833b0014235874b0ea20e1c1ba837d070600ac0769141131a169c1c480b701a6253412a851117b2148438c8baf002e2fcc6048053089e0194425819d0eaa301440f83968e33168c2ce839f092d14463a8874b0e3215545e9802b01da168c2ca855717820dd41c4855b14fe06d426684470e9a2f8429e8255026a160403f8097129a026c59682590f761dd443285110dba13fc06c816b02ce0df418147bb805603b43a6874b0ea22f8418f853d03760e1c1c1837d06ea1e2c3dc80bd02fa004c08d914113191c663a6874b0ea22f8438c8b970dce1eea38cc71906fa0dd4181433f858a0cfc1b547d187060dd415d85cd057d1eee12a81350e9a1d2c3a88be1063e14f43a78bdf0e820e0c1be850f10ca1dd446587150cae196c14a8b3e8e3313fc01580ed0e9a1d2c3a885a30b2a0e241c183750dfa194432a82bf099e055c5e980f30ee1095601580ed0ea21d343a5859507120e0c1ba81b114fe09545ec81390fda263407781570e3233948b086fc8e331d343a5875117c20df41ba86dd0dce1f4212ac02b01da1d2c3a885a307120e0c3b8874b0ea2095438c8bc701be31fa12ac74b0ea20dd42ca802b01da0e240d88a7f06fa063c09b8b970f762f1c3f6898d01be095436e83068fdb00ac0768bba8f771d2c3a8802b01da0e242d183830e321dc6097898c8e331d2c3a883750b2a00ac0768389036229fc3a68be10e9e2f7c3a085a30b3a139c16780f101de2f4c0ab8453099e149c34486ab0d4e1b742da87190cae170424a4719863e14f438a91a10d8909563a6874b0ea22f8418f853d037602dc3a78bdf0e82169c1c483870cb2137c38a88cd11a223543b5876d0ee21e9c43888590f8216342438a6107e201941f18bc1084a10844a68baf01a646640188013157a26341668126833f114c24b419d8ea21d2c005839d07462ebc5e3819d04a903f635385b48057067c07e800900561dac42b874d0e961d445f0853d016e1d3c5ef85a70b3a0e1c1be871908120e341cc85c1178e196426f848701be263401a823f03b11c6603280b7070e0df43dd871918791eee05b87510e960e1c1be80570fe51c6611f8614833f03f4004802b0ed6233442b874d0e961d445f0831f0a7a02dc3a78bdf0e82169c2ce8baf09c6067c5e386590e321d942048065071e185469284870d0207243dd47658b820eb20cfc0fd00121d2c3a8819f0f761d9459f80dd131a1fb400247f3847e2c2a3f6c3890706168c405812e8f7703f400480b70ea21d2c3a78bdf130a18046578c3902da336c669476580561dac466874d0e961d445f0831f0a7a02dc3a085a70b3a072458590fb0cae1c5438c861500ca102424786dd00561dac3dd874d0e961d445f0831f0a7a06ec2ce859506fa0dd41818b970dce2f642938135046e05fa0cfc02b0ed620143a6874b0ea22f8418f874f17be067c59f87650cae43ea3b2c74b0ea21d345f0802b0ed61d3c5ef831f100a067c59f8765153207244c28c8e8ecb1d343a5875117c20c7c015876b119a14f43a0871903761eec53082371615067e32d82c9051d03f63a8874b00561dac0578bc70f761d9407e874b0ea20e241c185a30266263406e8b3f0b4e0e1c05b80d3129a2ebc3f6819f0392014458547658e961d442d38387071202dc069894d0e9a2f8429e81bb0b3a2984029806508120e645d782558e961d442d38387071202dc069894d0b460e0c0998bf9002e2632057c74b0ea2169c1c38389016e034c4a688570f761d345f0853d03761d3c5ef859d0cb2137c0ce8a61090e014c1c680ae833b1d443a585a307120e0c06f819c833f1d2c3a885a7070e0e2405b80d3129a168c1c18bf3002e0676099898c81fb1d2c3a885a7070e0e2405b80d3129a00ac3b588410e9a2f8429e8b4d071a0e64032805308560fda057c40900c900ae3a6874b0ea22f8418f81bb016e1d3c5ef87410b4e168c2ce8389070e1e9c45a802b167e02bc4c684e7059e0494091801301be034c5e3894d002a005c55e8baf03922c2c028819d07c203f424f419d84ba0e341cc806508561fca07ec6570b9e1b22057c5a307120e0c09788b5016e1d2c3a7875117be1d042d38389070e02bc5e984d901fa25340698765005e00c455e8601059a30e464786c702da)))) (q (q (ReplayFast.packedGroup 6 0x6fc1328431017e1e4c43c889f0c8112b602680fd002600a42e786570e9a1d2c3a78be300561d040de82cf09ce1b2445b88b90f1e12b48d5894e895b1d343a5874f17c6139c16780fd002606f432b80290b9e1d0436488bd10f21eb409280ed073a16fc3a883890b4616541ba80c1006606d42fd8a830b8a03c41fcc4d117ad0e762df802905db1d3c3a8911c82ab002407ec5a70b4603f40aa83dc83a72d8c24b41558e9a1d2c3a78be307120e0c2d18133131e139c16786570052173c3a086c9117a21e43d681bd02aa03b409280fd116a233c42085a70b3a0e1c1be838d05da0e741cc8bbf07f2061c0698a07129e074c00a805316822b0c0e4806487f300ac214874d0e960e242ce837d009a336c0c18a070a760fda1cec74d0e961d0432b80290b9e0e241c185a30266263c3a78be302aa03b43f6859d06fa2f2c06f8a0703060cfe06a87f285db0e741cf83f882ab03f43a6874b07120e0c2d18133131e169c1ee863d02a907463a7874b0b8a1ab20aac5a30b2a13343a7874b0d62041c32586ac820f1d343a5838306ea20ca07ec74d0e961d3c5f1865707120e0c2d18133131e0b3c01485cf0e82139c36488bd10f21eb445b88b9102a16fc3a8859506ea2ed430085f90b6617142e3867f0392073c58782bd155a2dac30a8bbf01fa13443ba40fd8e9a1d2c5b5802b04be1d3c5f1898f09ce0b3c0de87410712169c2d18595070e03b40928017129e034c0688067000a281c06b831b09960cfc29c811480531d343a5874f17c600ac1c485a30b3a0e0c1be80290306061c0838133131e03f45da85d1191e303400b811b129e32bc0308cda81fb1d343a5874f17c60e241c185a3020e04cc4c784e7059e0df42ce8029030e01340c185bf0cae00ac3a085a707c220b41c6863d000a05440ac80d515062f6c07e86890c961b1433e88b50732233c5df8841085214b41fb410786fa16741c48029030e060c09a86570e9a1d2c3a78be30e82168c2ca8383000e00148bb80d902a2056406a8b9b15062f6c09780fd067606e42ad898f0d120b3c27386c51166236c3e281a101e21bba014c74b0e9a05545a0874f17c600ac1c485a70b460e0c083802902660f844c78bb50ba2323c1768c0d0032046c5618caf01ae073c0024029820e1d2c3a6874f17c600ac2d385a3005217441ed8bb480531d343a5874f17c600a427382cf0026041c50381bb0cae1d041c4859506ea323c17686c901be22f45e588790f5a049407681d1000e001406c84570362334c5ed8139150507460e8874d0e96281c08382ed0eda036410483fa83a31d343a5874f17c6195c01482cf09ce1d0436488bb113a1f6c009802b1586098c1014029820e169c2d183db07120e0c2d1874b0e9a263c097810702aa2d0432b874f17c600ac3a08bb5085a174427182ed01ae00a45618263059a1b2445b88b91132190c0e8861522462efa014c74b0e9a263c014800485db1d343a585a30b3a125c3e88bca820f1d2c3a681551682281c0dd86570e9e2f8c01587410712168c1c1838d0c7a0bb45da842d0ba2138c6478d310976004c34383cf06ba0d9416282cd059e20dc41e883916d62b0c4c788db10f222e4017812f0f8a22f43c7894f01da041c08186c1017e2f5c541816d095a068225dc02b0e9a1d2c3a78be30ba20e242d385a3070e0e0c0998c0d131e006400b8ac3129e072406981cf181d0bb63a5874d140e169c2d183df0e9a1d2c3a78be305da129616682cf158600d44c742ed802618f432b874d0e961d3c5f1802b0e82168c2ca86c3131e139c25285d3158600cc4a7826508621ea4362868909962f5c25d8bbf07322f2c06f82ed191912ee0dd853b00a602fc3ca8791103a227443d87ab0b1a12ec09247a9805610c4132874d0e961d3c5f184e7037622dc45e88b910f21e3c3d680bf024e014c06f8bbf07322f2a252c74d0e961d3c5f186c3131e139c009863d0376195c01587410b4616546478d310d92037c45b88bd179622e443c839910e61eb45df8125085214ec07684a50ddf13345eb46c3802618f40dd85bf0cae1d343a5874f17c600ac3a08031006a253c56182650862174c69882ed1a961b0c32588b70cfa22e41cc878f177e014c05f42ed8e9a1d2c2d185950d1212c42658bd682ab1d343a58a070b7e195c3a78be300561d041c485a307060a141648155071a0bb44c7813300261a1c3778bb48d0f10b42e884e30d0d1bbe2df815507120e0c2d18133001600d44f842ed8b7e1d3c3a682850cfe192c32681550c7a1a0418b874b17c60b240dd802b0e82139c06e8c8f190a32742e88bb507322efc29d87bb192603b431d8605024616b43d687a9110221e445c88ad10321ef4462836b02fa0bb43774833857e204a40fd18503051f466478d1d08ea34c2358c74f0e9a1d2c2d18595099a1f445b586b10ee9204e3ba8b6a9017192c2db88058b8a16d207ec74d0e961d3c5f185a30b2a0e0c1ba84cf057e2f5c0ab868f01ea32ea032c0fd00c91fce00880048fe300ac3a6874b0c220144503463d8b7a18f23bac74d0e961fc43ba8bd68fdb06f416784e702462ee436447c190f21f023e6c64b0b691eee015874d0e96168c2ca838907060dd42678af7025e0afc30781570fe22f5c4c7877581e632ea3b9c3a308111dc62de85b484ab095450189e7028a26b212ac25514b6) (ReplayFast.packedGroup 6 0xe242d1838306fa066464b83d90266263c08381788217065c3a6874b0712168c1c1819907b204cc4c781071796037c0858a06820f00a42d1859d0932116422a80d703a2041a0ccc1970b7200a43a6874b0ea21d3c1c485a30b3a0e0c1d685f90932171422a80d7020e04bc4c74197805a01fc014874d0e961d3c5f1802b0b4e168c1c1837d03322f2c26f81970ba2174c5da8ac307be00cc01a8013073a253c4c781bf086202f41678791113a1eac09380e100c9065e3a5874d03322f2c3a78be30052065c6a24199833200b403f80290e9a1d2c3a78be30056169c2d1859d0ba2174c5da8ac307be0e641cf803300260e745df8005129e10a40df80bd0f2a207443d849908aa115c5eb8bdb0a5a45fa0ccc0291a8a1d343a5838306fa323c14a8d0705162d020cbc38306fa01aa0bccbcb00d71974032c295168100b63a6874b0712169c2d1859d070e0e0c1be802d01a2253c0358133030e263c503817901be2f2c0cb916707be2efc02980650b8645a4864419780d61d2c3a685a7070e0e2401680d1129e1d3c5f1802b176a17440cb8c67181a02a461c4197832e170417641978e961d342d3802d0ea21d3c2d183dd176a272c2dd911c82f330845fc80a9189501ae3a6874b071216541ba806b150606d40d9800d19b501f6201807480d71d343a5806b140e01342d38387071200b4068894f0e9e2f8c01585a3070604cc4c7800d02f20e340cb8bb507be16e40cc80151586179403e8c4b010a021c885910119010666016874b0e9a169c1c3838901a2253c0358a0702f2168c015874f17c601341c18133131e0e340cb8bb507be16e4006875117ea2fe4042808700fa2cc45e186290bf5065e273843104ca06fc2e88017017e0f3c3ca881d107d05e63a5874d07120e0c2d18133131e00a42d3859d07ba127c5da8bcb002e037c5fc406b8e9a1d2c0bc8005001e01b4035820d161d05e63a6874b02f22ed42d38387071200b4068894f000600a43a6874b0712168c2ce859507060df40998183131e336c06c8159002e12642668bdb18122f2c2248bd682f300b42d185a707ba003c08583df0e961d341c3838901a2253c2ce859507060df41ba813317f2060c4c7801519b62b0c0da8c790bca432454180ef21ba2daa085c0290e9a1d2c1c485a30b3a0e0c1be81330306263c00280d922ca0a545e580e1168100b63a6874b0e9e2f8c01583890b4e168c2ce859506fa0dd4009810b0b9e17442e98bb515860e741ed8035006600b44c7894f037a0b3c273843103a602fc69487930f2a1e4443c881d113a206443d87ab024a03b40da8a8301e22f5c2668179103e01f63a6874b140e037c06e8bcb16820e640e4807c82f31d343a5859506ea0e2407681b515061d042ce837d1836061c0cb8199140e0dac0bc858c83a71d2c3a6802b0e9e2f8c08585d1176a174c5618033129e00d44c785a70b46173c1ed839d00260e242ce837d009a074c0c38a0700a2037458781c91681074e026802b08621d343a5874f17c6263c27382cf037a00a43a081270f5a21e444f863f231e281c3f88053161e2efc0e4839916822f2c32e8c9682171d343a5874f17c6042c252810b073a0fe41ec81d30e961d3400984bb114220743ef8203042e2b0a25dc02b0e821902100c2cd040108363a5874d177e00a401586131aa234841068c92895b168c2ce849e88fb037c29b888283a7004c014874d0e961d3c5f1802b0712169c2d1859d070e16242c384310852253c5df80cf006600c40348067009a2b0c4c78b0f140e0b3418d888301be074a1fcc10b073a00ac3a6874b0e820e242d385a3070e0f6c1fc8641086210a44a78bbf0806033a1fcc10b073a004c3a6874b0e9e2f8c44d88a1113a20743ef83f9131e00d45618479859a080a1fcc7ab11762fac3a6874b0e9e2f8c3a085a30b2a0b3c27386c7024a1a2425e80ed07f10e76015874d0e96098c1328ac30066253a085c01300521d343a5874f17c600ac3a08bb5085a138c085898f073a3514647820d079e20f443c889f0c8242541328ac3005e253a106c0290e9a1d2c2d1859d071a11fc0e9410b8e9e1d44301874d0e961d3c5f18741059e2ed42718013041a03b40de81250f5a21e445e86c70d1200ac21687af103a21ec1c485a30b2a0dd423c858d08fa12dc5418bd7021606cc265852122460faa23ecc670e9a1d2c2d185950ac2156c0c98bd717b6334c29084ca88f300ac3a6874b176a10b4009874f17c6138c07681bd059e04943d7881d107e0f3c1c687410f5a21e445e86c90052168c2ce847903a508363a6874b176a004c01483890b2a0dd40da8a831776263c1ce8d4518ce0834657439d8ea21d3c301420d833206e43a6874b0e9e2f8c271802b0ba210b401487410b4616742ca82cf01e22f5c26886890d8e22dc45d88bd1172227443c887310761eb42c683cf024e11f41c681d3893e2f2a0aac8790f2503f61328431017500a601485cf0b7e195c3a6874b0e9e2f8c3a887410712168c2ce859507060df41ba80fd002608340aa839d095a061c50381bb03a6263c16784e70d9222f443c87ad024a03b425d91990bf6171426882c1102512ee10b803683a71d342ce8389005203f41ce83d902aa16fc3a785a3070604bc4ea85b303a619f2256c02901fa0e7400985cf0e9a1d2c0158741009a12b44c78031129e)) (q (ReplayFast.packedGroup 6 0x344444387930486359417c868680571e44344837507060af42e7838700c201fc12986030b2a221c3c985110e321f7c29083eb02d2059c35882ed106600ac335876903c200fc41f868d17fe0f2c44d451180c201fc2e786890f26221c3c8837507060af41c382530e9e1444358866b0ed22a6c41f868d102a17545b947918d120dd41c182bd0c0616cc3a8874f0e9a1d2c1be80d701b21d8418086ff0e321e4244dc74f0e9a2ec43708baa907f090c67e483b8d761a5a416c52107d91e4e3c9860282bf1d343a5815e83c31d443a7874d0ed20784152868d157e2ae441d86e11a291fb634b88310f5f22544574775912a231a301c5cb0b92180a335c74f0fd9180e1ba8383057a168c2ca84cb00c201fc2d9874d0e960e1c1298603110e1bfc33587ad0eea090c25d868705f23442335c74b0b661d34030807f110e1bfc1c3837504a6170c1c182bd0b461654265883f106e19ac3d78219105a03541fd482d86ea0e0c15e807f0ea21d3c1c485950ec206d45ad8b5d105a17440198b4e8f5f0dd41c182bd0eda1ebc3b080d50d611ebe3a8874f0f5d19ae3a7874b0b3a165438c852717162e1c5a2866b0d1a3592443c5b30e9a1d2c1be837506060c0442bc5250df91eb63d68d648eeb1dd467c483f8b861d443a584bb0c6633e46a5840b107d21066a584b11a611fc684e911e8fdb1fb43f88a8d0ba22a2241fc7510e9e2c9459383bb0ba634e241dcab70ba22aa23bac4b119e11db63a787750ed920de1218cf290670e242d3838700ce033a416c935010a28fa40fc74f0e962d3c40f8ba88f5b12c46a047758e9e1eb48848774903f1a343488ba68edb1eb45d385d3154d19ae3a6874b0eda19ac5c586e117111dce2d3859d0ee51db63a6874b0eda2e12409c6f30ebb1d7446247ed8ea21d3c3f647db8fb6204a030c5c90b9601823edc4b1097a32b23d6c7510f59057625990aa80c3057403047938e9616cc3a6815f8a3e1bf20aec5c30e9616cc3a686fd09fe1bfc17285a30b2a0e0c1be8375057a0c040ae815f0a461ac41fd84cb0f261da408b87618fb6328c3b082a719cd1e4e6838d4b016e43d4698402b80561e4a40ac02b0ea21d3c36186e315362e542eb8b708d871d443a7874d0d85204e69e84b319751eb65599109174900ae3a7874b005626143d685d517651fc62e985d516451fb65958a8b0bae2c823efc5b30a4211a23e2c0d5034e045a375c29721811a1e1ba8383057a1d443a6874b163e2c7458d8b110dc22c641f18b170c1e1a1a372c6e50dd600a2030c0610f891f5e25887d1a1d611423b4c7510e9e1f445b28b510ba62d4a030c41907da13fc2e585c90b860df41ba83030fae14843ef80610ed2328c67e8cf919ce0a9c3f647698b9617243ed85c30b96172427f87df0ea21d2c31982410ed21fb62e485a30b2a132c2e5837507060af43a681570fda0be43718d111a0612c45af47699aca34546a082a509621da40f447df9a9e352c05b8d071a620be487a47d78b960dd42e48383057a0df418187510e9618cc12085c30b3a165429387190fae1fb43ef8cfd1986182484e90ac8fdb172c2e187510e9e0e1c1c18b491696174c2e88a8f16860fec10c91250066027a3efc5c90b96170c3ed80d7000a0fec3588a9b03fa1f7c152800918011f7e0048c128fb71d8415282a9194d1f5e67980b721aa341a3e2c5cb0b92170c3e28c668fa31d443a78a95152e174454847c598ae31c463a87510e9e0e0c1be83750606316c15e82a505f22d245a581570ba61744345810a8f77439c0f347af96b62a4c2e98b5c8f5b1d3c3a5898515811ea615190c080c3069c04f80d50b3a0df4002816100c2061a25dc74f0e9612ec3d4868d0d162c4a3d4c74b0e9e12ec0ab868f16511e560d380a48f270e0c1ba82bd016e055a3c8cb491696174c547478ba1ae07a23bac5d115691db65e686e3179d1d0644385ac8ddf1a4437946c397ba2aec2eb8bac8d63169c2d183db222e0f7a343ccf51aaa0a94685466b8dda1b9c01446438b5e003c1d5464195ca26e4029891e8c2b021c0448a208c2716b485283b68c071d443a5838706ea18cc31686018b96094a2c4c1bb01be0b2c093425d802e09740288d288a7319ac33b85b489772c545978b26894b4264115445982d211a42ba81b487f3111413c80d086c7068c3e288db0f161ee405d836302fd0e7e21d85410b550e763a4864085db071408281b48473110c067420d8e9a0b7433986d6830f070c0c341d384e208fa0e8c31f0e2d066600585b90471065e2758571086a16aa0c1c58d16fa06920a8c1bb062604fc0be410789b603c4091406b837e014c29d818080cb0b3c273858d16d2048a016c4ef025d00a60cb800d005a01fc3a6874b00560e242ce837d0052004c0608005129e01940df8265086202f4503878b030645dc0a8815911b604d45cd8a8317b61f1419d855b034500a6014838306fa1d2c3a685a3020e167424f8bcb0e9e2f8c035874b0e9a0e241c185a30266263c01481070b3a127c5e5800d06fa304464b80df0236281c8bc8cb6832f1d343a5918f00ca281a0bcc6510dfd019608380290e9a1d2c2d1859d07060df424f8bcb02f2038c03241798e9a1d2c01485a3020e167424f8bcb0e9e2f8c1c1837d00d6325a083c011020e0012085c7d703cd041e085819700521d343a5874f17c6) (q (ReplayFast.packedGroup 6 0x23825ffc4ff17f30b943804bf3841207c25f5cd2d0782353a5f1c04504592f861e08bdc97bf46ec1db4bdd876e2c544154bdb8782464a5ecc6ad057d0b5e16b86d897af06fc429883f0ede202405e8365024d2f4e00883aa979f0cbc11f4bcd86aa06ca16fc03505be04ca5e5cc5d18be16aa5e3c0a5013e2f0e13580d291b7090446d46eb8482086c3754bc189620eea5dfc20b169607cc0ed82d1177b0d3c15f4bbb83e6090414b8788976b0a940f346eb8dd607d25d9c2a903cd2ebe2508bab88d611925d4c5d107212a561198a94974b102c1dd4b9b86f20dfc14a4b9984de08fa5cbc2a705052e5623f8396829744643da814a97270ca4133838a9717389423f8e82971330d4619838a970f333c666838a96fb193433d870296d70a9413f4b69887a457a5b2c4cb02212d7627a812e96b70a140ed4b59854a079c588c1f71622076a5a5c5c716952d4e76983c31b0d2d46896850c969f0f0c6dd4b4d89620ee25a5c20b03e119268a6873084ef00442e0864904ee09cc0ec4215842a2d2614889f0968b11ac5a1c4ff089d2d0625083ba967f36cc17b8dc495770f6455d4b33904e0e5a598c7050dfa0c9c3934b2f865a1c9a596c2d70dad26162338461000612844c24b2b85ee431a594c3c107252c9e17b90c2964b16f424783ae96372c6c2334b23911e2142590d00904863b7258dc003075d2c5e32a8468962b42e41c94b13a20a0e4a588c28504fd2c3e85f828296173f7423b8f1a95ef11dc2264ac38c9a16dc2da40b7816e1fa23c1c78310512b061678792957b43a42264abb8016451a55cc2a903d1226e44d88b0956f454c46f4ab5848607a2559c28d07712ab627686d6955313fc2284aa78b7216d2551c3bd08d60eb234bc6970bae079a530c3bd14c20eb254fc24304592a6e1e083b89533228c3984a9787960ee254ac1f703b12a4e35d8662951f226c2d64a8da21a1132545c0f90f464462544c763100209fa53fc1a701392986235844c940f0b4c15f47398c9a1c1438187390e3a0e2a502c291040e27c2501c27f01c211324f3c28b04fd27562e08894937310fc06849ad847e07724c7c8b5233e1c52124c5cb0492081610281f0931b21bc3fc4985875a0ef41dc494d87860ee24a3c43704ee457a46dc29703e9234612781f0919f0cc439348cd88ee0a2c59948c7848207d2462c2410c6e18c2461c0a90eb61e0402e47718c9a1dc2460c2f711730a0411788b7850a22be11981dc915b21fc4558696914b0c8c11f48a3908a238a44ec5c1075d0e6e2e0839a913743bc226489580220772448c7571113428c1dc48878c9a44aa3d0c27f0f4203e2442c69908a21ca427f870486c706ec1b1445981b21162440c1bb227505ee0dd817a90f706ec8c04879867a45ca12ec42f04b901960de806490db06ec899447d89c211f21d9c537076521a6015917a8b1313842c44107837a041a0e8c74503a120763a791448d931d1c36446c78e8e1b1a360c7470d8105fe0dd817e82fb06ec0be418183760602397c7430e5d1cc63a187308e571d0c395472d8e861cb205cc1bf01711b163a386c48e271d1438940bf837e02fa05dc1bf0175049e0de8126824306f40904123837a048a092c1bd02491c563a287148e2f1d1438b463f8e9218fa406c81d10191f0e40e87c2907b21e4434480f90f220f23e5c8790f95000640780009007203c40147a5901e1e923cfc80f0f3d1e0e40787828efb203c3be47b790da1eda3cec86d0f391dee436877a909322744244843913a210a42fc8b910bd216645c8858907322e441c4867919e219a432c8db10c921d644a88a48f6b22543da479b912a1e6a439c8ad11211e06456878090e3230c444477991861de2437c8c1114516b644285ac8b1b21ec2c6485390ea163241fc8730b192066438858c902f21bc2c6436b90320daa3b3c81706d500063b38000906f1d44015874b0c5906860dc81a0834706e40d140bd837e02f20d2c1b903490bb62ba82ec90671d3c8a44239838e08e203ec00f00f900b60e2802c903700443b24815864645a207ec1bf01f905462988150902300ac86447ff89e2459a069c1c701a503360e380cc8197071c06540d1838e0342067c1c7019d06160e18184836b07040da41b1838206c23fac749212904ce0e28132825b0714096412f838a04ba393c74d0e4d1b6e3a786da8db31d3c36c46d78e9e1b5a36ac74f0da906ce0e081b28e7f1d2c39f47258e9a1c92391c74d0e450fe60e383f88d6b00ac35a47df865e45423ecc8b90fb11da61418769045d1e4e1b5858d22aa206a3c8c81106d51e2e1b5881d10351e2614182310ed344e43ff4761834e027a377c0c100ed1ac62d690c1110a220443688ad10a6231437784508d4f236c3fa46878d5e0ae44a3466b98e212f46274603821e1a9c08841798e9a1d2c0bc4511800e336a25dc74d0e96149432886fc87f7428c3fd41e18cbe2f520abd0a9076d02de436878880c312f41dd402b8b961e4c03085cf00560df41ba83030c06168c2ca85c903c2134405b871901b21f7a015c02b0c06035c1fd40b786ea0e0c15e874f0b4616543b084d102ae2d143458b4a8057172c0158061870e0dd4030807f04a61d443a583830b86172431981e119e620dc05b82bd08161e2c25084ba805700ac0f0c38706ea018403f82530ea21d2c2e4863319f2) (ReplayFast.packedGroup 6 0x43bc41391210e82200c0158d151396305c40f863d1a821eb42ce8387052e304410481f2903f169c2d1859507b62fac69689ef1a821eb42ce83870996359414b881e93df00a43a7874d0c9e323c33e49cb80521d3c3a683cb07721eb4327863d0cfa323c69647ad9a8216743d646b59ab2181c3a090e50d6921a620181988d6b1d3c3a8802b005217ec0fb910119fa079c14b86b51821215e23f8c9c908307dc0ed43878e9e1d34226838704fd20462b3834922dd1f8e14580b68fb7268c07789568f6327bc52f813716f5148e06c852302c51e264c98a1b027e284a3b6c0c100711c660bf86ef81fa1b0e3b787be8d0f0b3c27386c7073a2d5c45d464183fa07922eac01103b11676014802b0e9e1d343258b3c88b30bf411843bf877a0eda1c1cb91026e28021bec62f04820dd602490a0846b1e140484201800e1bba0ead153107d06162398394816f431485f827e8127209c1ca40298052116405b85b10e9a1d2c2d1859d06fa0dd42e085bf0b76073424a8093030a1bfc1c183008127116401485c10b7e16ec0e6859d0b4602dc24a820103aa16c401587510e96165436e80930a4e13fc316862f0816315c2ea8cdb0fb64442100c5a70b4634846a88d4308e60f6c1e08aa4830b169c2d18d2d1ac2353c23983db17d62a92049c02b0ea21d2c31785a30b4e00a42e085bb07b611641f583ef039a16fc05b85b10b2a315c2ea84cb01261c246ae8d4509621db2049c607005208cc591402980561d443a5862f0052116405b85b10ea2169c2d1859d18ae175404981850fde12c430885c10b7e16ec1ed849521be21045ce8b9e830b16c422c802b0ea21d343a581850c5a102c1dd8831214643a443f86091ab22aa437e41858ea2181c015874b10fe428c5d2862c812716542d180b70b62315c2ea84cb048200a422c802b0ea21d2c316841901261fbc25886070401024e3a5802b0ea218b4205841918ae09042d8874d15fe2c1404986070c1e2bd41f186fd15fa1b841d28c7481271d3c580874b160a1d4457f824117da31ac6aa80490d1a0eec56f882f03d612bc3f28a870122024c11482cd0ba6098c2188349062a44ba014c0b70b6200ac3a8874d0e96168c2ca81850c5e315c01485d50c0e132c3f78b0280531d343a881850e9e2c3401480b70b6200ac3a585a30b2a090462b85d509962c0c345862d083208061d28c70830b02dc01587510e9e1d343a585a70b4616740c285c10b7e16ec68e83db092a350c6078ba30c5e08d45e48bc5077e0f0c4e58c57073a08240ef88a1156245b410045d580561d3c3a585a30b2a1a1a0c2c02b0ea21d2c320862d0c5e102c62b85cf08b202dc3a685a70b4616742e085bf092a0f6c2ea8ba30d86181c0c245d58b9e312c2ea46c3805216c4015874f0e9a1d2c5d88ba305de174c86f8c791555190601587510e9618bc3208c568cd7012404846418b9e1d443a685a70b4617041ed8bad18961b0a22cc0b70e9600ac3a8862d1a6a181c20585c10b7634646278d30874b012484d4387850a11ac34043838b621d343a58856830b34842398d50816f061422c80b707120e94006881118ae0e1c0e685b100561d3c3a5838306ea00140f9845d17b10e1e2ce837d22ea01ea0c2c83708b213fc05b838908160e940af837d06ea19ac183881104821c641c3837d047e169c03f80cf0b3a06143d8878919ae190461447b1870e0df411f8cb3184a190611b86408f13011c3d8466b816e0e2441b83a502be168c2ca838706fa0dd4183823f0f1210646298c6b18ea306c26882fd0cd608dc573478980561d2c3a8862f0e9e00ac3a585b10d5e0a5c0af80b707121c6441b82410832314c5b88c6a88b302dc1f543898a420faa05bc837016e10642d3859d0b6220dc1f180d908ce0e8420483a5071216541ba81b508b2058c0369176816f20dc20583a502be16c401587510e9e1d2c5b686af052e1c645b98869048201243c48d59197e3394303818b215a02dc0494789809218243f18789194d1f8e024860904621f8c3c2809303161e246634b7396da1d3c015874b0b621abc14b8837083220446358c5304822dc6303804b0f12316a5b6c3a50b2a20dc1f185b10b4616742688461074216fc24f477394a228ec079895a874b0e9441b44ad88060fa21d2c0d7000a0e9426380d7095a114c1f5800d0ee512b62e0815f0b62119c29083e30b76424c2568009139512b638c837d06ea0c0c3a8874f0e9a1d2c5b88b7516ee2dcc5b6860f1aaa3564685868d0c1243021d2c0d70b62119400283a50b7e035c2d884ad08c9325e38887929927102c3094c8f88d60e52177c68b05dd323617c90c0915b0a9c4564bff8e9a1d2c3a090c50fd643a41188bff08a1321645988d90e5d3206004820900792e860048ba098ff06843aa858c96472c8c30d4abf90de21422eac3bd0e9e1d3436185d50ba22afa5d0c20903b12a963a8874f17422a942e98b9e98f307ac3574b5b83ee2d6a62fca8d0775315e01587510e960e1c1ba8253083218b225dc233045505e61be837502f212ec1804c4f8782184a625c209139530f635d869282bf19540af4c39808e1d8a080c101005930d68c88394821304240d84c21a33e2062609cb570f7d2cf633e846b1679304667e8d65054a3452607cd3108e63512461c0411185303630485ac9813429c0f34c0596ae))))) (q (q (q (ReplayFast.packedGroup 6 0x7040e28297021e308c0cf81f7007e07cc5f885cd1886134425e88ef002a25fa0cfc003038a070414b810f1846067c0858011185e08240e78bf1183a046c01089730ef2038c600481d8ec6020460c87cf838e070404f840b0769067e0e081c5141603bc4b4410b983a071c0e287cf007e2fc46158011185e16941c0859f06e626fc498810b12d207f461b85bb033e0b042e285ff0d96273a0cfc10b128a1f3c0e381c5007e2fc46158011137e24c46178003070207041b98111033e25f423a8c33103a0af20cfc5a50b3e067a4a2c1c50382257400181c302c6260409c8c2682171f3c0e381c5007e2fc46158011137e24c400181c101be046c61181110942251400a810a928b16941c081c70b3e0dcc4a284971523131c15e4931838e07145488977002a24c24dfc003038207144df49cf893e30fc23f897c8f9f30ac00181c1038a30743e789bf852e043c61182a318591f3e0fb81c7038207144df88ed12ba1f3c1208085013a30623e7c7cf138b00245f847cf80421f3c0f149bf83ee000c0e081c500122fc408d8c230222128408549b1802230bc0e381c3038a23e44aa8015136226fc12089cf052e07ac61581cf03c630744e287d501c2024a4e7c1c5038625540e0899b0006043c4e780ef184526fe0e181c11336071c47c809d137e021460c426b887209aa656cde1078237a2168c2d905a207ca334c50908a117ee2fd82dd0cd20a52477c91301de23ba653c03d006e13ac221830899470994218839c993b0b3c27381251a1e02f2649c4eb09950696042834503490b4e169826903d60862321c2cf0d8908f62018642847708ec11e81e091a3172c4684c8f8b9a44f2646c41907d131e63bb801e98eb12cc2264c7188fe0e54074879f1051032e12480ca97b3172c004820917422fcc12481db049a2f640144c6b841200242dd85c71696076c5d08c6783e60d3c168802898c717040ed4bd98012318c16d82d517b2076a631c0370472320262dc43901a52f761e18bdc928f172c4a34c578e4a1a12629c5bf0f9909ae1358099019d312e2398b1c988f13dc279881a98531c04612c7050c9a1c9a610c62d04db18d4136915e983700442e0889d913a0fac5e984f10ad614fc21a8308972715a45c94c178e121992608cc210e29185e2e88616981f153c0c34c0190420e522a5c54b030d2ffe0ee82d903b12fe6004820917d92fd62e5824f03e92fb60ec832903b52fae10585c703e52f662d781f297930f0c1c94bc587962f0608d802091171aec44585dc85bf13e416f4bb187820e525d6c5c715852e7e28f8b16973b2bfc07c4b9389d60dd25bdc351021a15d40da4b778af215ec31a4b75814e02825b9c47f07292dc610585c70bfd2db65fd8b1f838e071458f4b3d98ee05b464f4b1f8012082401b4b1d960a0e5a586c04900012c1687e844e960712cc8884b01860605824c3c1c7038207144c388ef010e257a445d12111152bfe3d2883495fb13a457ac57106112b9e3048c8c928f18bc31a894703e12b7e00190a30ef2425c1dc802103ce128408c829702251a3e84b90a307721a3c0f34ab185463022100c0c1000e080403a8aab865e45d212fc61104bd2a9627686d8906f170c561481d81ae131c32984648fdf0b8440e4751820604ba3a7c2c90cb61b1212fc25f0c7d1d362b983530d521cfa3a5c60717c51ce6198872484f309e406946e589f604ba2f0d15f0e4a178435acac30e4d19b609781330332126c24f80d7098e194c29f84688b5713ec36d45a38cda16d22cac3d50bfd12ee28f83ea873f19443e9438b8a82151c233438780f601d413880d0805300a45c9437d80521ce21bac029073d065e0148196869700a48b1430b80520d2a184c0290b550786014838a82f30be417e8f1882bf0c241b6830a805712c41da4029805220dc205859502be168c0bc84cb06ea1ad4326874d0e9600ac68587ef1aa20eec888883109fe2fe40f0402b8c0e00a441b840b08320dd40bc887f214600ac5e08c7080570dd40148179213e1f943a8874b005618bc120883708161d34024823105ca1c0427f837d222634421bec0290e9a1d2c3a8802b0c5e09041ba8179213e1f9411882e50e02149417b8bff096233821bac02902be00ac3a8874d0e9634d46818607213e1f9441b862f08320904631804904620b9417b87010a4a333a0f0c74f0e9a42fc8748281089a19740f040298ea21d2c015862f18ae44041ba838705f21b943a8874b005618bc62b8241106e106420580291a0e316c024887f213e428c3f283b7045a0f2c1198ba118010dd61be838706ea1814649883686fb0df41c383750c0a1d443a5802b0c5e315c1208837083200a43a783bd0bf2319c1e5909f17ea1f9425d8ba086fb0e1c1ba86050ea21d2c015837c86eb1d443a5802b0c5e090441b8419070e31ac3048374950f1b0c0bf4a5f89fe27be20583ec93970fbc42bc40b07d1207e1c18a768f5b04e44f246b5805200ac2da463d952a08aa2d3cb1d163e1b8458c459d87de2c8a1c3c3871ab2181c2d691210b3a169c1de883708160eda2d3c02917a516761c38d590c0e1d043f5802b0ea21d2c2018c47008a08dc11682410c5d0e1e2ce83871a9d1676014802b0ea21d3c2d385a30bf617e410b83dc870f34b46ac8607070e35842d688270782215c1ca43879ab2181c35a8d4f0b5a) (ReplayFast.packedGroup 6 0x141c28181c1036e070c2d4838509ce1b7c42285cf117a227c8af86c50e1218fc52a813913c10bae36e859706e60bbc39f86890b3e0dec39281c7038206dc2d48385038a169c8af895905d6294c49e8b9112f62e3c5c68745063e0b3c2738265086225840a991970f1606440c682f581fa05b409142eb838e07040db82eb05ea207c09b8a7514ee24546598a7292b3071c0db81c3038a277c50089ff11fe25644fe82eb05ea32ce3a282cf09ce0994218878b12c322fc45086c50e1218fa2d3c6dd0b2e0dcc177873f0d12167c1bd87250b9e0bf42d348bb826e14f453b481f8382070c0e28961026e256236fc747059e139c0ea86c68b4f071c0e081b703860714529893d1722277c4bd8b8f0e8a14f416784e70d8e22ec45e8b5719462e3430f8b7f0aca109442242ef8b3e0dec36e8725038e07040db81c30b520e140e282550e86207c6598a53127a2e444ef897b0ace14f4177826504c209645c68a9d0b4e457c2f985f50c462e3c5b78b7f09ce005c217808710a62f5c3b7816d01710bbe0e189df0b3e0dec36e8725172214f418f81c114a6159c1a481c512f6071c49e8743036e16a41c28cbf06d61e2c47291350d12330c5c6915f05de2e3c2f88b6f085e13943c942ef8386277c2cf837b0dba1c945c8853d0dbe07045298567038a25ec0e3893d0e8606dc2738845085e10941774cc3836e1e2c45081c512f6071c49e85a5070210c465187930b9e139c36c8b8e997f07045298567069207144bd81c7127a1d0c2d28381036e0b2c16182cf058e2a745a38b8f167232ec5c68431197e1b6457e86890d462e0c89a8b8509aa228a65fc5cf0bee0e745b7889f09ca211265dc5a9070a32de2f9915e8ecf02f43b78766903f07040e186ed0dc6207a659c1c103861b843d6c7ad14b132be2e581f2913b100c007889d095931262588af694bf0e444108825214643a41db8a5f089d30062a28aaa97e31d7c2274a9f80922a7a5e5c1bd037212cc07b4ab387822aca5b0c1bb037e011402c4b5f906e1cfa58bc10d0aea06c2587c4d70aba163257ec2dd0cea1b6a545c0470001298e2488493061128fe0258000825b04b427784f508c128f61f5843307d9282e00583a886df0bb4277810506de04ba4dfc003230d25fe2bd873e92ab100c1f3494587c6306a1c5c4330caa0e2c32a8b1715fa119a49ac475089d242e2e28aa691df000c03a47598eb22132040c08107c60d8c20c89b086c7071c0e18362919b1cd48c44081838e070404f8080899f001c01c408180920fa41f781c7038626c403e897d01023194634860717b50d8e00680748107011461140818b8623344bf890b141616942cb8945088e133c27f81c3137e020c0e0859f06e62b0c39f852711de0d8c6588cbd194a328430282a521b602041728c4d12aa05821b1c135009a12d422888551006213485190ef06f6167c39281c70382070c88883b9084228f41538b97010224d451f89d116c22d7c19e85650a7a0d8a51ecd131a1228ae30285ac94170e041b982be921723344a284470b4a165c0e081c51216132c08a490b928a23344bf84470b4a165c1c081c10b3e0dcc0e2890b16c9273e0e181c10a4a27160b0893386f60dcc181490b81aa149c5d682bc810725dc0248c6e8103071c0e080831266020451e4083838e0704041808b121525fe4bf89bf838e070404f89b1808a012460c4987896212cc65c497f87d20fbc4a281c70382070c27f807d013e25fa466c80b0b8a23344c0c5bb0b6925fe4be8c4b009231b24bec5a50b2e16a42cf80491795233627f894507d20fbc0e381c30b3e165c22386510a4e233403e89810b6207041bd837312fe25f44aa8b00930334346258cfe92ff19440e081c306f60dcc06a8b0092fb070c1c081c106f60dcc181816100060a540ed820b009225fc62a48cd8ca2071c0e081c306f60dcc181816101aa027c4be8045119923be10581f2919b306461f8c230082111c2d28597038e07040e280ed096613344c388cd11de03bc0418a62919b233460e497f98da313462484b3054623324becc2d008231624bbc1c70382027a4aac1c70382070c0018954928b071c0e081c300922514025804512ee00344aac95500e925de1c0837b070a0dcc5c48521184d25ce1e18bfc92ab0f8c04f494598c214840258c5092630f0c049490f8d9619fa47cc709164523b60e381c1013920760be81a116ce1ee2049c00d01251f3e40482aa84fb159c1a481a2839f0c7c38a419f8832027a049c1c70382070c3e78093121e266c4768a0b183a03740e78a2a82170ce41b54093812624c44a24093983a1f3c0088c2f038e070c08588f9033e037c616827d01262002085c81d021625164d889c4903b207458f8bf0903b30744aa87cf000607040e289b10236067c611894502222004250881c92bb446c1414955906242fc3e78c1d00122fc44d8819f12622516616827d81ba09f2476c1c7038a07dc00a803f17e11f3e0088c2f0006071c0e081c3038a23b44aa895d0216067c4bb89450572308c3e784a1096630cc329846508d646f41db81c70382102c043809f183125a6205809e8f9f2a2c07c80810f46306441887ce928b07140e1895503822574498819f12ee30b4001838106e60afc08884a107722c3c4184931800607040e182e5026e0584613419f8216000c2d28597038e)) (q (ReplayFast.packedGroup 6 0x4dc48a8261002a0c4c0db8743067a0ba43c5836b02da23940aa80bf0b021cc209dc1c1028204dc0e38915103e02d40db81c306f6167c175813b06ba0b0c16782c7148229d45198cbb14e610c41788255041a1a243518a710abe1cbc471884511761c4e3398726841b070409b81c7122a0c4c2d28381041a1b6459688bb14ee173c32b871511a61a865ab8ca285e316942cb838106e61a8436c8b5f165904ee178813a851f0e041b982bc8277050409b82eb038e070448a80b5036e070c1bd859f027609641328a2114e617bc311862114ba299412a8c29085e158c39287311176228a09dc141026e0bac0e381c1122a0c4c40f80b50b4a06dc3c582ab06d6235c40481550bca29741478a33027629d43f786570ce622ec321c71514ed04ee0a0813703820a3c519881f038e24540db82eb06260aac404836b02aa179452e85ef14e61f043c5885b11ae04ec1bd859f0c861c9c32b867b14de14dc386428f836e050409b82eb06260aac404881f01ba0a3c093470d81be01ac58984868c8705041898137016a07040e188bb14ee074438a865b0c2228cc0e487888bdf16a41c285f522bd179600b842f0b4f049c188c16d017d0bae0e087490e8e29cc65d8a74851f07040a08137038e245440f837b0b52167c1c2801714ba0a3c3a4874514e6178453b428f8282070409b881f038e245409d80011052215400b8a5d0026037418980b50b4a06dc0e185a90b3e1e2c155836b10b620243e0812300d61ec41478a6f07220e6469583e10bde17942da8ac30caa1252147c5a90b3e14dc0c0804d08120e3424184b308a1050640f81c7038206dc0e1837b0b3e269447f833b05d628043938657028219cc33889c913ee0c3c16380e109c22f9c17489b3197627f413282ab100e0a3a174c01504c21f3c09341418b3e0dec0e182eb14021c9c0e089a502820cec40f85a9070a27fc29a915f13fa169c3218311061e0ba44dd89c9039226cc2e98d048c87070c0e388ff0862099427382cf0e8e195c0db878b0f220dac45f88a116ce1a9c0aa86c90c8617442e989eb0c7e1c340e181c711fe07044d285a50b52064c05e870f80260f7a386c6070e82181c0e181c711fe09940e089a521ca1fac38689c1045a18ac11b89f3010e03f2386c1a5010a2ecc12245a783860bac500859f06f6309439245358b3e0dec3928503906e1c9a1ecc59706e6202c5af42eb8382070c4d2833b038e23fc40f8707062a0bac4ff82cf09ce0f6438085030b9e14d412c8265138218844fe453589ce0b3c3a281c3070206dc1bd878b117e1b2432b865b052a2722281c2cf09ce0f643a281c3038e23fc0db85a9070a457c4fe826508621e2c1b58155176e44bc46b8707016a140c38986bb1aa6141e32887028a07070c1c285a922be27f42e889eb11ae071c47f843109ce0b3c3a281c1134a02d40db860f0c161ec428187150b1a196432d8193031e1d0407e81230f3e4332281c5a5038616a429a89f707320f6a1ecc7450386071c47f81c1134a02d42cb81b70b520e141b98d5707b21cfc12a85670a06173c8af89fd04ca1922281c1c1038626942b38745038e23fc0db850313fa0994218878b0f2622fc38786c88a0707040e189a50ace1d140e388ff036e1cc446f88e311ca454c3c586c904b21c3c4e088450c4610944f943d98e8a070c0e388ff016a07040db868907b2173c36388b3117e23643c5825904ca27044fe86210e5a09521ecc689016a355c3a281c3038e23fc0db85a9070a457c6a689fd04ca174c308878b136626ec45f874f03922722175c3150e8a1c1c0e081c3134a0cec0e388ff103e02d42d28381036e16a41c282eb0e0209541ec915f0db21b6c4fe86890cae099439688dd11ca467c3c58715058e14d44e4867513ed0f6605a8d570386071c47f81c10a0627f430787b107b2305400b801513d617dc4d943d9838e16a42cf81c50a0e17dc1ec8aa1006d141e0e381c5042e00fa281c1c3038e23fc0e28cbb0be226cc177c03f002a3052175c7070b4a165c1c0837305d61cfc36b864d0e050bae0e081c3134a207c05a81c50d421a7c4e9811501de1cd465e40b58b2e0dcc36e82ef0e7e0bac350869f016a0bf40e081c5022a167c1bd86dd0e4a071c0db81c30b520e14529893d1722277c4bd8b85168e1d1429e831f01ea136c2b082c3068232c43848cb50d96457c5c6826508621e4a05ac6dd0b2e0dcc39f86890b3e0dec39281c1036e071428185090a0e169c4ac87ad0e8a02d409c895b0ee6294426d870b907e217c25f40b58e8a07040e28115038e06dc0e1899911ee27344ee80ef05860d0426d84bf1962218c42e870d232e1e4440b80b50249169e0e081c30e150bae177859f06f61b7439281c103860bac2d3870b828a04fc37389aa8b4f1b742cb83730e7e1a240e381c313c6169c385895b027223dc218842513c2187c4ec470b92b2139c167859f06f61b7439287ad0e8a141c28181c7036e070c2d483850dbe21142e788bd22be1b14385879312c204e447b826513c125860e381c1121a099452a45a78b3e0dec36e87250f5a25642cb83730e7e1a244b085a693c707040e18a570272278a3d6c1c103861eb24b0c1c70386256c09c834511ee26f4218862113c1256e0e381c1121a10c42128a550c3e29324acc1c1038607144a9813912b5169e1af835d06c2) (q (ReplayFast.packedGroup 6 0x70c4cc813b12b216941c084e109b613945278a5114920d7412a816f12c206440c986d90db62bf43518671145228ec3d6831901ba0b1c1a1886c832705bc4b081c114aa05d40e3890d0b9e17dc5048015017e055444f839c832307040e3890d038626642d4859f009a014c3b58a4a82df16a41c2816e82eb07040e3890d0b520e14218842f14aa29240b7c5f122bd04f609d81c1038605044cc8531038e24344ac81b70b520e1442288190b1a23543ee913110ee054c8cb813d14aa457c65d85f11412292413082cb0bc904f609d81c1038605044cc813d0a62071c4868959016a16941c0837b0b52167c31b826502de195c39386db0dae1eb42e785c503a2183c3088a4b0f1205d4527818f14520b1c18e85e5009a1dac524418f8382071c486818f009a02fc00a81c91411063e2d4859f081216ec0e483990bf905d60e081c7121a197c51481c914120054165820282df07040e3890d038626641bd859f039e296439386710ce6293c51482c7062e17943864143917a1b220a0c1c7038604ec09c88f702de278421882650382050c12a87430282156c4ac80b50b4a0e040db837b0b3e1cc447088e316ae0e742e7818d0e4a1eb4297884509ce278c0ba86da831b0dec2cf8c2882eb195c46e919f11c606dc0e1852f0e2a211418c84e1138619d44ed416f8382070c0a182550e8605040e3813b027223dc2ad8959016a16a41c281c522be173c29a87310f5a1c0446f88e311ca14bc6ab915302de278c65d85f105de26ba0b7c1c7038623dc0db82cf09ce1b244228711084a1e2c4ec82590c4626f20a1c141038e070c09d813911ee156c05a85a5070207040db85a9070a050c4f0915f0c42187430f8535137a276405181750f5a0964042842518d231cc3a28735106e31bc36b8c6d13c61af435f8c96828705040e1813b0272256405a85a50b2e0e040e08373038a05bc0a189e305e20d744e6811501de32f439a83108287071c0e1813911ee26f4042843104ca1d240a1855b12b206dc273818d108a205c3fb889f16ce09141ce81a50ba603bc604418d838616940e381c106f616a42cf852f0a5614044f289db0e4e14d40ba86250146319463085d1091e0f6c4eb416f828204ec0e381c3027223dc21887490ab625640db86270c562764043817502de278c178835d139a277407784db030505be273816e82eb070c1bd859f0a5e14ac4f289db02e714e4393416f838e070c47b843104ca1d242d281b70b5221142c6889f02a60e7405e85cf0ba2004c1ef89d68283071c0e1813b027223dc0a18959016a07041af8349032206341a2834104aa26f44e6862105e227844f18431193a00543b189af0faa07ac0f18cfb0e6a0a3a09dc1c1038604ec529816f171a05041a4834504aa188458c4141838604ec4ef81c114a616a41c2816f171a457c29a8383063e14f40e2897b02822e3c27382cf041a071c49e80b5036e05cc12a85670e62238c47288450f16109412c8b7f0c462c620b9c1c7127a070452981b70c42187c58c8b7f04b21594212879282e3263c364416f838a04ec4bd8141171e139c167820d0386277c0e3893d0382294c0db837b0b3e0994218819307061c9c0ba8171062e0c6c0b7817316722ba4694801503922a720bac1c512f6071c49e81c114a6070c1a48191031a0d141a08255193a2c645a383d9002600541698a9c82e3063c21882650f260dac0b8817502aa2edc07e818b0245063e132818e8327099427382cf063e0aac0c7c1950326063c1b58155176e0bd2155c31f0a7a10c413284e7059e1e4c2c68191031a054c07e816d00c90506106813b038a25ec0e189df038e24f40e08a53016a16941c081b706f6167c2c5814105960b0c1638a9d168e2ce465d82f1171a0954218856705561c9c36b87ef07061a245b7853d09ca2042155c1c512f6070c4ef81c114a606dc32b86750ce62e0c1c1853709c23042106c13b0382294c05a81c306f616a42cf83850e921d0c3a28bef171a09541c1915f0c3a1ad20a0c13b0c2a162c0a081c512f6070c4ef81c7127a070452980b50b4a0e040db836b22b60aac5db919f0fb2161454e80150b122e0c10686db0b9e080a2c2c13b0c2a162c0a081c7127a02d465d858508622e3230ac1c114a6070c1a4834104aa0bc45a3458b838604ec4ef81c114a60dec2cf8317063e2ce438983828b0b07144bd81c313be071c49e81c114a616940db836b22b62edc8cf858516de1fbc1068b830a6e138406f8793031e048a2c2cbb702aa13942f2420d8cae19c41c1853d0e2905060e3893d04c2099454e8cbb171904ee05a81c7038206dc0e1881f028204dc1898915027615fc2c5858509c2136c27284e714de29c452e8a75041a0d7412a86150c861e2c1308265141a17bc53946438b4a070416582c7141a28cc33a87ee8c2b16941c081c111ca235c39786890dae195c338864286bb16942cb838106e61a7c188c6d905d72d7c36b420d8382070c19b833d14820bc412a413b8382050409b81c7122a0c4c40f80b5036e070c09d8a0d002a0984165820d04aa0bac539874908620c4419b8a4105e229d42e9835d017e1e3c3ec847886bb0b2c130801502da049c3d58aaf08f10c461658261002a0dac174815506210bae0e381c1122a06dc30f862114ca028c51084250c2a0ce45f28766841b207c16581c70382) (ReplayFast.packedGroup 6 0x296a0b8c59703820dcc37386e314f20556405873e828f295453986e714f9028e0c680a3027602d40e081c302ca0dec2cf81c5028e05bc4b18a6714fa18940aa872682df07042d4838522be187c29a8a6a828f1cd40e081c302ca16941c0837b0e0e1c0c32686d719b205bc30f8a690cb60a5451740a3827602d40e081c302ca0dec2cf81471852102c0e381c10b520e140b8915f0c42028c628817312360224513417386f6167c28141718816071c0e0891702e2288c0a0c0a3028105c62cf837b038229f439381c512c6189c0aac155146a037463d41478e0e1c0420580b50382070c0b285a50702071c39a8cdd0e06193466286d7028e31440518621049e330414782a51485051e0e081c302ca02d466c838103820dec0a3816f0c42289432d8295143905be1c081c106f629ec32d82951469051e1c081c703820dec04489190cb60a54484413b816a07040e18165038e16a41c28999134a23c409d89a722be14d44d586e719c61c04310861f028d04f6120809c8277070c0e381c111e202d40b2837b0b3e04ec4d58725031a04f43138625028f2654051899f02830224628413d8b3e0dec39381c3038207144a881550a72265c4d080e118f504ee31b81c1038626944cc8165016a33542d283810e0e1b9c3088ce313261c0439a870319ba16cc2d8864d0dae33644d4865b0d76265c05dd1c119a102d62d28381038e07040db81c306f6167c0e280b5027602ec0a2813f12a223c409e89a70e9209942188141028e09540c6833d0e4a1cc44d588dd11c223642978315233e2d5c40b8715073a139c32b85cf0db626a20a3c141038604ec05d8145038e070409f88f1027a269c2188749028e06dc1bd859f02de05c40c78ca3113e05cc422418f827602ec0a2813f02de05040e181c7038223c409e89a708621d240a380b50b4a0e040db837b0b3e173c0c786890e6a1c946ab89ab0a5e0c543088819107e1e248cf91530e2a195c36d89a90ba61d3c4c881c9132d063e2e7817102de070c0e081c512a216942cb838106f6167c1b9873f0db226a416785d11336063c0c981738a5e14ac4d581731341064e0b8816f0386071c0e088f1086209943a481c512a206dc1bd859f107e214c404876f16ae049c05f863f0eb61e040c989ab0e4e055429c899701c226820c9c25f0c1e017a0c7c1c3038e070447884310e9216940db837b0b52167c00983e10ec61dc439389ab0a5e0c542d688190c16467c38b41718386071c0e088f10b4a0e042e185cb0b92189c31286d9132a028c4cf89a9011231bc6328c550ba2174c347875682df070c0e081c512a2136c27389a306ba26a20a0c1c3027602ec09f81450382155c4cf855904aa0dec2cf862502820c5418789ab132e1c9c0aac6790b45050605d813b028a04fc0e081c30ab209542ab899f0c56265419c81c512a215544d1835d13520b3c0e388f1027a269c2188265028e06dc89785d121520ed209ec13b017604fc0a281c1038604f42ac855704aa187c4cf413d827602ec0a2813f028204f40e081c30b520e148af853513560c5429787450b9e071c47881c512a202d42d28381036e211441f88d50fba20e438a865702aa266c00b83cf071a05bc4d48cbb0dae00fc2838c1482df195c0e081c30b4a167c32c849f134105560e081c30b520e148af85cf038e23c40e2895102de17bc4d48991002a098423c4141838207140e1895109ca139c4cd816f135104f605d81c10276051409f81c30b520e148af853513560c543a281c711e207144a880b5036e1604212842f133e266c30f862302de09544ca89a9067a09641678648817704ec05a81c7038206dc0e1837b0b52167c1c28959028226644868195027a278c16780bb0b0210c4212842f14aa2934524861f0c46178412a8a1f0f5a0d1c12c831f0c9102ee09d8959027a278c27382cf032a07040e18141133214c40e3890d016a06dc05d82550ab221142c688e302a6465c0aa873106be17940c78a49002a17bc50441558276256409e89e309ce06dc0e081c3028226642988195017609542ac8845113e235447181c7121a02d41bd859f14aa328c0c687310e561c941ad86bb0e2a1eb205dc1950276256409e89e309ce07040e18141133214c40db81710b1a465c0a98845117a0b3c0e3890d0b520e140c98a4d02aa457c31085cf0a6a287c36487ad04b2022432c85e50176293c0c88a4882ab07040a081950276256409e89e309ce070c4cc8531036e05c42c6919702a60b3c0e3890d0b4a16a40aa4193832a04ec4ac813d13c6139c0e081c30282266429881b702e216348cb8153059e071c48685a50b52187c0aac96102aa1794524870f031f465c0a985a682e304ec09e89e30382070c0a080b50b2e0dec2cf83730aaa155c5288a4d0c3e29540b8862502ea1c946ab873f1a9a1eb430886a50ba61e242da81cd141105d639a85a50b2e0dec2cf84cb09a2195406b870302e6119a0b8c141038204ec2ab8a4d0c3e05562e7814112c2070452a813b12b204f44f184e7059e070c4cc8531038e243405a85c30a6a328c3d6889f112e0c7c0aa919f02e2074432c865b0c1e18445278a291496063c3c4413d832a07040a0813b038605d40c9813d0aaa1564528835d04a906560e0814103860dec2d4859f070a1d243a1874514aa095452c915f07b21c9a0c9c1c10282)))) (q (q (ReplayFast.packedGroup 6 0xe5218cc173072d0c5e19885490e490c56247846500060eb2188c47721d90c3e25e83b885eb138c2e886c685e70b6c14a42f184b60e72177c269069e07ac12942e98b5e0ff41d582ab886a0fa2147c5a50b520f7a12fc2cf0d8d095643b87a684071bb4101420d89ce0b3c4bc4203867a1cba0f1c137139106de4378664834b07040e280030221064684f87e5153d06362e18aa682eb10641f64171851631ea05ac38506e61802051c4e71581024e0e18191012608cc0e381708127024c0c883ef06c5024e1bd8093016a07040e18165038e167c051872519c606340ba81a50dce1b844a141a592821bb44a74175816a07040e1816519c6167c1bd8725012633542cb83730e7e06940e3864b02e906962e48093016a07040e1816519aa071c895817599b21c240ba8940831b02d40e081c302ca338c04981c7127a05d617c8cc48147028c0c683ed0126071c05a81c1038605941c0837b0b3e0e141b987350c4a33740ba888712921c9c25887030caa2e1a051c191012607040e18165016a028c0d281b7001a16940e381c30b52012403e8c511992080c4b983dd127106de0e381c311ee3354303822f0fc2223c0db831f0c3506de0e381c311ee14c40e288eb0ab6331411787e7217e0a043b480dd068203bc40e41a58146156c36e8191009a024c05a81c3038e07140db81a511cd06de051855b0dba06441bd804d012602d40e081c302ca071c2cf807d18520fb4664861f036e06962988313034a05fa0dbc33b0ab61b7466a86070702071c0e18373120206dc287886b0eaa068407680f101de23f447a86a9057d06de66a81c703860dec2cf852f0a56241430d88fb0e4e224c33883d9104e240c5d48cd0834b1ee40cac8650a1d06460e081c302ca02d4049838506f608fc66a8c27046e071c48f892703221b7447983130a62028c2ad81c511d20e04287886b0f8605f406e80df123a248c5be82948323071c1bd859f0e4a338c373892c8127024c0b9c3ef07d5024e0e081c302ca02d466a81c702e607040e18165016a335430380a3038e0dec1c28093047e013403e8cc903222ff40d2855b036e181c03f81951792208c3f288730456186c30c819301fa054c43541a5816a07040e1816503222ff466a81c7070a0dec049823f00fa33240268607014616942d481a512e60f745e489eb104621cc30d86190a7a1c641898b6e832307040e18165016a33541c2837b012608fc1f5804d00de181c051837300262c7c660820318a2094c0428a9f0fc2223c30d861904ca10c405f819113822c6418a853d150d06460e081c302ca02d466a8607070a0dec049823f163e33041f5806f0406314454f87e1111e1864218861b0fd243bc009804d0146156c0c881e28407070c0e3807d0b4a16a40e2876d006e085c1ed41e39982181c0e1838506e631441298085223e26f43f08531111e186c30c831f04ca10c40bf86c3017d024e0e081c302ca02d466a80930145073e00b8ae28127024c613804503c606540e741e3808a314404281cfa1f21d2a049c1c70386013403e8073000e024a0dbcc51034b02141d24093999216942d4897307ba024a0cac1c7038204f20c9c52f0dce143a0c8c6e70382070c0b28ce317d20e040db837b070a0dcc383852f0e06143c32686550ca2219466c8b8719ba205c23784a30899063e16582e882ab16dc36585f8828f12c462f41418c0a23e2051c141028e028c2cf837b02aa1c9a0b9c233046e309c0b8c00d00e50556443813b8c4a0fb205dc2cf09ce45f2051c13b01760c4c0a387290282028c0e081c302ca02d466a8be90b4a0e040db81c50e6a337438185b30b62195432686d719b2055466886bb0c7618e453a8965150214c4305887f11561a5461e83370586155426d879282ab33641898637038e07040e285cf0bf205bc0aa8a7512ca28dc48c853101ba328c609817c82df0e041bd829482ab071c0e081c502aa29dc48d89671472328c06e889f0f8205420aac5a50382167c307865b0cb228b48a18a308177051c0a080a30c6e07040e18165016a33542d283810e6a33740aa8a590e0618442d985b10c9a284c36b8cd914ae196c35d80bb145105560a081470e6a07040e3890d014604ec05a81c302ca16941c0837b0b3e1c9c37a853519a21b6452b85d10ba62924504816f184e014c0aa8a4a82df16940e381c30b5201f41ed41558382071c48685a90b3e013402881910812284c2de81c90d05051e0c681418382070c0b280b519c633540a3870919b2165c1b9814102de294c50f86e102aa296a0b7c59703820dcc37386e3144229e40aac73f0c4e314a0a0c1c10386059405a8ce319aa051c3848cd90b2e071c1b9816f0dce1b8c48a8a7902821cfc0aa8a6482df07040e18165016a338c66a81470e1233642cb81c706e6294c48686e10282296c526873f02ab189462941478382070c0b280b519aa338c302859f06f61c94051813b17d229dc52c85310dda0c4c541814705e607040e3891b04ca06dc1b587c102fe01440298b22828f07140e0896705860b3c52282f11501050612081c70382102c0a040a3816a07040e18165038e0dec2cf80a30e4a338c0a3815514ee296448d86ed1506188430f816f0282289a0aac3850b5207042cf837b01461c9405a81c302ca338c0a3915f19aa165c1b9870919b205c452986e102aa) (ReplayFast.packedGroup 6 0x162c1d484770c0e430c1888a8f05f213fc25883ff1fc1162e3e78fdc8b031f3c78d43ff8cf23f7a1d4c607164d0c2e7f082f7207903262e085bf0b760324033830b1f323e5c7cd84770c0e16b44288a8f06224484447886f096213fc7ce83ed07d619e420583ef1f3e0edc38486170cc10c2e32f85bf0b76032403384b3056222c42d6860720ba4194304847720d21d6420588fb04da1ca461e90668193032425684030cb2102c1f584ff0616181c787430b800621fc87690a308d60ea2158c4b302e74484877863b10b903260338f091e8e12cc3038648811f029c047406780ce11d4408840b0c720ffc033881108ea032418c85bb08321ec2064c0671022102c23a817305620f0c2c084b109420ffc18c830b01aa16ec6688fef1fd636ec30280c91fe105ce1ff817300ce11d42dd86a31f510ffe0338811081611d431c817300ce20442df85bb1f5603547f6830b08323bd2185c475008e2a2c15bd10710aa0fbc336893482e71f64033c06707d20ffc20283ef07da18442df85bb056e0f040b942b78a6a3d62033c40b00ce0adc1e0830b08e60ac2185c5bf08323a9215bc0670b76106475042b1876e20c452f90e90b15019e03383e907fe10141f783ed05620f04308817382e611cc52f41738b7e242409a85bf1ebe16ec22388fb0ada149c39a8f650962181c5594067888e16fc30882b10782102c1db817301b6428c43f83c108160edc41890e9105642e403f85bf056e13fc1f1844f22220d8c0338473094212c47af8f650c0a03247b342b78b7e0fac1f7839108e6181c7af4173905642e4851813501aa2424239887f072223e40b942b18b76184448040c98b7e000c39a835d0bc20ac415b83e30a2a08ec03b807b01920c2c8ba46118e2a1842491c40b10b918462df85bb0c223d6248dc7350c5d246678380d51e3123e6787860511f1245e17b822e922b07dc5da490d8a12181487649099e2203547914905878223a623a88e90c4d240e17c822e920323d47ab804710bd0b0e07b80fb0586049a47fc00111fb20d442a864291f716bc61048f99e06149478a48f78966443c3ee48f59e1a035478f48eb97be2f22474c40b0b45224e08d8892877f181c43f43a9877e0ea2033c00307d60fa4038843901a20e1c1bc815900cd239e15c81f291af0fb42058be080e3000c460807700ea0cbc03846af88ea1aba469c28b01d1230600183eb02b201d22a2c04b1d710806060800307d6151410048bf87862dca45dc47507291f861e184730fc122861e183b6912f11fc83c4893878631c243cc28d10b921de23b8bf090db1eb401b486380961caa2a2c54500e9217e30390b084db16bc39a826d1199217625983ba90970fbc599483980963fb23acc4b30eb231d2411c40b0c4d207e1f690b50182027c2b7881d86aa06c238ac4b307821f7438a882b07de2c52408c4750b45201e20c84ac8cb312cc2568403081619641f547f78ebe31d23f7c477151d1f861ca91bb0fbb12cc1dc47cf8c0e28fc3a04071a2ea01c43e747d988ea17f2033d17500ce1f3e2a283ea8f63181c77947ad825604bc27c803a8f4f13a424b478f8b1e1664266477380e601dc2a791748edb01cc4dc807a8ecf070c0e380728d7b0f0435e471386560ca4389837906560ca406880728ea31c24378474f8c1221423a5c3c118691a3e2d885af0d1d1d16870844c8e73012c17b90ba8e570f0c589471587d60fa427f840b08a244341da471380f610fc039460f87fe183a388c1f5140e07c20f1caab00ed051635d88ac827304e40a28997027e28ca0a2c14503c504e64e18b39027228a2387c32522e91c3617b82808dcf0fb451e8af48dcb166c2d0849e8dc31cd437e46df966e28a4078897085ab0b5409746c3956e44d2185c5b106660c2c37f46bf8a861c8a35ec3c31b191ad620586388d5f0f0458283948d4b0e5c2c5c58b089d1a8e30383188d2b2634332468f8e6a1aba18cc5ad104e0c62260c5b10b5e0ae439a835d03e61abc26085ed05c21b6a18cc319062119e639a85e08ceb12c4547431989fe0c622fbc53f0a8e0faa2c2c5f70b0a3bb22fbc4730bed19ce1128ab88cdb13fc1f5465f881e0ffc1f4465b8232008232cc4ff2221192686285ad21d24484321c3bb0c77102c55483ec8c730f04313cbdf0729188e30385ac8a7b0f0c8df438b8a3e12ec1c583ec893b4484413853c893712742cc849a8c2b12cc55945e18b6217841f5461188e617f2307c4050611180629380928bfb12cc2c045fb85f6142487845f788fe3a7a2f7c7350bcb147c25d85e1880a2cc22d5c6092161169e30486071df5168e1f483ed07de13fc58e453587d214d41f64595a1da21f42c5c4ff02e5161623984751d491606226884d1096428c85c853d872e272c1dd453589fe0fbc625452f80962302051c1bd014508360de820c817706f405d418f837e063a283c5b30bf5140e27a866c8a03156443c4479837a1b7a237c421161d032e0658b1f17b10f8660d83e886fb024c1be425d89ca0972032c74700c90c56327831487b316e42ca425f89ce097a0aac5c502a90e9616a8750870708dc3a5435f8b762dc21aec651226d074629e81d086b70d4458b435986b225fa1a4cb1f18d50d1e17185aa84f3111413c434585c61b921a1c54d0e710d062e08bd2863f1a3c2ee431d969a12c4546431b879a)) (q (ReplayFast.packedGroup 6 0x1c406c87631002170410f90b10c0e1abc0478fda843f17042df80710ec61fa42c580d900ce168c10f894920c9183611b822e8b1716fc2dd858b00ce00044a088291cd2412479c894f2095162e2df85bb00e20364033800122061d8c4a088290efe20042c5860d05161c34415460d9fda3a2c30690848b1716ec03880d701b2019c7ab8e2707ea2f243d4407180e2019c2c58045128616ec74087591cfd162e038890d0b82162a486c9411219253e1fa8b9492930bdc49cc2370d4524362dd894f121a01c44a48938929f01c403385bb128239fa4a4c3f520e1250e2e08e72928300041d449399e9a24b623f91068fdb1fb4187490d80ce01c44868939125a0ea449ec045000124e62df85c120ad24b62df85bb20e524362df8e828f071e0c02f49019f4a03547f348fb9f4603547f248c78232231a47ccf8b01aa3f2a46bcf0b01aa3c7246ace6701ae38ca465c40b1681231e1de803c9183391445dc0d91ccd224e1f784ba90eb1e0402f40718b8201c242bc7350e0920862e08e348ebb100459847178b823992357c5c11e8d18462e090368b4717047ee449b8b82391a10fc5c11cf101c610f844700e2019c18cce650a6a40da10fc5bb043e111c03885bf0b46204420586390b46412c3088318843f16fc24d8447008a01c479c8f3d220a087a2d1c4750b4518360b6823707ea017a24dc5bb00ce111c038849a8b4711cc79e45818086000224dce2108ea39a40bbc3c10c1901c62df85c100e205dc02285c10b7e17bc24d85358c0e1ad224dcf991e8e419406a847705161d747ed417780ce39e473b86070b5a0ac471a80d50b022c9c72340718a6a17042df85bb00ce126c35a86070c1221bc42b85a3081621d444783c10d5e0e5427f882107d628f48518409076a14a42cc854d0a9e12ac1ed89e9174605b40bb80710e2d223e20c8ef290eb106475146b5808a42c229ac5bf0b76019c41185a30d6a14d23aec2f7219a0a043cb87f88cf3012c33c47518c0a1d743a8486f88ea11cc7af4857808219e2425c83d11a920e6139915e904711d42398e2a8c1b208c408453580ce16fc745853508e63a242fe8e3901aa389c725860d0c4520962e0905c8cf3441c00083ef10aa19b65a183ea8cb3035478b46238832384a2f7c4b311fd17861e088ba8b3b0fd4594421f88e62ec20cac0430ec501c60ca88ca80cf170410f807100ce03647e4804b10be40da033c21f00e2019c819421f80e216fc10f859d0bc2012c17b876321622004303828105163d1a2f0c0d701b216c47b78fdb1e36181c14590c3016e0be41538fe10bde3f7a2cec21f01b201c42df8fdd0f9e419210fc0710b7e019c82b90550c0e1d0410f8a3f1fad087e30385ad0b623d0c861876305ca0be410f905b0a4a1c0c1f587070b39162e858860720a912764008280811f0a2c3864071811e127403880d90782162c3ac8fce84031c245d1407180e2023c06c849d0b7e16ec79c8fcd1dae412c025847f0002441c41483ef117e08046ec4071811e12742df8b0d105201c42e783c10cda2dcc33c407180921d5c3c280d701b216ec3368f391f9a3e3423f818b220e0fbc038408f80ce12742df85bb011e0f048218f3708fe0e5441386232081023e033903e80e30fa4038840b011d12762f08659093a20923d4c5bb1e3e0bdc3d4449d81b212741e08661107211fc14583951052200c1408227000120e6303858b1e41127606b80d90b76127430386091de61ec4844449da18a1e6c3a085ad147e3c7c7b8847f051603a424e80f3016d209632c80d90b7e20941e087590b163fca412c5bf0b76196406c90851072217a3d8c51f02e919662f087b10b76019c32c88250782162c3ac8fe4904b3f8c3e790708cb3019c32c83c1109611fc145839510522094413880310ea16b413f86631526181c30482970d7241ec347907c90971d647a7465981aa019c77490711e9a3e84303847f0516224c6f480c10cb223023d8c5bf0b76019c83990790eb3181c330458b809628fc2c546618b5a0c461e09121104e0c422f0c5bb0eb2178433047a98b7616bc7ab8f0d1b3e181c3d887a91e59178602480d70b5e2c343b188290fd2200441582f70bc20a04141828b052e3d5c7868607054642b44638f2c90571d8c40080d9105611fc1458395072e0a041e083ef05f212ec7f8482b90be3c82330c7590b7e012406b80d900fe16ec2d780030ec61d6c3f487b310560bdc2f090851f56181c0c5911f215a08bc0a48661048208cc0b5824917e61db2415c85f1fe51ec65f9820917751d663ac806700922c3441487b122321e6c2dd800308fe0a2c45f8395220e03ac07483bd195a0fbc0b58119007a073403d47b190be3d3a3acc5bf00ce17ec83c46a38c0e08ba33cc0d91e72178478c466d81b2412c2f08fd08cc3036481085e11f85196642585ac8c1b011c23f828b151642c488388a90c1a1992324c52507d9185e1e08b128c23181c82445fb8c0e012485845e18782011c545858b962620d41ffc3ef10ae0eda1d4c3c1106a20a4188c3b713962ca2064c51f07de235a033c067019203542df85c106223d1c7ed903720ca11dc14582f721e217ec14084ff20d220048778c490cf2419a188c5c10b7e032406a806707523cd481c8fc908ee2434303903d06222a3c27f84b10cf240ea1d4c0c90b8216fc06a80670b02) (q (ReplayFast.packedGroup 6 0x12c40a3c46d102100f632c8811081611d40a38659011605dc4b986071446196401e881100ce05cc4b98607056e0124482888e8e8b0a9455a4659807a05dc04580670e8a196464785cb13d6279444384b1129a2424418847315791d160bb808b007a019c001860113d61a9615284b111fe08944e44679878241320bbc7cf02ed19ce1e0904882ef19e40bb8f3a8c7b2e044fa813714d905de02582b702ed18e627f89348c4f012c88d8b2a88db102c62f417782ee11b22ffc3c1169a17f64188835217e11c68728b58825312c4094446d80ce000c4f1803d00ce0d861cf8f6082ef12c40bb42c386e20c02158c855105211cc352422780ce0e7c01e408b8fb2022c11384b3007a019c15885fd0e2a23fc3ea84731e7205cc79f86731e52171c5618f3c844f1f641b0846d058612cc01e85fd0e2a23fc1588473100211c41138b9688e33d6c7b28bad1e6111b63ec8067007a323c0b983610e2a3cb21b0c2c3054612cc11288fe858712cc3d4808b896617fc01e86dd151e43142d690b108e211b43d190e922422f2c228885d0fba155c21083c30a1e21ac43291970eaa205c16183610116068a110c2a310fe42c48609097044207a22ffc4b302ef012c47f41738b8a44f201eca3502e61d142ff89f708ea019c001803d0fc228dc0bb88b88bff338c06a8cbc825318f4226884d10aa425c401827b16d500f651a81730e8a27dc23a8811081618e451a81730e8a019c4fb847513c2000c2058627077a0f0c2ff80d51fe2370c10b803d03b62fb408c8129050a0a54074880b0f3a28b47fd45ff80063ebc6d88217007a0d142e185fe91733ebc06a8ff08fc33e1c06a8fc68e8b05cc3a287d91e811d163ec817311723ccc38a80ed02e6019c0018f5d0b8e28843a2880b0fc23d9a45cc06700060a8c513474584ce30544e946b18fca42fc45c427b850a09ec4e0463d89621d1486344a5894a0a1414087fb0ffa425c3f2863d03c912960ed81dd03ee08cc25281e487ff076c0ee8207047505ce5198609146a05cc2d6912112320be450083ff13d612c452286b087ff18242d69121101623d41e083ff17b505ce259860902e616b2500ca3514022422522c4ff174a0fb2520c3bd0fb9274e4e982671bed28d651a8a411e8211d440884191db62a2c51c4a41946a019c33c8a40948712c422642b788ea000415b4a41800626bc51dc6071ec528e641488550d491f362e487cc946f171c4e949a78c961b2c33e4775a17e1dd44d382809443171c51049a7934e1bc20cec04b033928d602585aa946718244b94a279372289c112c227044a4352518c4ff029928be14281f72195289e0338003144e4462516c80116d527de4fb8f1494530114883496185ee0a944b04a27a17e2c445584a25823603e2511cff501aa3ec2510c003177d287e10581d893cb000c4f282670cb11fc630482f90fe11806033839e860b0dcc2cf837b060a1802506c28b141928764018a0d85f20a02504c827063511660258458940f0a8c153901a940311cc2ca49ff9eaa036479349fd9ea6035c78940fb808e062c07d911893ef03547934965808e062c4b2911893e73f4c06a8f9093d73c9406a8f1281f71e8c07d49d78fd2275a4f4c59b0b2610ec29383e693cb365406a8d9693c7181c4d74267963e099a4efc64b13bd27867c980d51fa9277e365868293b31b2c35643178d060c5c33f471b8d0619fc38d849693af2004297426797f22fcc1048ba103e6076c133834f05a207824e9cb4b0416076c63381d8939b0a2c60b49c9854a26ce43f80b7212e26ca4e0c84103cd00a616880289373439c4dc49bd8a9a10224ddc29303b926e615180b713672d6c0f346eb8e821fac37549afa13e1d043f288030a5d26ae32985b4934f1c1c4d349a98caa16d24d3c2850d09269615190b28cf311d433c49a388a243f41c949a185ca0a0a4cfc2a31511266e1908294932f012c17b895d854625724caced501b23ada4c8c11b01d1263e8738ab4931b05ac075497f8a4a0faa4bdc5250e0925e602183f502da1e0c1cb497388ea16524b3c2f9050525963da814e913712d4153889b1075258e1a78252915b1aec25a88ac92c3090c86a46eb85ee168c37590ac92b73e2406b903292b33e3c06b904092a311dc22748f991f2036406b8f6c929f3cdc06b8f069293036478c48258b7620924a1c0d901aa3e524a0cf0501ae3caa32cc6591e09240648080d71ee9245e06a8fdc921b3f5c06b8f6e91f7415406c8fda91af3cac06c8f1690573c7c06c8f4c8f5311d454747178e2e036406b8f708e2f3f8c06a8fa08d5f06ec0de80e48b47012c48b43a984be2ee4092421f91f6036406b8f728403454c12f407180e2235c06b8f0280e304d406c88d680cf019c03880d9043e0ea42d182010e2e010c2e08fc88d1f01140258e448b473f3c0218e6a84030e341d4821f00e2019c2d180431c4216ec2df8e691cda0f0423f862708160fb41f485130a3e115c35f8409040239c22d1c38d075201c406c80671e3216ec2df8fcd1fa20f0423f862708160fb41f485130a3e115c35f84091faa080621d82008753087c03880d900ce0114025849b0b7616fc72683a91c9d162e2e08e76875301c406c80671c9638741d4831108fe0a2c40188a70b5a198c549827f0c0a1ae472882970d1e394a10fc58b043e217c308421f8b16) (ReplayFast.packedGroup 6 0x33fc38d81a50942320c23a875f08950e5e2d285a9072d1c6e0e381c300df1d9c0378074816b043c66284cf1a0213fc0e081c5185a02d467f803d0b0221545238450816b043c61684cf0f0e043c616837b070a08fc00885c107020dec0ee8295021e33140e381c114ae320c0b680b5013a18a404f40b58382070c4c981c711e6316405a80851369133e08784cf0e3630b23c3c2371a111c6e0878cc50a3e344c17e8cc5010213fc355cc830c0305343d9875a899f05c40878cff08b70e8c0378362874700343b3439787ba24c20b8c1c7038601f2088c37b06e6147c267410f8b5216941cb8171021e0f6c22d83a3149a180404080d702210e8e0e381c5007104460e081c50746044222dc601034a12841cb810f010200245268890821f18040b886ab034a043c22d85c713011aae5b181708d5316ec50f460391121fea300c17106f60dcc267c0930a460c021d1c4a11121043e0b880d7070207041b981c5034a2a440874397a19e05c215ec3a308cd0246048878703c905c60b882bd1a6e16941c0837b0b3e126414a8c890516133c0b880d5057a07040e2810f052e1fcc1cb417182e2180406a8067060b0e7c182460182e207040e2810f0c020c1408886a9052e128430182bd0b3e0ed40408b308c0307040e28974876b462c3b184ff100226840494171857a16942cb81c10b3e071426581a5022a0a5c52c80d500ce12640b8840b0d5600f438d8d5b1a4612c41d683bd076a20c485f90e905062924300471b8d56167c2d284990e360a0c4f382e5190e024c1f183ae8e370dec1b9880121de25c430046ab86f60e0414a859f0b4a126469b892f191105c615e85a5038a07042cb84cb022a296406a8297038e027c0b88ccd18c234dc64489e7187220020b8c1c5038216942cb84cb022a296406a8297034a0af41f483ed09fe18040b881c703860dec14186ab100201f43b990ef0bf6180468b417190aa200c13f82f702e23362355c38106f60e141b9828310021edc8778601199a2e240a68c888c03114422784b11ab611dc64c42bd857a035452c82bd01aa27142df839e857b0c143008a5b0c020af42e58a568c030c143008a590b7e07040e283050c02043c08886ab227918060338601175a05cc15ec5a50b2e0e040e08373038a132c15e81148c03169403380030c9a165c1c081c7038216a40e283db0072293430084cb0db2045438d8297050a09fc3fd88012146209c52e803d1a5e34cc594859d07de23bc6194a5d9a2e2d346934a5b8b7a0e7a52cc5a50b2e07040e28b64948f128408849c7846e1da24bac10f02220a5c25081c1038625d40e081c310aa200c14182e502c125d622884ff02c525c627f8a46925f0a2c267cccd03860dec1b981c506020bdc4b88b3501be270a1cbcd170b4a0e040e381c306f6167c0e28d37092a322414a89e7051611fc40089c7125e25d44138397072a014c1de80171866133c60349c5860a07040e189c494af1dc4182c5970609295625984bd1a75294e120909a949b293468d83cb1805294654f90991569293e27f918a926703540b145238382070c1bd837301b2148c58048ef838e070c47746e18ca21b822fdc37b070a01bc11f45a3985a308c61382f712c907361f78b1280df073403782330382070c1bd83730bf6168c04989030a460c02481c9330125168e119851f0a42020452790f9120606742d186071aad240e66a8ce30c0e240a527ccc51a261bee87c819c8bf7117c002803d19de318469986070321117e0e381c1033d07360e381c1039a093c04e41cd80de0734002803d1a6617ec63041cd839a02d4037800500ce117c2da41cd8df616bc0e681f0949b0f041e18c0a8df716a41c286fb14972d2c8af46fb86f60dcc2e586310c5e16d41f180930df60c0a524c4ff05ca024a22fc37b06e6036422f8a478602024a0bbc5bb02ed29161378218946f151c24c44af988e1b6201fc5c10022083c257803e946728cc0974a3595fe0ee2519c4ef09ea1192517c4eb07b528b613a80d2945307240e68684944f16ec5234a2389d215241844a218ac61d0c132914e8a5b14b4500c81910ce143a447c39d180a1cc234bc4490a1919ae15d82bf0b9a07c207fc0ff0009152e1378bce895f09c40ec41878656061a173c32b0a950a7e022875685331734102c247040908a64559097214612c41528697169907e61218049015206443b1875b111e1f543f484af156a0794114866b011a0a6414f81f905ee0b9c2b2836b0f9606824fbc3f5145127d60088c628dcf17dc37349f3a2ba149a31ec4770c7927ae31a86330b86457a4f4c37922e92796327846693c309fc3fd90a3061d274e27b86d493931934342867d09ee0b7436c49c18b660fac23384690a8e1b9e27486e6934f0f2c0ab453f8a7e13a42b48308923324641d649a5947a460c1f64943972610040cb83ec92330ebc5c984669173100c1d54221854622e4112822087ff00341ff490f886a27a2283c5b10a0d24364a1890c8bcb19542f2408b8b6e022a0cec609033924262db89a688b3182422c43158b7a0c5247ac51d07d922e6858888f92ba088c4d247e183ba28bc0ec40e78f36039a3ecc4751e611f3e303902a8f53181c6fe465987de102c1f242278b7628da0bbc217028f00240ed408b8c96243a01ec03d02ee022c11389f30962246423a814688db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x438c67f406f80a20f8c0408d1f0b520e1400687670c0e08cc0378c5d03221d8c67587e90b9608b41208a4b0c6101be0408a5311d90146041836300a20dec1c2804d047d0146041806f12fe332402f8051031631744bb83eb0976102c27f8b031a2d014604181c7038601e40288c2e80ab017c88c87b500a9020e02f837b070a0534026808302ba062c11f805082bb01bc25d806f12fe020c0a6804107020dec1c28373170e000442a815d18f611d4226415d8966017a041c14d00de25fc02f838106f60e141b9815d07d6011425d84ff01062e1a0aec06f097605746468c6082bb017c25983eb09fe0534021918a829b01bc22d897f184e017c1c0837b070a0dcc025814d183225dc25d840b02ba2e220a6c97f184e0e041bd838506e62a2c42a83eb09fe147c5c489351839015e00a808c80a301440a6405583160524524808a80a3071c0e081c300aa2674028891080ab071c0e081c300ae0154478414d838e07040e18a151326014c483414b8b56338a09eccc905fa34aa045c18b0295020e259918a80df16941c0837b0b3e0dcc181806f01060a5424f808b029a06540e181c502e204f466c8c9502da276c4a980e1138504f60b8813d033a31ea09ec1c3027a326c0b6847f13b506560e18d231992321c145817102da270a0a6c363011601bc2d2859f093e0dec1c0829501060dcc181819508b6053461f4195838e070c63d8c1d193601e411985a28117022c496414d8462311209ec1951819020e045892d00de16942cf849f06f60e0414a8c8319fe343423f81a51a260dcc1818cc5051e0bf4041408b80de0dec1b9830301260e0400188ef0116036422e8457052a04f4033814d1a1a344c6168cc5190611fc17e808316f105360a68c7b193622bc2d1414d812613fc02f81c1038a05c436f828b19b2357c61f814d0c121edc4eb413d86f60e04045829506e60c0c049845d01b2017c0e081c519fe348c643817105161b7a045c37b06e60c0c2d283810b3e12540458295072e348c6958d17190e0be423b813c872f00f469b8d3f191208c617c819d88fe04f61458b3480df0dec1b9830307020e1403789c511de022c09e8b89007a30ba09ec093010204f41198231007a067469f42319a56067617c8609217504f60ce8d2b05f204f20cec03d1a7e0be41188d3281171c6c67f406f80de24b41bd83730606067414780930102071c0e181710116309c67180790c1242f2045c08b06c70d8c617408b838e070c0458c45099e01d41cb8c148117017c327809309fe071c0e186090b4608cc03c85fb100223244b38b9705021bcc37882970546310c14287290e0e30ac2e6808b0d6e30dc2508ab28bf702043b145a38126020437d428f86f60dcc18180930102071c0e18d13185a331403c82330df506761bd83730606024c04084ff033a344c66282fd0d5506760b8819d199201341bd8385047e08c466a419d82e2024c27f828f1a5604f4119819d0fd2321c3db814c851f05c404984ff009a02041bd8385047e08c43008c9084630fd411b8ae4827b017c04980810382071468f8d2b0c0a08dc3b48a1301de25b2037c5bf06f60dcc181809308ae0364477864f010213fc05a81c7038201bc6168c27188a0bdc30487750b461f9c60c813d046101be1bd83730606024c22e80d900be07040e181c5051e320c6898cc502da0bf4037428f8126115c06c864f010213fc02f81c7038205c414786090eea1f9c1178231046e090404e8c6912ca3352147c171010213fc6718601193505c617b82f919c5020e0e381c31276014c4ed406f92a6266407889dc80bf05c405a805f07de01bc65a8083091e0e6a041c0b502e2020c655911921d2017c1f7828f08d619b2147c05f07de0e6a0b8c0b502e2308c02f8987195105be1e081568107017c1f781c70386020c0268075001e25c2041c0b50105017e05a8171010602d40b88c2312ea31341478ca902de230c5fd806f196a2db42df80092232440c3e68c7721d21dfc479805f0bf605b464f852307d618e4655416f816a05c40b7428f816a01bc65a85bd00221f34444823303ba23cc2e58b1f0d5216d4337828f075923ce05a8ca5194223cc3f04889816a01bc65a85bd0f9a32e4008817118460004881883510aa1dfc02f8981195622245308b4c930302d40378cb50b7a05c4611864f091e26142908b3c92eb02d40e381c1013a09040b889811845133e0038975099d05c60e181c700fa05c20b7c16f184526063b187e9070632c2496c1c10386273c0b1416f846e32c2037c06f0cae05ba0b8c0b508b632a2037c06f0a4605c20d2c1c3038a2cec4f680dd130505c64d08171016a32a44c08cab007a2c7427f81a480df02d40b88ca900de268463b8c9f008624b24d0c0b502e232a4037898787ea32c24c0c0b502e232a423f8c7680df02d40b88ca9038e070c611897100dd25d62fd876692e302d46118ca9000e0e5c5fd4171816a25c40b88c2292e301341bd83850b8200444d64933877a206a498c0b5199231744b28ca8925f01041fa8b1291e702d465c8ca1054a3292444c0b5130e295465547f3816a327c25e8cdc8f0f429c0f2471b807a3402267c1c70386001c03a41a58382070c0b1410f809a102205ac0b5012607040e1837b06e624cc18040b5816a03544e740b5810213fc08781c70386133c68080b500fa) (ReplayFast.packedGroup 6 0x115c2a683a3081109ae198832d06f21074213842d159e2b640dcc54d16d22aec204412b8b4213ec27c84ef01a62b6c5668ad5005e1d1c542846f059a2b443c8826b04ae2b12042cacb067604dc0dc8377061a0de40d081a301da01fc097812b068a00b42d084d309f22b6c56a8acd0e8e03d45648085123a00bc0678a85009a0b342eb817f0f7a1f043e1915306d611bc363825715a21a2c562862b15b902163a3807f15960cec09b81b9061a02142178ac5103244c40bf80ab0f260b341778a8488bb109c40c913102fe0134029845b819e247222bc0dd01c62b3c3e38b67226205fc02680d30062282c5668427071e1374665881681bb03744b580df15a5037607180dd12dd10c6042825901790b2626f82c8830706e421280870aca060a1ffc9bf19b50b8e27d82e30dad0f86348872e876b06f4273884485d71a7c276857305d50d8e2188362874711ac1de800b0ec90d3e033800485d70bac552432186420d3402a4029869e00a21cbc48900bd020604083ea8723100c087438b851a2d321c2c2a9097a03e21c0c43914590dee21a805e86eb0f046ea43739f0a12c47be42c98cba0b24362436786e60d9c437889686e7415483284771e8d0d9e7a3886f1e9d0d7e1af8e7105ee394a1afc2fd05f239121a5c557083e14b2184c0d10612025c04c8a0e8613285c04a8ac68217096c08541cf89a616442d081bd0942073c06e80df15ae2b2c5698acd15b2155409f84f30e92163441f8adb0f86465c8a982cf02fe0bd40268309097a04920e7c4d30b420d2c1b38013039e2c1c1af874901a2034c02688810ac2157450d809715f1073e00984d30b4206f42aa837310f6163402687c301a605440e7891e86e71d245758b09027e13cc57d8c7d0892322c06c816686cf134c0de83730aaa0dd42c6874906ce2bac09f80ae86eb1f0c8cb8151024e0b1c565437389a616440de8ae915ae2bbc58382c70e9202bc0938135026e1eac8cb87890ede11bc0d98af900fe025c493836384ca02f21a5c4d3037a1d1c167834b024e2edc40488bd107e15545778b07096e0bd21a5c7470d72128426985910b42004c184804d110221ec2b0855d14360d7c57c809701a10c260de801301a60c241a5835f0a6215541b18747103244c41b980dd159a005c48e437380ca03b4078817d026a06c43c4436395e6005c495435f95de005c493434b86962bc421889208697005c216892886132bb400b8924860f019c2da43058ff6213450143038aa20ccc8ba42c18ca2215a15ec3d107550a76327848f00a10a5627484ca851f0f041c8405180a2119212ec65f0a2a017a028c051123100a6028802884770144511423180a21b9a116c0511349089e02889c083c3014429f41c780a2250a0e2c05107fd070e0288226838301441c541a580a2183a0cfc05114c50676028889c832f014411d414d80a2329a0a5c051128904460288b92821f01441f040b580a20dd2049c051032d0206028834a80fb01448c1405f80a20c2202ac1e100a301440e181c700fa0154291805f05ca024c27f85250102052c17c8d3e80bf0154291810f0ec61fa405a811100be043c000883500aa12cc0a689230c91044608789391a6502d602a805f022230cc08780b50b4a165c0e081c3038a12cc2668763100206742928165185a0b943fb83b50502307407187da833b0444619805f096605360878a4f1205052e02f84b3021e462a040c10f00be340425980808223148c02a410f838601440e3807d08be26c207dc5c10ba902068c58d0080ab01540878051038e070c1bd837300fa02046b18cdd1886010c3ad87b319320c1c04982fd1461020602f808100a2070c0e3807d00aa0dec1b984bd00961d8c44883bd060e024c27f80fb02220e042d2810f016a165c26880510b3e01541b9837b060e024c29383150dae017c3b188b10382070c0e28c9b1abe05b44ab87db13a2046c41d82c1163e0d7c6fb411180aa167c1bd87250ec604445158c908223165c1b9810f00aa1cfc2d280b509a2070c0b6860113f61b8c4fc40fb988a28ac61d408180a2070c0e3807d184e01140a58055821e01543f980510386071c03e8081022223fc6664055821e0154088805f00a2070c0e3807d0102070452a89692155015602881c3038e01f4040810f0b4a02d42cb84d1034a067402f818b00a2070c0e3807d0382071454584bd00aa2154855889101f6257c205829d033e08b40b680df089a0532116c1c1038e244c0e2895f06f60e1412e823f1431067602881c3038e01f4040810f0339069602f80510386071c03e8081021e31bc25e80012156102c0cf88fd18c1067e28f83ec833b310c6378c9902da01520cac28513a90206025808082e31954230415d8ee21c9a0a6c0510702071c0e1837b070a0dcc03e8b88821f01442e083050ca6043a09ec0030579043e02885c10fa501be2e0913c80a3014403785a90b3e116c20440ef823644643cd80e4810700245134081808a309a037c06f038e07040cf897c80df167c2d4805108121d6c3f28d1f00de13fc04982e5074608cc351406f80de345c0888903010631740378d170a463324040851f11da1d8c69582410fd21162041c06f1a2e01fc291893105ca04f428f809280df167c2d48051021e30bc037809305ca111c02f80b50b4a165c0e081c5099a12cc4c48a7101de)) (q (ReplayFast.packedGroup 6 0x2563de87c1226220241b58819020e0ce42ae8a11158a026c568407b89f225ac00a8a85002613dc56d82cf09d62b5422b84d303021ee43de87bf0d4e20243b7812301fa03cc56c8ac90bea0b4c10c8ac503be0ce412c8244804f0ccc198832d136e06ec1938acb061a0de41b682df12d6009c2c884d309ee13ac22b8adb15aa1d1c167807b0026034c068804d03021ef43e087c31012041c5088095012e2b145688339021615741b58ad90b1a095c20f8a85159e17d45b4407b859e1d1c0578883026a04dc026812b1422034c04a81b100662b140768a850672095c1064027865a0cc416f896b00620ccc4db8327061a0de402f80270472034c03f801300662a1416581af00f603720d7cacb136e0494057817d09b61ee456a8b670271049609b813f142215bc56b407b86620cb41bc802701a600cc54282390062017c16f896b06ee01ec092849f0732066456786db15b61d1c27384470aa60ccc198832d136e06ec1938acb06f21c8c8af86dd0a322b6456b8429027e2d420a1c8650a19049619682cb0062017c2a98333066226dc0dd86570ce2123c56d84090e8e139c56783db0b9e1b2445e8845083e106c568407b859600c402f855306620cb41bc849722ca0e640cc86570ce22b3c8af8adb15b21d1c2e984e708520ed40a140278062017c196833105be25ac19989b7061a01341ee8013004e00cc0608a85059611f45698125126e03648d3807a824b0cc4196830d066626dc23e8ad3064e2b2c1b6812b02fe1ee43de8b6710ca20241a28a110aea06bc56a80ed09b604921a2c55306620c9c1968acb06760684078834515a90f7616f837901a210ac86c83dc885700c402f807f009a154c196833112d60ccc4db832715960c34001807b0ffe2b4c06e84e103021ee43de8b6710b204e456a83dd071a121c241865708921c8c56b86f70ade2b74508833d026e068a09cc553159615d42b48a1102720e8e19d81a285bf0ddc27c83a280630ccc198832d136e0c9c5658377061a0de42cc854d0e3e15242a18acf15ae04fc21187bd0f7e44c4404876f00620e8c4db8ad312d60b7c069807b001e0f7216fc013006616245424031936e2b3c0188acb15ae04fc56981bb00f22474029842b05be25ac70e8e2f183e138440c85050712389216fc133002600d405f8261150900c606e813305be004c0188a85123a014c2158261017d108e0bf817d00a6037448e83a3806204ca011c1b306620cb405580f515a20c9c565833b066626dc09b81bb061a1f1c3e5913111c605fc0be83a308462b3422b805f0a9a15245678ad300a6008c48e445789e213e406e4423861a06cc1988327065a2b2c19989b7026e1f1c898817f009a1d5405580f515a21d1c0dd837909c61634217891d0832033a0d9c331065a02ac07a8ad1066626dc29d8531159e04761f18ad681570cc4193832d15960cec19989b7026e164c2d080ab0a7614c45678ad7016a10fc21e8433159a247456c8ad10ba2021c0d186a10f9102ae20e8331064e0cb45658333136e04dc3a381bb06ee1c1c0c180ab16ce205c27184d909ce2b3456a896b087600b40d98ace815710742cd8acb067604dc3a381bb034602ac898881909c613645668ad50126110c5688087123902ae565833b026e068c0d0841d030611ac3a3830d02fe05f402080850ec625ac45380a309ce04741da80ab117a2474222844315b22b342e886650d91060e56581370e8e06ec1868ad309be20642c691310eaa05f404280dc81eb0cc4193832d15960cec19989b7026e1d1c0dd830d06f2108c56a80f503061ee48988b6710ca068c03f8087123a0344009834515a6137c1d9881912d610840188acc868b0cc4193832d15960ccc4db813703c208ec56b857305ab2b74376850e81eb0cb4198842315aa0ccc4db853701ea13a45694183865a0cc42118ad5064e2b2c19d8333136e04dc3a381bb06ee0c340be82d515a6037426f802d010a03b4011818312390b56196833108462b541938acb06760ccc4db81370e8e0ddc186854903c213a411d8ad70ae62b7416a84e712d600b407684c506890b561988327065a2b2c376833b066626dc09b830d06f20b54398442386620c9c1968acb06760ccc4db81370e8e06ec186837909b2116c3e38b670eaa44c422b817f08de205c0268acd084a108c20f891d15b22b3c06981b90a9a1daa22bc32d06620ccc4db853715a603d4278845681eb0cc41968333136e14c456b852901ea017a22dc1a3034201fc04380f1123a25ac068803108af0ec456642d58376237447191310f9621140bf81a3084a013403f845a81eb0cc4193832d15960cec19989b7026e15a42b68ad515ba1a2c39988e30f96068407680f501e22b2416a896a8747154c2bb856b0ae22b7456b8ad50dda1a2c397434583421f1c8988b670e8e06ec0bf8497068a205c27184e7159a25ac1cc8133159e00c4029891c868b108420f8acd07322b3a177c6710dad06ce0768331064e0cb4565833b03421f1c898875516ce168420e859b066626dc0dd830d0a7605fc029891d088a110c21c8ad9159a2b443a4846f102e2b5427184e515b625ac33882e3098e1262095c137027e284456b856f0365008e18687c7226205fc026875516ce0cc419680e308d603741bb8379025604bc099803100462b3426e826b0b1a1d2456c844519b6) (q (ReplayFast.packedGroup 6 0x17c8af85cf004608ec27a8ad512d6157c3459135156e097a011c37906620cb40578acf22be173c027807d00be01741938acb067a009c566801915b6138c0568333136e06ec1bb836d00462b5427e855f0d1645c489a8421085e237c568891d22a61b1c16282cd15922a140178381057e018c07f402386620cb4569832715960cf419989b706ee0c341b684ef12d60374059868d159202f450881370ace008c1d981a30026005c03f83f9123902f608682be81670cf412f88b3116a2364898873302a2047456840af809e01f402f805d06620cb400c8adb004e2b3419989b7061a0de41f780af0ace158c2af8a1115a22b5411d84ef15a625ac06e838f012e2b243468f49074e16e48af409796f60d6c04b8135123a005c1d940af86620cb40138acd084e013c03e805f064e2b2c19e801915b6138c0568333136e06ec186858d102e1f0c46c91350d161a3456a8ac9047613bc0c180dd142205f409a835a810f109c0dd813f0dda0d2c2ac845d15a2163403f87c30eaa0e8c0bf8a1100a6025c48e407d86620c9c1968acb067a009c566801915b6138c02780ad066626dc0dd854d0a862b3c56b84270dda156454c405d86620cb40138acd00322b6c271804f066626dc0dd832715961a2402e805f0a9a15242a1808680bb1ca400c804f065a01f42e2805d0b6e277c325823b0d5901762e285cf0b321a241988327065a2b2c19e872915b61c8c36e91590e5a13bc46f820112d500661bc915f06f201942ef85b506620cb4027805d15ba17cc54280ad004e2b3419989b703760c9c565866700321a24367869d00be2b542a685490a86135c043cacf15a62b5c213850080330cc4193832d15960cf419989b703760ddc1868aad0dae0b8c56a84d309e625ac06e855f15a60064165818f08fa049c48e804d101209e4135883e80bb177c1bc806506da021c02e40ad865a0cc41bc836d0e921d0c3a38ad915ba2b6c02e806500fa177c043c6cf0e7e1bd42da407d86f2457a032c5e722bd01761bb836d00be1c7c390873f0db6170c34d85e70b69013e198832d004e2b3419989b7064e2b2c18683790b1e16440278acf00ca01743a18add00fa15b41f240658b22163c198832d06ee137427184d709ca2b4c56d8ad512d619c417786db0992130c09881990929017621381250aa606ec22e858d00fe1d541d18a110ade15ec56b8add0dda14b2027c32d06620c9c5658333136e04942c885530b1e009c56681bb061a0fbc027891d00ba284419d806511ca021c056858d08422b4403e856b15ba2b5c3768730815b0cb419885910b1e2b343a18add00fa15cc568809587622b52043c5910aa60cc4193832d15960ddc26e84e309ae2b4c56d8ad505de15a42b9868915ae2b74376872e80cb0c341bc87c30eaa05fc1d1804d00fe033a02ec1250aa606ec2b7857b0af215d456b8add15a22b543768743067a108423784d7108a20343e188e305fe05fc1f0804504fe01743bf87f8809f0cb4198832715960ccc4db81250aa6009c56681bb06ee10bc027806512d613940438a110ade15ec56b8add0dda1d0c50040878b22154c2c7833b012a021c568807d0ae22b7456a874301e231fa04ac1a30f922d9c3b7881706d202f2032c33306620cb44db83271596009c5668377009e10bc2a981bb06f20254508808500ca1f24011876f15b60d8c05e8ad904c232dc54240958b22154c2b7857b0aea0e9456b8add15aa2b243768743067a135c45183e080cb10bc2c885530b1e06ec043808515a22d9c03e857115ba2b543a184d7102d013e2c880318026005c099896a804f0ccc198832d136e0c9c5658377061a00c4013891d00ca017c092809502fa05fc0268053159e013c00981330ed60372027c30d065a0cc41938acb066626dc0dd8031004e2474032805f024a02540bf804f015a154c0578add0af601f45088ad10676068c21287c90ede0d8c2188ad90c422b12057c30d065a0cc41938acb066626dc0dd8031004e2474032805f024a02540bf804f00a62b3c05685530e8602bc2b7856b022228445688ad504fa03d421287c916ce2b6c40b876f09aa136c1b18ad312d62b6433885f1068d02be1968331064e2b2c19989b70062019402f81250aa62b5c376850f06620c9c1968acb067a20f44718730815b017c2a980ad015e28442b7857b0aea2b5c56e8ad5067a1bb4287886b107a203447182ff07c22a22057c05f0aa60cec0438ad1012601f42b58ad515ba2b5c3a186ed0a1e21ac432883d0eaa205c47181a109521cba04acacb136e017c09285530f7223645b38865012a02bc508833b010e0684568809300fa15ac56a8add15ae1bb439784b50a1902be2a9856f0af60b5456b40958f7221945b388d90f862b2c4db81250aa606ec09c8ad5074628442b7857b0af22b5c56e8ad10e860cf4376872f084a1434251858c80cb0cb41988027123a00c419989b7064e2b2c186837906da164426984f709d613e422b8adb15aa25ac167809500fe01944418127009a014c3d58acf0ede0d8c56c915f07aa102204ac07b02fa1ef44048123020e03b40da8a1080f704d40954065865a0cc427c896b09ee2b6c167874709d62b5419989b708ae134c2c881bb064e2b2c1bb830d06f20db403f807b00a602c40598acf012a05f40a88135026e2b5c50881b101da01942ae83e315a1) (ReplayFast.packedGroup 6 0xb341678ac9150a25ac08181ed0575009e198832d00460ccc4db8acf0a76009c33b804f08a600642d08593099619dc3e6404f86620cb456d80190b260db456a802f15ba01363e6873e805f13643a48019083a0ccc198832d136e06ec19380f11595009e00c859b0e45008e3a480190b3619c439183770032168417786890ce21b6c20e859b06660cc419689b703760c9c56586dd0dee1be40b98add121617ac19e8495159a114c56a84d70abe1cbc47188450a760ec4567843315a100661968331066626dc1938acb06ee0de400c857d0b0e14dc2988ad315ae008c56e833d004e2b6c279867105de1b6c34485cf005e2b6489a88e116ae0e7413186bf150a17b40b9402f80ca0e7c35f402786620c9c1968acb00462b7419e8333136e00642988ad70a6e2b4c0f08ad50a762b3c2be852906f206cc3458a110ade017c27884f512d600bc56c8b69004e173c36e8c8504bd00be1678acd15aa1a2c565833d0d860bd2013cb690d7e170c29c402380320db4198832d066626dc2988ad70ada1bdc39f85c90a6e2b4c29c86be80330ccc198832d136e0c9c5658377061a009c566804f015a006456c802f009a017c2a487210a861b6c56b8adb0ba202f40118ad0809b0cc4196804d15ba009c566801915b210b40278333136e0c9c186837906da166402e84ed09f62b544b581cf0dee1cfc366872280bb0cc4196805d15a6134c0268add005e009c566801915b210b402780ad066626dc0dd836d15b6174403e88450b1a205c45e889f0f8621940438ad5012e1cfc344839d06ca1b1a04bc33306620cb44db832715961b7437b8ad7027e1a5a043c33306620cb44db832715960c341b684ef12d603740a880870dee2b5a03ec331065a009c566801915b22b6c2e8805d009a2b74017804f015a0ccc4db832715960c341bc836d00fa2b54277896b01ba021c37b8ad70aae02ba043c73f1eba1a2412f88b51e7244c417d817c80fb0cc41968acd15b617442698599085a15542ae856115ae2b4450886f706b21a243158ac505e222648a980b30d810176198832d009a2b740138acd00322b64216804f06da08ec279807d09ea2b5456d86f712d6174439f86890d0e11e412d855d158a18ac568404d86620cb400c8ad9009e009c566808700be01342798adb0ba20172026c04f010e017c198832d004e2b3400c8ad9085a02b419989b7064e2b2c186837906da013456d85d1012d013626981bb09da13ec56a896b01ba157c41f858d110220243e1804d02fa04d409b8a11036203b40908013002e034c48e4087809e02b4198832d004e2b3419989b7064e2b2c18683790a9a15242a18acf15a62b5c26e8086812f0cc41968027159a138c02780ad066626dc1938acb061a0de404b805f0a9a150c567808715ad025e198832d00ba2b4c1938acb067a009c56684e300322b64216804f015a0ccc4db81bb061a0de41b6859901e62b54277896b01ba028c2b1856715a2284404b8ac90d1a02ec12f826504b622d448e8ac52262026403d817c81470b3c0dd883f014622044048265009a049c48e801301a503ce2af868b108a238c45e872f0d821b74059c6570e450176198832d004e2b3400c8ad9085a013c2a4823b00be2b5427a855f0d1611e44b5402f8b9e0cc41968027159a006456c842d009e02b41b680b30a86017c079896b005e017456e8ad3047613cc56a8adb0abe1a2c23c405d865a0cc4013804f015a0064059854300be03cc4b584d300ba2b3456c842d066626dc0dd832715960c341bc836d005e2b7419e80f50da213b43918ad50dba157c54c40f595ba0cf42e185cf159a2b6421681bb15b60b3c897862f04ca247404c80d100f6004c1d940f389a60cc41968acd15b210b419989b703760c9c565836d09f613bc56d8ad5005e2b74078c33d0abe1a2c8b840b380ba173c198832d15ae02cc05ec331065a009c566801915b210b402780ad066626dc1938acb06ee0c341bc805f0a9a15245678ad3071e13740438add0c562b14178889f0f82203c0a883cf01ba004c09940b386620c9c1968acb066626dc56b813f00ba102c2e185cf004e2b3400c8ad9085a013c05681bb061a0de41b6859909a601f456980af09f613bc2fc8ad50b6e11242aa8723102e1b740a140af95a6134c56589b715ae04fc5668ad9085a06ec4b580dd039e054456a87bf226213b45ab881915b6328c178855b07662474009830880fb0cc41968027159a006456c842d009e0ccc4db8327061a0de41b6823b00f901762e78331065a009c566801915b210b402780ad066626dc1938acb061a0de41b68ad100ba2b5c01185490476017c03ecad509ea073c4b5405d8b8618b4017c5430dee1cfc0aa872280472b4c26e842d037604fc2ab88450b1a227c3e187f5194605440bf8a85123a0374026802f1459006602780ad06620cb40138acd066626dc0dd832715960ddc1bc836d00322b6c271802315ba187c568842100ba457c1d88ad500fa2b5c2ab81830b1a28443e1815101ba00b6082802c80fb150c37b873f10161c8a02ec331065a009c566802315ba013c00c8adb015a0de42a4823b00be2b5427a896b059e457c2a4833306620cb44db81bb064e2b2c186861d0c42187c29c8ac515a21c8c19c846f0dea1e2c2da82570bd22a12011c331065a006456d804f064e2b2c1bc833d00fa)))) (q (q (ReplayFast.packedGroup 6 0x76207ec24d128e0d4c0fa40f5854e2782079c6bb174d03c635d84bd054e1fb206ec3c1169902fe3ca88cb0f8902f632a80bb8b8616d205cc3c11121026e2b780b90a4e026c2a083e8817315bc5e640b38312128408b40af8b82099a056c5c513b102ae3af844c81470db41bc82528133172448d40978022170444a81d9050a07dc4c88bc1012b11ac499408980c20fec5cb408782d2058c1928c0e810b178c419407f87ea2f2200fc01f03c900a60f7802880fb1cd44668c210c8e2da203dc09d0702029203cc3c1169d01ae2508bab072901968908827076e272c1c9405d8b3a35d2029c40b0c91013e292897f0e6a1d72018c5b10a4200c4234404d957e198a018c5b10a4208c4233401f8112007a017c51f08cd00b60219118804f16f43278b1a80470d5c39f401985c2015200bc3d5228d004e198832d0032004c48e843f08720fa2009c02300320cb41988333136e0c9c5658377061a0db401780130b06005c566843b086a11045678ad115b2014c03585630aba155c13287bf15ba2b5456b876f0dee0bac07e874d15b601fc56482c500f60cdc0bd401786da0c341bb8333065a0cc41938acb0032008c0178013136e2b4c29b841d002e01ec0be87bd0f7e454c421802715b200b45688433159e014c1c783f6805b00642c9832d06620ddc1b685630aba155c2b28add15aa2b5c50886f705d62dec39f8adb15921a2416282f4804f0c341998331065a26dc0118ad30a6e0c9c00c802f06da2b2c00b807b02fa1ef442c8377002600b421b843d15a22b3c2b18557071e2b7456b84870dee195c35f401786da0c341bb8333065a0cc41938acb0032008c0178013083a26dc0dd807f002e2b442b1855d0aae2b7456a8ad70dee0bac3a68adb15920b1419b802715b210f4646402784ca17448974017886610dc5678ad900a61bbc0354013936e00b456985370b42004c099896b004e1d245fb8ad9002e110456640278b4210740dd88810b1a014c3e18acf02fa10ec03d8acd00fe00c45eb4013936e2b4c29b841d0376004c0268ad90e92214c2c6876f0f860d8c013817c809b029c56989b7088210f45668a0b159e01e41c780531c4500be053836d061a0ddc56589b7005a2b4c29b85a1083a06ec06e812f0266004c0268ad9088210dc21e8acd14162b445678079071e013c0298c31005e1632026c0dd06ee16840998013025e0db41868acb005a2b4c29b841d03761d240268053159e10ec2198acd15a2013c40b8b67010a28440828094809f15742b28ad5020a2842026c2650e922b4c29b841d037600bc05f858d0f1a44c40bf813700f628440828ad50aba1044568402d95a614dc2d0857f09ba137c27084d5159a2b6c4b58ad50876110c22082eb159e247456c8add067a01342118137005a2842026c7b90f7e23645ab913519461a242e786d8804700642d08331065a0ddc0118ad9088210f4566804d09c6139456d896b0ce20bbc2818346809b0ccc198832d136e00640118ad9087a2b3c29d8445123a014c2208acd0b4210741938acb06ee0c341b68031005e211c026838d07ed01361b6830d065a0cc41938acb066626dc00c841d00462b64222891d087a2b3c029853b06ee16842208acd006200bc21b8ad10b3606ec37284970ce22b6c3a3858d08de155c56a845315ad00be3e1815302fe02e4013c07f00f5008e00c8331065a009c21d8433159a2b4404a8331065a008c56b8019004e10cc568855708762b3421f891d066626dc2988749083a06ec0178adb09c61744422889f194500be1988327065a2b2c19989b700462b5c01781510032009c2198ad10aae10fc48e85310e92168420e859b03760ddc186836d0ce20bbc17584990d121a7456e8455098e0cf45198a2122e2047c4b5402f86620cb40118ad70032009c2198ad10aae10ec5668333136e14c43a485a1083a06ec1938acb06ee0db43dc913111b220642718adb05de0bac344820315b9009e1988327065a2b2c19989b700462b5c09f853100321074186836d159e009c2aa85570ab62b545688a11087210d448e8acd00a609940bf87190f7e01fc3b782ed017e005c4b5402786620cb4567832715960ccc4db802315ae04fc2988749003210740dd830d005e2b6c0558a11004e2474029804d02fe455c56a402786da0cb4198832715960ccc4db8019083a164c2d0874900462b5c0138add027e14c42cd81bb088610e45668ad109c6205c1a588650dba142c39f84470b9214e424c404d8e9206ec029817f0e3244c403f881906de139c4b5402f86620cb40138add004600642d0837706da19c417782eb0db61a6c2d0859b0932127c23485b907a2000c1d5402786620c9c1968acb066626dc0118ad7027e14c400c85a10b360ddc19e86ed0ab2009c56d867105de1a2439788dd10ce14342238498804f15641988327065a2b2c376833d066626dc2988749003210740dd83770156284439888e3108a0ed426c896b005a2b52011c0190b42166c1998331065a26dc1938acb00462b6c01386dd0e3a1bdc56e833d009a2b3c29d802f15aa114c24c404d883a10fc21d8433123a2b3456882650ba2158c44740278032166c391867706620cb40118adb0032009c21d8acd0ba210fc48e826508662b442c9841d066626dc0dd832715960ddc186836d009a14e456e833d0ac602ac8978a11058a) (ReplayFast.packedGroup 6 0x4dc0dd8475208510ae1cf8dae885301248538744884f0e7c6ee4423873e37ba116c067073e3cfa059c2970165024e32a851f0006019c25d83ed045a10042308093075907361e081cc884302a41e581fd07ff31e4881406d99b601b41ff441f878623a220ec6070e81106e1cf8e50882721d43ad441181aa445a1fdc0451c110e0611b838087f3181c4e343f784822dd21f3c419103d0f8e2d683e1a1de4484258864282df102c0b743dd878601921edc3c30e56272c0ab436586ca102c1f483ef10c50d961e1804b02ad0aa615484bd06c90f561c389e901a10f4e1cf8f4884db197c13643d1a0d605cc82f43cf854a2a221dac6071e9d0ece23a846c80fb323420c807c8763147c01343a994862a8c5a6422d87fa151c28f822c874f15cc5984263800209fa11ecb9f005e1284235853c83cb17240f2411188060444131408180961d8a007c5af047a003c04043a5807a24da013c02706650dbe312836f0df90e8639b8b3086af0e842468356874726a403381c0873b17242e58fc48737172c7df4397854a263a146c28d11410e3e15380b686bb0be41ae8ae6827f1dc409f4385854e430218dc47506350d7646d90a083cf16f43e641e5a12e428c39a81e703ca0a5c120835d119618d21c0c7410fd61a8a1bdc763093906ce27381b286f307f43dd4113822607dc32d42ff89620bfa0d5c4b1129902760d5809c812b00442e085fd012904a625883cb11162a5a04ac0110b8204a404a8b4c85770a945448763050a1f5448a89f0804307dc01040ad8d960aec05643758b7620121b9d191117d0c3e25e830f15fe28921a9c11b07090aee3598353042a0aea16bc40b05ad071e1eb81c686df0fac51e89bc86d713d42788038845b1954204848f091208b45984369854a3b920d4c1a9014906f62b481bc86cb435c0f342318ca6119c118817c85fb0bf417c82f71fed0bf682882fd1f9d0d8e221834086b716f424890fe86af0f9412ec40f04b90d2e1a0839b015e04cc27883de868f163c2c88498868b0a2c0c743438a260faa19ec98d02cd0ce62a3839685bb16cc13a86d906ee0b7462b42758b66045c19c867c81a715042a3846280c7002c8c2402584ea10fc031802501a50cee2448254865b0d0c392832d13a90ce61968724866f2e6c194c329047d0cce247864f08c10c9e32987d2864b153c387431f819e060a186c9d517fe266a185c26f11490c2612081ac860b04bc1f4422781b2089a0e3c3d300bd05fe001806707590436097848d02fe0dec1d54027804e071c086412f880204ba155c2ab074d0bfe5478aa30715089e290822685eb395c6b981fd1ce90bc62c9840885df181c304907c85db15b409e42d78c82231416b42558a2e0952011c02318410bae18582fd05f23f22011c0230e7e18c41b88b6885c711d488342e182da1e0c1c942df8092151216cced304863ff216bc1fd0bb50b561218640838b019c00180550e260712169c29300a900661378018859f00240ec42cd8fba2a8c63a41ad991a05d420c85410f2a02940d68526858f17dc278805e856b0f041c542b183d2102c163415d9cd605742c582b5100620043b182cd0096393401882b11d010ad616682b505010b362df8e8e82bb019c2d885af05ca0bdc17c8e4d1d2625fc2928a3d0e06059c199854d02ba1022165c06703350b1e1208794856b0a2c71442af89421f1214ec4b10b5a43bc33440ab896211dc055428f81b2070213fc4b111f9028e051916883a3212c0e8427d85b20c8213cc5bf188109ae02482430f0d099e2d88b30833b019c0ce408188060204256426585522892131c06721fe07bc25685f709e2105c02f426185ca022212fd15d07cd03e618280f884bb105402f425b9ea2036479142599202035406c8fa484af100c4bf41bf854606fa10fc03d043d0956289805e84a719fc34284f305ad09161e581fd10e20c7a11dc64515c104261a88108831f0be4384818e84730f041478baf0771013e328804e8377195c0dd40e189c2038203ec5c900f903f62e580fc841b0f2c1ba41b9887a06e20c1c00b0305080e28d825c815b192c0564027891e009a057c00b015d00be32a802e840310d451741ef801e22e20f0c00904cd00c606c8030839f1b2c32585b70cfa0cb44ef41bf854e40420dec4ed00bd027e04f8199883606620ddc13708ee11fc81941b588ea19d20d9c2a3054a0ea20d8c4190c9106be1b984bd0966406a048c049048602420d1c419014906861a680a306010666209805e8117012c045418f8d2a0a020c1c3d7103613d401c4181856a0abc02a417f8a3e0f920bec65308d105ee16d8b5c82d30f2c309413d8b2604f20b1c4bd02360f2c5ce830e82ab14744aa4153802217044dc40c9819212ea0a8c09f103a02820a1c5bd053904fe260839e8247048c7888f9b08ea3e92091c1231e1611fc7ca412388ee11cc78440e181c20b1c2428255024504f620a8c2082730a3418741379e6e3cf42398f34816b146c05a41338022070a098cb2923762a6a097c3fd00bd04ae1e08b72824f274c36a84890759049624789e482432afc549411f8086180208ec075180201da08bc5af0b661a0a035c3c100d62a6a088c41107d104362de848f0c9e0e9c09e83ac821707dc4fa4107837a06fc357801d0ef21e62082cbed047d040e2d985b101ff07cc0ed81f10052)) (q (ReplayFast.packedGroup 6 0x2cc1c38609083d0e1e05985a309ae1ad46b842af894610fc3b040b3855e02cc304848d070e0a2c304838d11d20f041e185231b863804313880b1c050e1e7938da51c5e010c31383c31ed20e1c3e68f6681670abc2cf822109ae1ad46bf8d6d016635aa2cfc2210d6a38747178e1b0167012c0599118855f0abc304859f08ea23a451c83c3127a35fa157c4970a1a11d411086b51afe35ac17c87f12182359c1578a8e8a1b1ad46b442b1a146425c15888a0891b1824286841f891a107c6ef450d8c12143420f802d9afe00b46e1450d9e4e38bc016c50d00591696025837a8b471ad4710459f8c1238bc6d2859d808a0f6a2cdc6b51ccd0cf623a8045127a44641bd88550f360b9419e89348b2f38143f88e2e8b1b3abc4d785111d71162e2218ed8806f07645f681d3006d16262d386090c0e151419389612121161e290817486eb194c1ba4583a07a40dc3a890388aff125c6ba457d843207622bdceb10c2a3bd22bcc9af137201c22bbc6a51dc915d688c875b05f21ac22b9c39f20d515c6142856b908209aa2b3c39f1fa51596303906688db077c16c8dd508da40d22b1c049008a381a2b0c049008a383a194c19703b102fe77b8fad017e3fba114c0dd045220d42d88470814741643a28edc8133076c0ec8329014609cc04c409d84a202721b4c44306d226ca220c757212e11220fccd471bea3bdc6a48e8d088207e208bc591022d157e77c80951dd5156e7fa80951fc915660fb85148a73077421ec9f5087a0c2c0b344fd85f21332166c87f059a431222dc2f908b5138e2e482d6859b43a485182cc8323090c3038191152a449a186c011061902862df80a080db035403644cd8c0e133216ec5af05b90dae2c0806a84530a9411480dd0ff6213441884fd218d04f62e4873b02790c561b58a36837b010427140278c9e16f424780270b6a0aac1a1825504ea13dc0de831484cf0e7c2e4851f005e099c29c86e0810f182404345558b56420a2a9c94d1bd115461e08bdb0cb200aa176c6090c0e3eca011c3ed07d20bb41fe80228a9f0f04233c4bd0c062e5a133c7350caa099c233406b905220d403541698c0a05a22a6c6090c0e41a2101c6090c0e3a4a0d2c20307d60fb420a81a489fb1ebc17284fc891b18247a0445d948619e41ca410d891a147c22e83a702190ea600083a88a97181c82045478a5a0e7c1d48607209d151630386091fed0fee02583fa8a87181c304908e8a7f181c846453d8c1239c21d4c835075114ee17c905a8a63182482d83db1be1099e370854904cd0e261e1882d0712102c1f788ea8a5b182430390508a3314640e043d5a07a20dc81a4387a20a06120f1c3d503c60e1a294c8930e55148e6fb83c320c502ce3da90bf01650cf627f833c8a1316f424790fe89931824264414f88060e22059d0e905f6142433482830166053a28ac0410a291466033850a86af0d5c017451581520ffa287c5cb0ee1143685f870c8a17172c4d445058b9609f2061c0c30ee5140e34c88ab10fd13ce25985ad151e44842794501922e3e6a1f0c3e11cf513f6258888489b7069c26d44fb8d1e42c2279c46b148205fa084c0450b550096012824f0b962fd40ba8419014a056c5bb810886570fd40228b1280e701cc1958772800f0304003803689e311d44bc4025804a0012277ca35144900962e58419049e009464644eba07e40cc820859d1ccd139e2cd85a1093102861498684804b028401281f0882f149c2c98417178d05263db8148898f035c26341118382044404944e588ea08ba0e7c909039e1c92251c4a30f290af620382bc84630364290823085c30fd417044e38ec628aa11ac04104691386021849489bf0f0404344dd8786021e43f90a307722ebc61a406d80da021a24bc3c3092d021e29081a7010e0e22036c52100da0e2226dc97f0a4a021a089c2b902260b1226cc64912fe102c1f78bdc89af0f0c25442af852e0aba263c4c702f908d605482350ead134e17c83818c0e0e02267c4910926067c08bc1990a360fb2042c5bd075a021408b44cd808a18321c0c045070112de02284b689970be486144c9943a1d02092c0d90a420492262c477139912de87c8382875321541d444b58c6e18ca16bc3cb05ad12b62d690ef096618ec43c401f879607f400f83b6847316b4890882704710b5e16b83b6895311d461a44a397861d8224fc24510fd127654b91211455125e03285ac892b0f2c4484487834e01ea090c4770241121612184a4890726e47cf447d8b7e409a090c28b0241116e151845a88f32ccc3f44471900611c2077c16d01dd11be11b814088db07f489340c78812031c0a8420f841e0b3a231c0432161117e3048763032911760498b9e86bb0124304835c88b71da411987e088af0a943f044559d520a2c77f410b9562042c4cf445383b629140ee4449879e2ed4085c285021511162df84438322110654a826a887b076c2a581dc8873046c3a9422f941216b20cac8010fd20be411782810466065221bc77f22050c362e0830c821b12240864137871a04da210c04108410d5e244835684eb16bc13a413f8b9a04fa155c3fd05550cb62a6832c868710041a1427d80ce45aa134c26904f90b162e688e683670b140d940f99062428c3d180f88037046c00d44338eee440a218c39f1d1910be00380c110d910b61cf903a826f) (q (ReplayFast.packedGroup 6 0xe7c009801103220a9422b809504663a7c1da8a5083233a9c0c88f60802700441cf87630faa2004224823505160dec009808f1fea064475f401385ca1d8c3ea8449002219244bf852508161054200812f02ae269c62383bd03f2170c1ec85f903ee187c3c38c290e02086c0094235856214fc221415380920fea051c0b3002e025c00f80110146012c022839f02a60a9411289b282a700447288e9119b6181c0a98e3e8147028c1cf80110ec608d43ea8cdb08923c944f18f6081470044088800102161d8c42a87d51002112402b808f073e05d40d884ff12a23fa202bc05719b6028c4eb839f0a7d0ac61cf8efc846b1d8c08587d508920e7c78940a3873e3fe202bc39f1f69007e18685610ec61f548818777000220d402b82c1059a0a2c74e801f08523d140b98f4880af0a3c32482350816015c71182b11d39015e3b187d505160dec1728057073e028a186c30d03623c6c31383d2861b06c4160828b059a012c0228e46859b0dec1e782f7073e3f7a160cfdd0c4e15ca11ac64908160a3c73c9057008a00044d3827f07a1015e14583cf0eae1e14881879710ee11dc27f88d301d605ac0b28189046a090c02b826a846b0b047724187868600442908539066e061c1868166812f08d400b80b306f2012c022868f1cca39c429e8e210022336c7358e33077e28ac3bc82cd0f3a025c4608e67066e148421e4379846a079a16ac605157e1312157c419055e323211ac017046a0b54022804b0022080c10e8e5302a610fa10ec10f07de011400882030096012417c84a5043a0de42cb90c31c2d0de6008820305f21294120841902ea13fc84f89b9102621cc1fb8729096a186216ac235002e00443b1810b100242c430486070a860bb47b1808f0547336c2a24235802e02cc11a80451cfa388c73c8609099508d6059854d216107f68328a0d20d1063682d9057141a3d0a07cc76308c9005e00b80f9031a0124022868f036238320c6c3e101f2005c008818d0c9a08d40fe8e66846b004400085472161005e07c852d07c200442218235008a1a3c70687cd002d08d600887cd004e1ad411a426f9daa0ea476c42359cce0ea473741e78a5a42c207cc3e103ce004407c818d8126050a07cc2350092012c02280f91c9202543e68e5081f319340088649081603e4303826f054a0de40c6862284df181c326826f05460de4218426f8f9a336c71f40f987ee3a0471482a3096603e442e42358022077c15d823510be086632682d505ee0dec14289d513ea2e641378377031a086216ac7cd1fe908d600887630faa0aec42f86490816193421d824305aa08d40c68e8888770e7c0d88ef88863063421843f79c9a336c71d43df99b63eb20f3c3e10022079c327848f164a0eb4196843b0cfa13dc1ef85e3154d079e1f081e70c0e004422183f700960114254c7cd094605d400b84ff06be392487b8e508947386404a8e10802f043c1fe8401002205d420c851d025e067c623801704ea008a1fbc01102161d8c15d819513ae1f3420f41e787ee01140f343f79d0202543e68e9083cf00441fb82bb0c12079c84843f78022042c3b1819513ae3ecc66d8ff687c30f84059831907ee181c29a90b100961584246c1b11c8d0fde73b80450ec61f5440090b103d21f342b243e1816615341f086b51cc90f8605983f707c110862e1827887ef1534858804b008a15842c38e4687c302cc2a683f71ce616b43e683e087ef02cc02287630fd20fdc000827f0f9a41bc27e906687ef415427e905a83fb1d8c3ea818d207e07f44d383cb084219041ff840b07ee3b52232c8010fd2042c008852f032a394c21fccdb1c81107e7db8cdb1ff50e1e0088142816702cc2df85bb070e107c0ae8d691af635dc303847f0e95107e02290b10002181c4148da11be604ac6fc438781660e1c0ae8607092d0e1e2df80670b620e3402290b10002181c41a8829078625341ca84a108d611941b3430980060702158c243046902ce05982b106120e1c6b8851f051e35b44cb86271ad6131c6be438786120ac40598045070e000420e8dda870f0a3c32a893d04420e1c31380bd073e36bc6fa80d706d50e1e32a8da7017a035c0358dba86130ac40598309051e147c294804900960fb420c8e0886130ac405980450a510ac605982b1061235c46bf87f11ace161c6b68627064e35f2184c2b10166011435a86091bbe0c9c3b18e030faa20040f442b18166167424b83890c1214f47298627064e3a52059c2b1016600f424680b3007a107c158c0b3007a0e1c1848e871c4a18241584309807a0e3402285310d6902ce0598309087e12366eb8d75008a00043b188010faa1d041cf8def03d30a94863822303d110fe18480b3087e181c2468d7908ea24f451c448d9ad201141cf82631b4510fe18480b30a1a11d435a8c350cea0f046be81731aed0c260598309083f1674733839f1d0a189c2148e4903623842184c0b306120f0c474859d073e38b42588e21054a0894448430981660c2426b85a286130f0c25482210d6a386c85880490096381426d8e1c816702cc1848387a08e18242cd430981660e3418486091d0e0114298430981660e1c158c2b11be235d417c87f1008a362c4ae90a1061236aa158c3730d6a3a1c74182f90fe238443e68e850c4e39241e182a5218e119c3fd82b11c6d0e1e35a8e248167) (ReplayFast.packedGroup 6 0x21a075c0470a89030e0258432817f00340cb80c300a902e602a8197041d029638481b70e9d026600f801300120264733853d000a00f473281e70d1e10442798e328133007c02281e6812b1dc400482e9021e133c200811700c501ae0048217020a020a031c3af075a0f5c09740378012085c041817717da00dc0e982db0f59007e00f805780ce03e200fc01f00ae004c00480630c0e088400b80950132012c035815d0c4e1d6c142878113aa08cc1cf855f1d223d8405c8c8c812b10447d1839f012a3ec2031c01f00ae004c0048063002e42c402580451c92025420d4099873e156a031c01f00ae004c8588221082206c42b1401f80c60294304801f00960114729401f8c0e182402b80130012110400f8ff70c1201ac0ae8f010f9a115200fc6070c120024848801f0131029603180570026002422190b10096011470e835f2186393c01384a8813305d409e832713e5018e02b801300c6088420882ec80c742c402280570026104404c82211c7e018c04a8e368133004c00487cd1372386c72084cb1c7901ae1358b5b02b9015e02b806b01320e7c73d84290c4e123470740998132015c035804522321d8c85f87d503d20e7c2b24099802600244d7805700d6004c35a8e470012110c0d88e0e80d7015c0098099014a03ac1108009017e1954193815b000244643b190bf0faa07a4746806b1c7d02fe110800902ce012c05f4167a2321d8c85f87d503d20e7c7468e2d120a3a120aec2f70b49029604c8057002602940ae800902cd057600490b102b7012c064815a817f001401e8e4919b638da052c0a50025026602b8013001203ac04c86550b6a011488c90bf0ec61f545ac8221127a0c9c113851f02ea02fc06482f706f615c477b40bf9fde3ddc035c0d700d502660229119217e00243b187d516b21d6c3c087570442026417b837b050a076c0ee81f7046609ac0f280bf1d4e3bbc4828ef6817f0014646803d13fa02e61f790ae81331ad40229119217e00243b187d516b2077c05f80b90502088c3c381f7013205740b583c10c2e23a41f7897f1e4905ae01e8fef067a3d6a0aecfe920ea07344bf40998012026205cc2850ad602e205fc045223242fc00487630faa2d640d88005073e00f47f440b9808a446485f87630faa2d643ad8781127a2234414883504420a1413d81db03ba0a0c0fb8233052e2d8405f83c10c2e02e40ab83950bba0fc41f984d50aba1d1c0ea82c8817f1d5c3c381e5048202fa075c01300ae029641b80b280af004c004805701d6029473e8609230a26bc72340a581d6015c0098009014a0574000841d1d25057602591851ca5029600980090c120294092804b0cc2056e8c28e4a81d7015c00980eb008a00240ad91190ec642fc3ea8b59064e41ba0adc04500120492075c013001201141108447127a049488c875b0ec620a4446841d217e1e043ea8b59014a42241e086170172055c1ca83f107e613542ae84bf10c221245ab840d04d607dc0fd82cf0c7e08cc2ec8b610e8e1c2a052c013084202ca02bc0130012015c0758e7d0c120be424284a51c1e0904092804b000a05d420c8e4702b60292075c057002600240ae860901d6059e09586611cfd05760958e8681d7004c0bb82850991015e02b80450026002400091030ec6049442a88a90f2e1f54400905b1e962d6483787cd20da42c4145847712a22bdc332808f0c0e0dec07584ab03a2064a00fc01f0165015e009800900ae04ae01e8004824b18242ba410986f622dc85d40f98336004a02bc01300ae02cc02285ab1eaa41dc840893d105204aa02bc057008a1f342aa40b381060cdc0bb4057808a002415d401f8012085c04186cb17da08ec11f4013802602cc00f8dd5002217046b8804500ae03e400b8dd681f300442e083a9084d015e009801f1ae204246ef401f802602cc00f85c11ae614d46f1401f803e004c059805701f2004400b40f99ae60c2407c4057803e004c059812500ae35d404a839f1af9042e6ca8cdb1b2d015e0ae8057012a0e7c6d14057808a057408581df012a1d8c3f4880108560cfc0b382f7011e13343b180110432015a0b3c39f1b810576022829f212e11242114125824a378207cc045053e1d8c84b880116b203e2092cd73008a000413f80f9873e3792016c12501b2061a00fc0b30026007c016801101f235a46bf860905f212146b3815d08b635ac06b8143218635ea0aec04b0b0e35b207cc04501f20a7c84b8449064e380a07cc04508bd00b600980b3003e00b46bf8d750c12025407c8d7d0f9a0872016c01f008a042c000876310aa1f5422480971b4a37c46d88e03005a1f34700402da2061e5c145847712a200b41bd80eb09fe0354172816b02cd025e3048194803f35cc6f380450c120be485d82371bc5005e04981430219004e00985bb0b8202cc00b8611206a0efc12290a3212e21c4271903a802f17042dd81df0442005c02580450936057441082f51cea0efc1e58adf19b5005e2d780010ec642c441a888d0faa181c16b88248027005c04b8013003e0044086839f032201147108e6d1cce39ac73784b10c0e1fba0c8c0012162028e2a3854a803f004c04b80170166399481c8f35008a0a7c8a5842d015640cc0e0835312b5004e00b80970166007c00880a30026043632a8093021a00ba009c39f0026012402284a28027))))) (q (q (q (ReplayFast.packedGroup 6 0xb45ed80f910220bba016c091017e05d427f8013072215340638241035a024400f8013001a001c2df89b9005a1f5c7ce40918122045c0808ed6822f024400990490c0e0276006809c8203024482486071e7207ec81a801f209a02fc0da903e817f004c00381df00d30864034809907cd024608b80bf03f6007c04881010c0e152c81b81b31e750406009800d000e16fc22185ad06223b4a048c0070026003409181fb003e02640a881c10a3e12ec0d280d707da10142c8848b081605c41008101029a00e40fb80a701223b641548eac82a3004c003800d0b7e14b42218741147e3ada08bc1fb017e08340a881ab022d05460fd80bf000e004c00684470c9e09e404c81510382147c25d83ed0c4a1c1437e82e5064a1c7418083710eda08cc0bc86071bb640dc0e8852882f3004c00680070b7e110c85d804b132905460fd80bf0a5a045e330846c817f004c00380bf017302e420c81168173003409185bf032e26ec05c40bf83f6083405f81ab191a0fbc0a881b102f106ae303854b206e23a479d4179800e16fc858887f0096428c2b38fcb1b6a06ac7e44151803e14b42d68827072605e205fc013000e077c034c2190c9e00342df865f02ea106464685b50132147c28b851304aa122c13a86d308a60a4c05f815106e201a42be41fb8722004a0f3c0d7126d0666009800d000e16fc22189b90b19031e0038013001a16fc25282eb05f2336c24140a388863b4a00fc0070b7e1f32009c01f00263cec29a8e208133089c13c4095833e09d2009c01f0025020e7e5803d1f9101ae0cf80628027025400385bf0176004c0048083042e05dc035827317da141a04ac0070b7e1f3404c864d110e025405180c70d1e000442a882909d60c6423a845c81471924292836e812b001c2df87cd0132004c07480070b7e004c04c80950012031c347800104de028c22140998132031e06381918842001a063c0070026079c0048199051e031c0fd80070b7e07f40c8844283fb032476b41fb83be40dc73282d9096d0666296801300120662063c17508322d8c64685170a26031a0f3c0090246193c2df8b25091e013408e832d0a2e19f419984c3095d079602281248377089415d4195801a08542df8197032a077410882d2831b0a141bd40c1800e16fc09284431dcd02762228006806f020c0cb8037018202720bcd0352076127c6ea412b87be3fba091c213169104761fe833900c5042e1b08f628167002466d4065808610dc85740578a3e07042f283ed00ce18944d4404d8b82005a003c00703f6015c003c04d003e003400380b30216181c07c839f1ec21a940328f4e821700344dc85ad135e04741ee810a823b00f42bc410b926e042a059c04d003e001c059860707223d1a059c00d137226bc1c881e6809b001c79d804d1e6a181c059811d1e6e00f488a411d801a1d0451f8949000902ce79a8607002638841fa8bdb03c9013600880071e76181c02683910026005c79b82ff045a445a026c011000e3cec1c886071e82427c3f28e21013246140bc84cc800f02cc1c68007003e003408e804d0c0e01941b3812302ba28fc313828b1472086a091c2210c0e087c002404d800e02cc026801f001a04740328122823b02cc003801f001a047430486070a8608847d9828b02ba0a8a08ec00d023a0134091c221135e04ac7f38cdb1f490476006822113660a9408e404d8516013208ed0c5217e26bc1938661092e107c17c8281050a0a2c0ed908b042e37fa059c0b3000e007c0918391001a0e7c08e815b8c0e15943529054823b26e44d98443135e00b4152811d1dc9048e0598007003e00341c8854d1372110c86289af217e06340fe811d1dce0b54771411d82ea13fc8768b0b19b6048a059c007003e019405940c5818a43fa059c447000e007c00683910a9a00b64dc89af121a0012003c15b005a001c09b80b3001a0e7c08e854b0c0e06ce1d9904e82b700b4003813701660034296811d888621f41f78c8d0b2a3b52003c0b3000e01962f2851f027626a2003c52d0166003401684430e8228fc2d6800d071a0f743308065023a461475b80071f9904766da858716a502ce0ad8013005a02cc08e854b0c0e19cc4744199a1624614347415b802600b4059815b0a5a064630380c92091056e00980b3023b1d0449e86611cd100b6016811d001a056c81b90392066181c0dd8a8f0e8212cc7c48a3f19b63f220adc391023b00b418c8013013203a43478009032103a600481b112fe19241fe8401082a09740e3815b00c500b6016800d072240dc30384431da605d427f85210a3e0bac2c140c58912053c1a184030332255419d80c5023900b618c80130012005c016852d09f5013623f88510fc6013461a83730f2e0f040d980e884370e7c83f400783f6003410b817717da0bcc003421981ae44520fdc067222907e676085111d6507a6261846083cf3c2466d8f1a83cb02cc79c41d5873e419a0c7c28b08fe063a0e6c0110b8207320e8c04b00923af20e6c9d513ea114c1bb8b98836f181c7f24195801a0ca201bc2170b7610bc01b419399260a541d6409b855e05d464681ad0a82026c20b41838096011470e416b875645941d7416782ea323420c82510a8218d439e852682b7060c27a803f019d04f602580451c91045e12890b4820b275418589f481f3182451d40878786) (ReplayFast.packedGroup 6 0xa4c17380550e7a27ac120834d06aa02d427f851d010a113a05ac1650172290c042c84f10aa1f94401808505020bf41c1835e810b401c22c8fb88077164c04c85c30b92004401f8123095e16bc0358391003e16cc18b8839052607248b481d30c6615b41f28399007500fe1a3809909ce172c2e1801f014617242358391002216bc01f82410c5202142cc83ed09fe149c66d81af0896213c87487e5218a02fc10182ed0a5a02d444d8116816b0e0c8144085893228dc12f403f81320e4400f8011021e0b1c09784f5007e02140ba80cf0629021604c83910b92052c4f5835903460c7a00fc0990022028c2e485c30b9616bc00f8085109a43a445580b522ba146c2928063038e0d041fe819f01761ca405c90c509621a4c05f86bb0c0e407a05fc607204d02d62d785b3013200442e185cb02ea02d41d6806304ee105439b86330c92068438240b58b5e16cc04c80b507220044035849107ca04bc39b86fd0e0a19ec08240b5827602ea042c099003e028c04280bb0c4a0fb404c801f014602142d785b300222d1405a40bb8b5e16cc04c8011072202d405d814b22ba05ac24c916507fa13d401f89eb017e1bfc40a80fb04d2275205fc8cf165e275205dc5b30dfa152459840b5875a0ebc03183d7016a10041d040858b5e16cc00883910b92170c2e5812301d201ac05c84b11486114423584ff075a0ebc03189c9010a1cdc38e80bb05861c1205dc1b906fa0c8431940b9a00a3f144f1902880d7103c20a806a803f028c04c801f0b92172c1c88e61002216bc72e860705fd007e2d985cb0b86172404c80a3072200442d7801f0a4a192405c82e90816105431281cd033e1c1414283ad05ca0ef41db882f10621f9485f84cd0502400200fc0450176007c80282f7070240a205dc5af07520e7205cc5b30a4a19244bf86250eb9028e2e58099000e028c022800f1cb1028e42f90168133001c04c85c90b96028c80884b10b86402c6748ced01760f1c1e280b9218a16b43a0867521d2448422883bb0aae14ac4298849161a103205dc0990b92172c0519011071602e6303900c814702642e185cb0146182405c84b10b5a06d489090ef08a213fc2a88f2c817317242e586090b86408c1e087d91869028e04c80a30b92170c2e580b920461d6481440b98b86172c05c80bb083a407a05dc5c30b9628fc586839b03623b2205cc4b10b96037455988310c0e43a422684751e5d028e2e185cb204a0f042e4903109622244051804909fe05d476840a38962443c06e409d8c0a0a7204cc5cb2012170c03cd01500f23b1c64683ef17b60246303901680f32c3420e901680ef3e041c885351c6101a628f865508d200bc27484d10b1e0e9a02fc3dd1b9d00de024804b1d6d00b64118b8a803f011413140138b6e02ea003c02d000e00dc009880b00d220dc304860701f20bbc1d990908027017c0348077003e00dc03c809d002501e6009800d000e16fc2d689b307ba0a9477783a51b25017e0348077003e00dc009800d000e16fc02f84431daa06d474d405f8026003400385bf0b1500de0168007002600dc41b8098806f00b40038837003e00dc034807703f6001c009800d0b7e077c02f82430aee2c8203bc007005a20dc0348007002600b40ca85c3083209440d4816680bf001c009800d0b7e129417c906f072e3b9a01bc013006e0e443039036806f01a400f8037000e004c00685bf0146001c009802d032a0dc400685bf080643fc0f7835b057a124c43481e308d60ef402f80d102aa01dc2058233076e20bc3f28a9f1db20c7476a4037803e004c01685cf000e00dc36e839107a900de009800d000e00b410a8195072200dc1288f352066375481d81ad04fe12c47c487a504c901a60c8802d803e0244016806900f2181c7798429210d01e600380690122007c009800d018d01a60168091003e01a436e80790172181c05f80c1009204040038013001a0aea080c0070b7e41ec482810a8183004c0068eeb04523be205fc6070026069400388870c9a16fc147851f091607441f681710c4a13b4382868305ca063205cc66100f3004c0348391005a024400f8007001a16fc03c86070aca3b84352896120aa23ec0e040698122007c0038013001a16fc03480bf018202fc05c801f00d200b40488013001a001c2df89b90b5a26bc22181f9104e0be486d8eef0bc23a9a05fc013013202e4016809100260e440cc40b980d2024400f8007002600342df80b9017e030630382ef0c1217fc84840bf817200b400f80690122004c00680070b7e110c4d982a51dde3a9c2728d928173004c03c80998722153203cc01f005a0244009800d000e16fc1c8836880d300b400980070a1202442df80990b12198401680910026003416f80c0805b00b40488013000e077c080841900d202e40d880bf00f2181c7ab881120e101e6048801f0026003400385bf10fe26bc8518fef1fc601e45a64101805a040408bc6070c124222080c091005a007c009800d000e031e2df89b910fe1d044d7909710062d6409540bf80260e4400f800d000e16fc82986a520c100b6009800d012202fc00f80070b7e0e4420c8c8d07de00b436e81b1018e2f6c3038101054a06ea080c10b102241ea063c091003e001c009800d0b7e056c048801f0026003400385bf0e8226bc2388fde805b02fc64683ef0832)) (q (ReplayFast.packedGroup 6 0x19c2df806880c7001c0e0806701ae3aac761851f07da102c4d4851f000e195419386251d9e0984382405b802e137a02bc209028d013e00b90b0809b00940a9403987860f2c7ec4033806609c453f40338f2a316c53f402b8b42164c097810e802f001c3038039002e1824815802b201a13641b28fc0805700e400b86070c12013402280072056440c88c877f21d2013c015816d00ae02a47658175022213fc00a901712a21dc405f402b8c0e182401c8007205600cc7e084470055015e022805b07de043a027c6070072001c797402b8c0e182401c8007205600543b89017009a0114015404d8072181c00383911cb900e600b8607004a013c0318039009a015c00883910b8204fc0998b55020607dc1318ef9210e3a441e5851480af0134031804f002e181c02b83cb0786209413181d480af018c0008835220642e43bb804d0072172c02788870c0e22445a684a100ae159426081d480af013401c85cb009e221c00b803d030a044c29f404d80c6013400b860700ae0f6c82a4057804a3bac00883910b8204cc7408b5520e202a408183cb03ee0ffa01cc0630b96013c443804d0c0e005c02b8fa320f201ac2e08c8f026641ec820803920e101ae02680250b96013c443860700c6015c83c8eeb002e415426c81b7151620a445f83b480c7013c0128607002e012402281d11c2a13641c88ee080af005c2f7804f0b96181c1ed82631f3201bc7d8404f804a013c2a680170b4e01241ed404f804a169c3038609002e00441c885c10266080c5aa908902060f2c2ac404d804a172c3038609002e09e4026804100220e442e0908f0b4e080c19380cb015204cc848812721121aec8c282fd02be24fa026c025009e153402685a6809f00942e58607002e013c4d4828f00ce07445cf84a100ae125482e4057847a005a027c5c70745013600b838901d60f6a020c3090722013201dc24d169603f201cc3cb01e1005e0038016806b17144d54017802e172c01d80350c121ea201ac0170b96221c02080350c0e37ac2858655051e015c03385c10b7636f46bc8de306d637ca01ac041002e00d401c85c1191e172c44386071bf2363c6fd80490156368201cc4470082005c2e588870072013c63a8a430c0e36b46fd84c12279013e01a804110aa181c5868d8e8083005c01fc5cb00770b2c0f040398c0e0d9a01ac025002d007e00883a8802f181c3048017003e40ac019d017051e3f0200fc6070c1240ac3038017003e00cc80682571f8100ce00b801f0c0e39740228447002a181c8068fc10ee200ae02782632051007e303860920563f040d8897f1d960fbc02482e31e5d005e00b801f0096181c15b8f2e803f005c303900d0c0e18248158447002a012c131806f2051005e3038609003e0244806902b076240346e6902b0016147c02b801701260d5a00fc607003e405c0e086090f9d007e03381350c1200ac6e98dc9003e02f406b8dcb1b8a2cfc2a78da88057181c304802b02ea00cc04880d70a3e3e1a019c175026a03b41f3901709fe147c79990071cc60bdc08f402b80ce012c304802b1da23b1c28f80bd07da05bc764402b80ce18240158c39100200cc06b8f87019202f47bf40339282005480e8fff04fa023c80c402b8096181c304802b006612f480b8067064e3cc2019c18b0006012c3ab90ab11221e148a5840b077a03dc1f6811909fe00e44b280a704460232015c18b00021d5c41a914b00560eec07b840b07d20fb41f784ff220e037c045402b897a405c03383272062032405e9022803f0e7c6e84015800e007c04c8011014617242e185cb0b5e0e44019803b006a0ba40878193025e10041968c47012a0054015803f035e12c404d8e61206206f4767403f808200fc6e8849d206101068108f2d204a18143f7403f807e373c24e902e807f1aec5d38bd507961c246e9402b9b9a40a480f9027079612c407940158b96026401d85c3003e00d400882e9021e10040978c47012a028c2e4803307220ef400a84ff02ea0fb42058063096200ac01f883121461ebc43f8041203e409c81586e9187901063028ed100821d5a031d0231ba240a40b49030802b026400f803b006a0044174810f080204bc623809507de0e442e485cb002a3984814902d08de40c200ac01f0146172404c803b006a0044174810f080204bc6238095077a23dc27c85cb0b8616bc0c98033072212c43eb86071b9a407c8138f8102521aec04d898b019a00544a5403f9cb635bc731849d1cb900ee01980990722007c05185c90b86172c01d839d1b663efc7e08fc70962127201dc03f00c6374c81890250076398a031c09d0c0a118c730403f9b9a40a480f8e5d007712c4270403381320e4400f8011014617242e185cb0b5e00ec1d683af00c60f5c1f78401065a105416e86d504ee00d401982330fbe00fc1f684ff0ada15bc2b48633102a01ac04290291e5e409c258863c810b02740a0902c80d740c4812902b205e12c435d87d117a2182c5ea403f9f863f040a08fc6806b105447a40338b5e0264008803b075a03ec0198035041e007c05185c9075e10041eb85cb00c610541de82ab07da105427f856d0ade15a447b89eb013e258c08a8f811ed63e1404e8f868077026400885af007e01ac24883050b5e0264008803f00d6048c2e5846b0722007c05185c90b2600ec4ea820f050a) (q (ReplayFast.packedGroup 6 0xc12480af17ea07cc0fa8207049a07140658001009202ea011c00f054e0054076806700060e7c2da8a070386008c08190751dde0124090407780ee03dc00a800f00ce000c00b821b038602bc83981631bd901de07b82f9210100f617c803b800640740e19076803f08dc02182e0801f007c06b8007007603540078fbd028e3ffa01dc00f003e0354003803b007a3eec1c88104809b0a0485f80de8077051c003800f003e035c079900101aa3ee40258f2907223954087823702da0fbc209402b85ee0fe2007c01f01aa00ec06b802b001e0134347804e809b007c06b802b0076003c03b80d505f2019c001804d021101de00f80d7005600ec00780d5010a027c729403b80ee00ac1c880d10076038c00f802b00060354033804d0751038e00f80d5013e394203bc14700ed034600f80d7005603541c88083827a013a03bc03b0056007c00180d500ce01dc06880831fa60ea41c8868e81a3000c015806702223cfa041c08300ce000c827804b0751020e087839107de019c001804b0752049c73740778056007c06b80d51f96253c1c8895911aa0504087403b8b9a019c89e402b803e00ac06a80d7010a020a015c003038600ac01e8147012a1c5a015c147003e03540658b0d004a3ae2011c5cb049e00ec3884021821e00ac2e5850f05260cb40118681082a067a00fc01f0042001c03b401f804206740128563009d003e00780670006100c0f7834b003e243c21a815912a901c67c380171f0238c4384823709fa44a40684021804201c4070c0071ef501c60708021010a243403885cd1f3e3c247c48c531f360b547cc40e180423e74042802102762432038c021010a243400181c31f2e3e240338c8f1f3a039c282850080430214033803d0042038406c8f79000e12ec4d4814b07de171c03840e1807a000c06d8fa712fe001c1f7814b038601c607887168043021401e88f900e2000c003814b03861c5c1e080cb01be044c3be880308f611fc07184c900ce000c14280e100ae076c0108daa81c7001c0a5825908d623e436e807100ce036432782f9050203ec14280e101c613fc02b8685025a0c0c0af895282973dac06c8f7c828f000c03380f8828b2f04055c779015505061f78127846e0192082c105009d04860fb82091bde1d5c3bc8bc4823b030c5e0410b8b8a3efa082c0451c8503ce7ff803d1ff903be7ca905920ae02cc82940e7824203cc78440b3897a0412049c02706120e4408640278762009a005c65300160d3c1d7811d0a2e07a203ed0a3015501d608d80e72231017e02180ee803f101c1b18074802f007c80780892032017c817809308fa16ec81083c1002e40b403e8051125e397c136840b0215024e02f902f011240641cf902d018201440ba84ff024d017e80180892032007c807803d05f2024c23e83810136397c49b805e81270be40a0808920320be40598dcf003e403c1e1800d0212024c0248fc300a2336c64681751f060fbc27f84b3134502ce0449019003e403c01e819a8113032c0448a3f1f8502260598f83006220b4193828f2006102c816902f05f20222059c1450166373a0a2c01f0712403a00fc01f205e409c1c88e5f09a6400a00fc3911cbe011400f80412031007e2e0839f003e40b20a1c7eb0195050672f8381204d005e00b82b48243005c0904109802e042209fc0170afd04ee00b83e28273005c85d4133802e125a097c017045d04ae00b838e8253005c2814127802e1f5a091c0170dd5047e00b8138822f005c11c4115802e0e12089c0171869044600b82fe8217005c6274105802e0512080c017071503ee00b877481f3005c4d740f7802e1f8a079c017115903c600b8bda81d7005c39c40b7802e02da074c01717c5037e00b90c481bb005c84f40d1802e186a067c0170455033600b90c08197005c3a040c780a20306024804e817f0f3419540bd802e12b205dcef11c22079476a406b802e01aa048c6bd0122362205cc017232502d610382d103ad02ae00b887e815300543b8409f808a013a028c09f00a20e4476240a3802e214204fce0b0a6a3b2a04ec4750131014600b80511d8e25cc74c409b802e16b204cc0170b29025600b86608127012c092409187860f2c76f408f8b960782046c4bd054e13ba045c2a70f41021e77180871dda022c0038ecd002e16b43bd8017011e16b4890808c811f005c1048349058a15ea046c03d1b220f0c1dc87dd0942044c758408b802e3bf40438eed1dc6161433a4087802e021c7588ee301163bd41e081391dfa001c76685cd0ca60c1c02d408b802e001c76683491b220f0c09c8efd0ca6137400181c2810f035c771819b002e125c6c8405180a23b0a030c0d9070e053c0c34051802e014476780631da216b43a091210fd6021c2908ecb00c23aac045840b09fa382c0f3814f1b0a0a34762408b905a021a030c9ef00c1021e765801700a23b3c0318ed10e82200c75a82fb172e3aac06b80871d9a193c2df83871d8a13746c2800913c5021e00b80631da23ad417d90c31d31014602880d9010a3ad2028c05121b2382c022808a80a301446c2865300c63b440438ec48117018c76885c100220494761405186ea01447628ec90ca6016a028c00b02863b3432985c100a211ac7658e9900c63b441a28ec2810b012c02740638a32018a037c017156501ae0a990b080d3) (ReplayFast.packedGroup 6 0x35bc23a89f71b9900a60048d98802f000402b80251b9100460038057003600946e3400389fa0fd423c4001800e000c0008011002d000e00c8003002300140148011001a0fb451e83eb0816102401884a1007900a600680250a4201aa013c14301d1008e468824f090d008602580451ca1005e0278049008a012c028801900da390a00ac09f1cad000600c804f008a0002007c3c3078235da000c04f000a0004008800f002700942b0400f8012003c09980951aed003e00080090096004c5f58297001e00541e180231c5e394c18784ef0a423a54250802e802b008c6bf400f80022d2c5f58297048216ec2e382f912ce1ff43f280cf046602d401a8bbc8017091c12580548003001c00c800f071a002c00a80210ca608c41ba8001002d008600c801301ba2b9c3f282a71cc213f481440179cb6407c7df85810839002e32a8029004200e402985b509d21344005858f05e1003e00c8013001e013400a805100820a3c01c8049201a395c0df802b1f75003e00c801305f2037457387e5054e009c00885c1001e03e400b4027a01a133472b401380ae004c01380c10266360a013c0130086004c1c885630ec6025c00980c1008d004e012800700ae004c3d88c8d07de106441680271ef6201c03840278266032c51f8da68027193c0098c8d07de01643278027006e038202cc0071efd015e004800480a700e4034404d8f620052023c0631d65010e0608eae807b01f41dd403b855a0acc02a40018002016a01cc00104cd00de000811680630004069402f800205f2014c001005d008e00081c0804300045cf401d8002058200dc0110009005600a809f1cc5005600d9013002a04cc6e9401b900e031a00cc001222900560008936801f00c4030400b89760052002c0050003003c05e80008007027c72a4001800e019c001802301f20064000800b0046003c06c80670006006c01b81db050a00e4010802902360f2c046810719be032c04d80b70efa1e7c401912105360a845e0801d132203941408a97076e07fc2128537062612e42538792804300dc010800300ce076c14280d9073a003c00184bd01ea231c04540398006070c0078fef097a03d404583bd0232046c6408dba806f000c0e1800f01b2082401b8dbb1fde046c25e808d011600e414580271fd900de10481f7001e036401480ab178900a66e084bd016601bc6df80271b6d0086033800301fd006e000800b00ce008200cc00b00020364033801900363c94010c65316a9006e00580030002070c00c882b0046003c06c84bd016601bc12d80271e3500660a380228017008c005814711ad002e01180010032051c06c8db300163eec04a8fbf02ee0a140144017864e3f12005c0d900ce000c01380170516006c0868fc11f8e0084052846b0015006e06c803a8033008c00080d90032006c01b803b9f82009c00b80d900ce43fc049846b068a3f1a01bc0670006013c02380c500a1006e01380170516057406c81048033008c000801900360f0c0078067000600a414281db03ee0512014c0d900ce00842648fc70192042c4d4401b80520f0c0078067000607640fb811c8033008c007800101b2019c0018fbb19da33a400c8e570052077401b81d9014e07dc061801a806f03640018072805308cc07540198046003c00080670006010c02f816d0eb60a141458287051201d43c081dd03b60224235823303ee193c514806500b210e434183310a6602c41e4801909020cd43c5885a8047000401180d9010a3ee2011c00101b2013c012803680433f14095800e8003003c07680db0042001c7958fff000240240118a07203606bc03780f7002e00a400380211ffe00f406640298042003c7ff864d022a04a4172872912f5008e01080071e563ffc0009009001e03b406d9017004612843c787a700520084033897f02e60fbc09890148053405c80e818f00de005c0e790148047001c0108f2b1ffe000480480670046005c0c7901d02e601e2011c021000e3ffc000900900f2192c00780ed0006171405640218052000c0e181df00ce008481f800101f220aa010c00f0006019c02681f703b2076c01085cd050a008c822803b023d008e01481df001e000401180b6809b019c047800f01da036c09a803b00ce000c02680571e6e01dc7128045024a055c02989fe80ef0e4401440578052077c0078439000201141c888ba809b00a40ef804c807700a40ef83bd079605fc01d804d9bae00046ce403b801e03b4033805702f63202014c03b0052013400181c3001e026c8908077012a41d203bc4bd00de154a026c067011d00ee0148003038600ec04a903e807700a403385cd227a077c0268095007501360018067024a01240e18095004a3ba2014c067206600545aa80250052194476e835d20b500a600181c320a6019c00a81e11bc20f2c819800f01da416407784670a0a14ea011c2a71ea500860e481f3005207c2000c00f00ce0004011829700421f345034021802a000c1248a0503ea093402a8003140a070c03387cd095e0082011c00100ce000c01181c3049228143e684af01fa008402a4023800202a4573901c8003008c00080cc80470004011804d002d008e0118297002a09240578bf503e607d4103824d038a01dc026c28b009901de033800321020794741400180ee0a5c011800105f24072000c01500ce)))) (q (q (ReplayFast.packedGroup 4 0x1140b690b705ee052440040158026006401f8017002a0076000801d1b72048c6eb401d920a36ec0918dd8802f000400e8017026e11d423981231e4500760008082802f0f0c08940159b36048c6cb4013801e006401f8022801f005c1a88005002a075c00982bf03da314c0074017800a006401f800b002b16fc007c03f0032003a005c1d703d601ea002c233003200fc0058331002a001415c800d001f027c04d8827001d003614b80190b7e094c326809f06be03343478138800b002c19882330032004c01f800504820db400682be800b002c1b68013000900560058323065e00740d3836d0026005412080058cd6072c002401580160c8c197801d034e004c1b682bf066208cc00c803f001b005406e80a30fca42e4074800d1aee1c546b5401580020f0c013811308d600b432580a080170064009803f001608fc5cc8371002a00cc33540158002006411f8299009e00840c183b30279004e00c8012801f0004016800f0729004e1bf8377047e081c01f801503ae0a440008012802b00042df8013809e01140168099027d00360008deb00ba37a2004c0070032004c02740078012001c00c80148013001c00b809b104e0014004800d013a3cbc6cc807f1c3d005e002800d0002001c04f8e58802300440038017004a001400680090052) (ReplayFast.packedGroup 3 0xc1428297003200fc04f8001005a02dc734812f1ae1000e001800584162342001c005000616bc0f681d6800700040098005052e006401f80150b7e002c0c48017003e000c72489051c95000e000803f0032003c15c8013000a081401d80150b7e0a5c0058189002e007c00e8feb1fc63f3411b84750006003438e8ff0803b00fc00c8013000a00542df82970016062400b801f004202fc00e4021800224147f2401f9e3e365c79080bf1c39005e00b801f02463cec6cd80bf1e71007e0918e20802f000400b80a30246007485c8e690636399a00bc001002e0084106801f120a4102010c001209240fc11b84f0802f)) (q (ReplayFast.packedGroup 2 0x36041d98d928017000414b803f0182021c2c2811316a60f0c07b8d80800b000c0048007195e082c060803f000a024400c809f11d23812002c00101223bac19580191c21000e003800917ea006414b8003050a0014149800b05320602005c011001602dc000809f1ccd002e1e180b7013e04047374005800a) (q (ReplayFast.packedGroup 1 0x2c06082970136003405c83ef00023a6c0408ae71d2e25fc7544001800202e41f780cb11d228fc76a8ebb15ce25fc778400d80021af41e1880b1b16) (ReplayFast.packedGroup 0 0x1b000e00240018005007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35451 : (runProg 6 (evenMask 217) (s35451,get4 s35451 0) p35451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [63] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h35 h50 h51 h57 h67 h69 h74 h82 h85 h89 h101 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u99 := (R u35 Z1765 35)
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u119 (R u113 (R u101 Z2719 101) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u33 := (R u49 (R u35 (R u1 Z1675 1) 35) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s35451 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33),Z3560,(R (R Z7583 u89 89) u118 118),(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17) u33 33)⟩,⟨Z1014,Z5185,Z1014,Z1014⟩,⟨(R u101 Z1955 101),(R Z5988 u89 89),(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2679,Z6882,Z2679,Z2679⟩⟩,⟨⟨Z302,Z3769,Z7831,Z302⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5310,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2157,(R Z6184 u74 74),Z2157,Z2157⟩,⟨Z2995,(R Z7017 u118 118),Z2995,Z2995⟩⟩,⟨⟨Z542,Z4764,Z542,Z542⟩,⟨(R (R Z1513 u85 85) u89 89),Z5496,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2302,(R Z6506 u89 89),Z2302,Z2302⟩,⟨(R Z3155 u117 117),Z7172,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z697,Z5016,Z697,Z697⟩,⟨(R u96 Z1653 96),Z5732,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2458 48),(R Z6731 u74 74),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3375,(R Z7327 u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3633,Z7620,(R (R Z165 u2 2) u3 3)⟩,⟨(R u21 Z1056 21),Z5230,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨(R u48 Z2035 48),(R Z6036 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 Z2822 119),(R (R Z6906 u74 74) u89 89),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3832,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1372,Z5370,Z1372,Z1372⟩,⟨Z2189,Z6242,Z2189,Z2189⟩,⟨Z3032,(R Z7047 u74 74),Z3032,Z3032⟩⟩,⟨⟨Z587,Z4803,Z587,Z587⟩,⟨(R u96 Z1546 96),Z5547,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u101 Z2339 101),(R Z6552 u118 118),(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3203,(R (R Z7197 u74 74) u118 118),Z3203,Z3203⟩⟩,⟨⟨Z747,Z5066,Z747,Z747⟩,⟨Z1755,Z5771,Z1755,Z1755⟩,⟨(R u112 Z2481 112),(R (R Z6759 u74 74) u118 118),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3424,Z7377,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3672,(R (R Z7713 u89 89) u118 118),(R u1 Z195 1)⟩,⟨Z1148,Z5253,Z1148,Z1148⟩,⟨(R u112 Z2073 112),Z6092,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2865 u55 55),Z6931,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z380,Z3866,Z380,Z380⟩,⟨Z1411,Z5416,Z1411,Z1411⟩,⟨Z2225,Z6298,Z2225,Z2225⟩,⟨Z3073,Z7081,Z3073,Z3073⟩⟩,⟨⟨Z632,Z4857,Z632,Z632⟩,⟨(R u32 Z1578 32),Z5652,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2376 112),Z6652,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3264,(R (R Z7247 u74 74) u89 89),Z3264,Z3264⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5110,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u35 Z1821 35),Z5834,(R u35 Z1821 35),(R u35 Z1821 35)⟩,⟨(R u113 (R u82 Z2558 82) 113),Z6791,(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,⟨Z3456,(R Z7418 u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z284,Z3721,Z7757,Z284⟩,⟨(R u32 Z1218 32),Z5284,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2130 u97 97),Z6142,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6969,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z475,Z3884,Z475,Z475⟩,⟨(R u96 Z1457 96),Z5453,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),Z6344,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3108,(R Z7132 u118 118),Z3108,Z3108⟩⟩,⟨⟨(R Z665 u69 69),Z4932,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u32 Z1631 32),Z5697,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u48 Z2408 48),Z6708,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3324,(R (R Z7285 u74 74) u118 118),Z3324,Z3324⟩⟩,⟨⟨Z941,Z5144,Z941,Z941⟩,⟨Z1870,Z5871,Z1870,Z1870⟩,⟨Z2660,Z6841,Z2660,Z2660⟩,⟨Z3517,Z7452,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3572,Z7590,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1018 82),Z5197,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z1976 u118 118),Z6004,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u49 (R u21 Z2699 21) 49),Z6886,(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩⟩,⟨⟨Z310,Z3794,(R Z7836 u118 118),Z310⟩,⟨Z1313,Z5330,Z1313,Z1313⟩,⟨Z2164,(R Z6206 u74 74),Z2164,Z2164⟩,⟨Z2999,(R Z7022 u118 118),Z2999,Z2999⟩⟩,⟨⟨Z550,Z4771,Z550,Z550⟩,⟨(R (R Z1517 u85 85) u89 89),Z5503,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2314,(R (R Z6514 u89 89) u118 118),Z2314,Z2314⟩,⟨Z3163,(R Z7178 u74 74),Z3163,Z3163⟩⟩,⟨⟨Z724,Z5042,Z724,Z724⟩,⟨(R u96 Z1657 96),Z5741,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2465 48),Z6738,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3388,(R Z7343 u89 89),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z181,Z3641,(R Z7625 u118 118),Z181⟩,⟨(R u21 (R Z1063 u17 17) 21),Z5236,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R u48 Z2044 48),Z6044,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u119 Z2832 119),(R (R Z6912 u74 74) u118 118),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z354,Z3849,Z354,Z354⟩,⟨Z1380,Z5377,Z1380,Z1380⟩,⟨Z2199,Z6254,Z2199,Z2199⟩,⟨Z3044,(R Z7052 u74 74),Z3044,Z3044⟩⟩,⟨⟨Z599,Z4809,Z599,Z599⟩,⟨(R u96 Z1556 96),Z5576,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2348,Z6564,Z2348,Z2348⟩,⟨Z3211,(R (R Z7216 u74 74) u89 89),Z3211,Z3211⟩⟩,⟨⟨Z764,Z5070,Z764,Z764⟩,⟨(R Z1760 u97 97),Z5778,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2485 112),Z6766,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3434,(R Z7383 u118 118),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3684,(R (R Z7718 u89 89) u118 118),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u119 Z1181 119),Z5258,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2084,(R Z6102 u74 74),Z2084,Z2084⟩,⟨(R Z2892 u118 118),Z6939,(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z391,Z3871,Z391,Z391⟩,⟨(R u32 Z1426 32),Z5431,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2234,Z6310,Z2234,Z2234⟩,⟨Z3078,Z7101,Z3078,Z3078⟩⟩,⟨⟨(R Z639 u9 9),Z4889,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1582 32),Z5659,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2386 112),Z6667,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7255 u74 74),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u82 Z920 82),Z5122,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u35 Z1827 35),Z5850,(R u35 Z1827 35),(R u35 Z1827 35)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6811,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,⟨Z3464,(R Z7434 u89 89),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z289,Z3739,(R Z7762 u118 118),Z289⟩,⟨(R u96 Z1232 96),Z5289,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2135 u97 97),(R Z6150 u118 118),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2976,(R Z6986 u89 89),Z2976,Z2976⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4736,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1472,Z5459,Z1472,Z1472⟩,⟨(R u112 Z2269 112),Z6409,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3119,Z7152,Z3119,Z3119⟩⟩,⟨⟨(R Z670 u69 69),Z4942,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1640 32),Z5706,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2428 112),(R Z6714 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3328,(R Z7292 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5150,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z5895,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨Z2667,Z6863,Z2667,Z2667⟩,⟨Z3524,Z7472,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3614,Z7595,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1028 82),Z5209,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u101 Z2007 101),Z6020,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨Z2749,Z6894,Z2749,Z2749⟩⟩,⟨⟨(R Z323 u3 3),Z3813,(R Z7848 u118 118),(R Z323 u3 3)⟩,⟨(R u82 Z1348 82),Z5353,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2176,(R (R Z6214 u74 74) u118 118),Z2176,Z2176⟩,⟨Z3018,(R Z7029 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R Z560 u67 67),Z4775,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1521 32),Z5521,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2320 u37 37),(R Z6528 u89 89),(R Z2320 u37 37),(R Z2320 u37 37)⟩,⟨Z3176,(R Z7185 u74 74),Z3176,Z3176⟩⟩,⟨⟨Z738,Z5057,Z738,Z738⟩,⟨(R (R Z1734 u2 2) u33 33),Z5745,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2473 112),Z6745,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3395,(R Z7351 u89 89),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z185,Z3647,Z7632,Z185⟩,⟨(R u21 (R Z1068 u17 17) 21),Z5240,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u48 Z2050 48),Z6063,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z6919,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z365,Z3856,Z365,Z365⟩,⟨Z1396,Z5401,Z1396,Z1396⟩,⟨(R u35 Z2203 35),(R Z6274 u118 118),(R u35 Z2203 35),(R u35 Z2203 35)⟩,⟨Z3048,Z7065,Z3048,Z3048⟩⟩,⟨⟨Z616,Z4839,Z616,Z616⟩,⟨(R u96 Z1560 96),Z5586,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2352 48),Z6632,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3235 u55 55),(R Z7225 u74 74),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z773,Z5078,Z773,Z773⟩,⟨(R u35 Z1770 35),Z5786,(R u35 Z1770 35),(R u35 Z1770 35)⟩,⟨(R u113 Z2508 113),Z6778,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3443,(R Z7390 u118 118),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z261,Z3703,(R (R Z7726 u89 89) u118 118),Z261⟩,⟨(R u119 Z1194 119),Z5262,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6110,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2930 113),Z6944,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z404,Z3876,Z404,Z404⟩,⟨(R u96 Z1440 96),Z5435,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2240 u99 99),Z6326,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3092,Z7106,Z3092,Z3092⟩⟩,⟨⟨Z645,Z4904,Z645,Z645⟩,⟨(R u96 Z1604 96),Z5668,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2390 112),(R Z6680 u118 118),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7275 u74 74),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u82 Z926 82),Z5132,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1856,Z5857,Z1856,Z1856⟩,⟨Z2645,Z6816,Z2645,Z2645⟩,⟨Z3500,(R Z7441 u89 89),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z293,Z3759,(R Z7818 u118 118),Z293⟩,⟨(R u96 Z1241 96),Z5298,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2141,Z6164,Z2141,Z2141⟩,⟨Z2984,(R Z6991 u89 89),Z2984,Z2984⟩⟩,⟨⟨Z519,Z4751,Z519,Z519⟩,⟨(R u21 Z1480 21),Z5469,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2279 112),Z6424,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3130 u57 57),Z7157,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z678,Z4980,Z678,Z678⟩,⟨(R u96 Z1645 96),Z5713,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2432 112),(R Z6720 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3337,Z7301,Z3337,Z3337⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5164,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1937,Z5954,Z1937,Z1937⟩,⟨Z2671,Z6868,Z2671,Z2671⟩,⟨Z3531,Z7478,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3618,Z7615,Z161⟩,⟨Z1040,Z5216,Z1040,Z1040⟩,⟨(R u119 (R u101 Z2019 101) 119),Z6030,(R u119 (R u101 Z2019 101) 119),(R u119 (R u101 Z2019 101) 119)⟩,⟨(R Z2757 u50 50),Z6899,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨Z336,Z3828,Z336,Z336⟩,⟨Z1362,Z5362,Z1362,Z1362⟩,⟨(R Z2185 u74 74),(R Z6226 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7040 u74 74),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z565,Z4781,Z565,Z565⟩,⟨(R u32 Z1532 32),Z5537,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2333,Z6544,Z2333,Z2333⟩,⟨Z3184,(R (R Z7191 u74 74) u89 89),Z3184,Z3184⟩⟩,⟨⟨Z742,Z5062,Z742,Z742⟩,⟨Z1749,Z5751,Z1749,Z1749⟩,⟨(R u112 Z2477 112),(R Z6751 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3413,(R Z7357 u118 118),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3654,(R Z7694 u89 89),(R Z189 u67 67)⟩,⟨(R Z1121 u18 18),Z5245,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨(R u112 Z2065 112),Z6080,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2852,Z6926,Z2852,Z2852⟩⟩,⟨⟨Z375,Z3861,Z375,Z375⟩,⟨Z1406,Z5412,Z1406,Z1406⟩,⟨(R u35 Z2207 35),Z6286,(R u35 Z2207 35),(R u35 Z2207 35)⟩,⟨Z3052,Z7072,Z3052,Z3052⟩⟩,⟨⟨Z622,Z4849,Z622,Z622⟩,⟨(R u32 Z1574 32),Z5603,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2362 48),Z6644,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u119 Z3252 119),(R (R Z7242 u74 74) u89 89),(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5091,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),Z5810,(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1789 u3 3) u33 33) 35) u51 51)⟩,⟨(R u113 Z2551 113),Z6786,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3451,(R Z7412 u89 89),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3710,Z7752,(R Z268 u2 2)⟩,⟨(R u32 Z1209 32),Z5266,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2119,(R Z6126 u89 89),Z2119,Z2119⟩,⟨Z2958,Z6964,Z2958,Z2958⟩⟩,⟨⟨(R u65 Z450 65),Z3880,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1450 96),Z5439,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2248 48),Z6338,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3103,(R Z7126 u89 89),Z3103,Z3103⟩⟩,⟨⟨Z651,Z4916,Z651,Z651⟩,⟨(R u96 Z1608 96),Z5692,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2404 48),(R Z6688 u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3320,(R Z7280 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z5140,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1860,Z5865,Z1860,Z1860⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6833 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3510,Z7447,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3763,(R Z7824 u118 118),(R Z297 u69 69)⟩,⟨(R u96 Z1247 96),Z5306,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2153,(R Z6172 u74 74),Z2153,Z2153⟩,⟨Z2990,Z6998,Z2990,Z2990⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4758,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u21 Z1484 21),Z5483,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2286 112),Z6444,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3137,(R Z7165 u118 118),Z3137,Z3137⟩⟩,⟨⟨Z690,Z5001,Z690,Z690⟩,⟨(R u96 Z1649 96),Z5718,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2436 112),(R Z6726 u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3352,Z7306,Z3352,Z3352⟩⟩,⟨⟨Z995,Z5181,Z995,Z995⟩,⟨(R Z1948 u37 37),(R Z5964 u74 74),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨Z2675,(R Z6875 u118 118),Z2675,Z2675⟩,⟨Z3553,Z7486,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3561,(R Z7585 u89 89),(R u65 Z21 65)⟩,⟨(R Z1015 u18 18),Z5186,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u101 Z1957 101),Z5990,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z2680,Z6883,Z2680,Z2680⟩⟩,⟨⟨Z304,Z3771,Z7832,Z304⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5312,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2158,(R (R Z6190 u74 74) u89 89),Z2158,Z2158⟩,⟨Z2996,Z7019,Z2996,Z2996⟩⟩,⟨⟨Z544,Z4765,Z544,Z544⟩,⟨(R (R Z1514 u85 85) u89 89),Z5497,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2305,(R Z6508 u89 89),Z2305,Z2305⟩,⟨(R Z3156 u117 117),(R Z7173 u74 74),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z720 u74 74),Z5022,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u96 Z1654 96),Z5733,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2459 48),Z6732,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3380,Z7329,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z178,Z3635,Z7621,Z178⟩,⟨(R u21 Z1057 21),Z5231,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u48 Z2038 48),Z6038,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u119 Z2823 119),(R Z6907 u74 74),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z351 u67 67),Z3842,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1374,Z5372,Z1374,Z1374⟩,⟨Z2192,Z6244,Z2192,Z2192⟩,⟨Z3035,(R (R Z7048 u74 74) u118 118),Z3035,Z3035⟩⟩,⟨⟨Z588,Z4806,Z588,Z588⟩,⟨(R u96 Z1547 96),Z5548,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2340,Z6558,Z2340,Z2340⟩,⟨(R Z3205 u118 118),(R Z7199 u74 74),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z748,Z5067,Z748,Z748⟩,⟨Z1756,Z5772,Z1756,Z1756⟩,⟨(R u112 Z2482 112),(R Z6762 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3427,(R Z7378 u118 118),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3675,(R Z7715 u89 89),(R u1 Z199 1)⟩,⟨(R u21 Z1160 21),Z5254,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u112 Z2074 112),Z6094,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2866,Z6933,Z2866,Z2866⟩⟩,⟨⟨Z382,Z3868,Z382,Z382⟩,⟨(R u32 Z1419 32),Z5417,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2227,Z6300,Z2227,Z2227⟩,⟨Z3074,(R Z7096 u89 89),Z3074,Z3074⟩⟩,⟨⟨Z633,Z4858,Z633,Z633⟩,⟨(R u32 Z1579 32),Z5653,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2377 112),(R Z6656 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7250 u74 74),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5116,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u35 Z1822 35),Z5837,(R u35 Z1822 35),(R u35 Z1822 35)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6792,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩,⟨Z3458,Z7420,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z286,Z3724,Z7758,Z286⟩,⟨(R u32 Z1219 32),Z5286,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2131 u97 97),Z6144,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6970,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z478,Z3885,Z478,Z478⟩,⟨(R u96 Z1458 96),Z5454,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2259 48),Z6346,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3109,Z7134,Z3109,Z3109⟩⟩,⟨⟨(R Z666 u69 69),Z4933,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1633 32),Z5701,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2409 48),Z6710,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3325,(R (R Z7286 u74 74) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5145,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u101 Z1899 101),Z5872,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2662,(R Z6843 u118 118),Z2662,Z2662⟩,⟨Z3519,Z7468,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3579,Z7591,(R u65 Z65 65)⟩,⟨(R u82 Z1019 82),Z5198,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1977,Z6006,Z1977,Z1977⟩,⟨Z2736,Z6888,Z2736,Z2736⟩⟩,⟨⟨Z315,Z3799,Z7840,Z315⟩,⟨Z1317,Z5336,Z1317,Z1317⟩,⟨Z2165,(R Z6207 u74 74),Z2165,Z2165⟩,⟨Z3005,Z7024,Z3005,Z3005⟩⟩,⟨⟨Z551,Z4772,Z551,Z551⟩,⟨(R (R Z1518 u85 85) u89 89),Z5505,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R Z2317 u37 37),(R (R Z6516 u89 89) u118 118),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3165,(R Z7181 u74 74),Z3165,Z3165⟩⟩,⟨⟨Z735,Z5044,Z735,Z735⟩,⟨(R u96 Z1658 96),Z5742,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2466 48),Z6741,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3392,(R Z7346 u89 89),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z182,Z3642,(R Z7626 u118 118),Z182⟩,⟨(R u21 (R Z1064 u17 17) 21),Z5237,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u48 Z2045 48),Z6050,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2833 119),(R Z6914 u74 74),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z356,Z3852,Z356,Z356⟩,⟨Z1385,Z5380,Z1385,Z1385⟩,⟨(R u35 Z2200 35),Z6266,(R u35 Z2200 35),(R u35 Z2200 35)⟩,⟨Z3045,Z7055,Z3045,Z3045⟩⟩,⟨⟨(R Z612 u74 74),Z4810,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1557 96),Z5581,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),Z6566,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R Z3232 u55 55),(R Z7220 u74 74),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨Z767,Z5071,Z767,Z767⟩,⟨(R Z1761 u97 97),Z5780,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2487 112),Z6772,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3436,Z7385,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3697,(R Z7720 u89 89),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1191,Z5259,Z1191,Z1191⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6104 u74 74),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u113 Z2921 113),Z6940,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z400,Z3873,Z400,Z400⟩,⟨(R u32 Z1430 32),Z5432,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2236 u99 99),Z6311,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3080,(R Z7102 u118 118),Z3080,Z3080⟩⟩,⟨⟨(R Z640 u9 9),Z4891,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1599 96),Z5660,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2387 112),Z6668,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7256 u74 74),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u82 Z921 82),Z5126,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u35 Z1828 35),Z5852,(R u35 Z1828 35),(R u35 Z1828 35)⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6812,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,⟨Z3465,(R Z7437 u89 89),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z290,Z3741,Z7766,Z290⟩,⟨(R u96 Z1235 96),Z5290,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2136,(R Z6152 u118 118),Z2136,Z2136⟩,⟨Z2978,(R (R Z6987 u89 89) u118 118),Z2978,Z2978⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4740,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1476,Z5460,Z1476,Z1476⟩,⟨(R u112 Z2273 112),Z6410,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3120,(R Z7153 u118 118),Z3120,Z3120⟩⟩,⟨⟨Z671,Z4953,Z671,Z671⟩,⟨(R u32 Z1642 32),Z5707,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2429 112),Z6715,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3331,Z7294,Z3331,Z3331⟩⟩,⟨⟨Z967,Z5152,Z967,Z967⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z5930,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨Z2668,(R Z6864 u118 118),Z2668,Z2668⟩,⟨Z3525,(R Z7474 u118 118),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3615,Z7596,Z141⟩,⟨(R u82 Z1029 82),Z5211,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u119 Z2013 119),Z6024,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z2750,Z6895,Z2750,Z2750⟩⟩,⟨⟨(R Z326 u3 3),Z3816,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u82 Z1351 82),Z5357,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2179,(R (R Z6216 u74 74) u118 118),Z2179,Z2179⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7030 u118 118),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z562 u67 67),Z4778,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1522 32),Z5526,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u101 Z2326 101),(R Z6530 u89 89),(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨Z3180,(R Z7186 u74 74),Z3180,Z3180⟩⟩,⟨⟨Z739,Z5058,Z739,Z739⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5746,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),Z6746,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3397,(R Z7352 u89 89),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z186,Z3649,(R Z7690 u89 89),Z186⟩,⟨Z1095,Z5242,Z1095,Z1095⟩,⟨(R u112 Z2058 112),Z6074,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z6921 u89 89),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z366,Z3858,Z366,Z366⟩,⟨Z1403,Z5404,Z1403,Z1403⟩,⟨(R u35 Z2204 35),(R Z6276 u118 118),(R u35 Z2204 35),(R u35 Z2204 35)⟩,⟨Z3049,Z7067,Z3049,Z3049⟩⟩,⟨⟨(R Z617 u74 74),Z4841,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1561 96),Z5597,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2359 48),(R Z6634 u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3236 u55 55),(R Z7226 u74 74),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z774,Z5083,Z774,Z774⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u51 51),Z5787,(R (R u35 (R Z1786 u33 33) 35) u51 51),(R (R u35 (R Z1786 u33 33) 35) u51 51)⟩,⟨(R u113 Z2512 113),Z6780,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3445,(R Z7391 u118 118),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z262,Z3704,Z7748,Z262⟩,⟨(R Z1195 u85 85),Z5263,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2110,Z6112,Z2110,Z2110⟩,⟨(R u113 Z2933 113),Z6945,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z405,Z3877,Z405,Z405⟩,⟨(R u96 Z1444 96),Z5436,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2242,Z6328,Z2242,Z2242⟩,⟨Z3094,(R Z7118 u89 89),Z3094,Z3094⟩⟩,⟨⟨Z647,Z4910,Z647,Z647⟩,⟨(R u96 Z1605 96),Z5669,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2401,(R Z6682 u118 118),Z2401,Z2401⟩,⟨Z3317,(R Z7276 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R u82 Z927 82),Z5133,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1857,Z5859,Z1857,Z1857⟩,⟨Z2646,Z6817,Z2646,Z2646⟩,⟨Z3501,(R Z7442 u89 89),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3760,Z7820,(R Z294 u69 69)⟩,⟨(R u96 Z1242 96),Z5303,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2144,Z6166,Z2144,Z2144⟩,⟨Z2985,Z6994,Z2985,Z2985⟩⟩,⟨⟨Z522,Z4753,Z522,Z522⟩,⟨(R u21 Z1481 21),Z5470,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2280 112),Z6428,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3131 u57 57),(R Z7158 u118 118),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨Z679,Z4981,Z679,Z679⟩,⟨(R u96 Z1646 96),Z5714,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2433 112),Z6721,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3339,(R Z7302 u118 118),Z3339,Z3339⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5167,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1942,Z5956,Z1942,Z1942⟩,⟨Z2672,(R Z6869 u118 118),Z2672,Z2672⟩,⟨Z3533,(R Z7480 u118 118),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3619,Z7616,(R (R Z162 u2 2) u3 3)⟩,⟨(R u21 Z1044 21),Z5217,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u119 Z2023 119),Z6032,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R Z2759 u50 50),(R Z6901 u74 74),(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨Z346,Z3829,Z346,Z346⟩,⟨Z1363,Z5363,Z1363,Z1363⟩,⟨(R Z2186 u74 74),(R Z6230 u74 74),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3026,(R (R Z7042 u74 74) u89 89),Z3026,Z3026⟩⟩,⟨⟨Z567,Z4782,Z567,Z567⟩,⟨(R u32 Z1533 32),Z5538,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u101 Z2335 101),Z6546,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3190,(R Z7192 u74 74),Z3190,Z3190⟩⟩,⟨⟨Z743,Z5063,Z743,Z743⟩,⟨Z1750,Z5752,Z1750,Z1750⟩,⟨(R u112 Z2478 112),(R (R Z6753 u74 74) u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3417,Z7359,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3656,(R Z7695 u89 89),(R Z190 u67 67)⟩,⟨(R u82 Z1133 82),Z5247,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u112 Z2067 112),(R Z6082 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2853,(R Z6927 u118 118),Z2853,Z2853⟩⟩,⟨⟨Z377,Z3862,Z377,Z377⟩,⟨(R Z1407 u89 89),Z5413,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2208,Z6288,Z2208,Z2208⟩,⟨Z3054,Z7075,Z3054,Z3054⟩⟩,⟨⟨Z626,Z4852,Z626,Z626⟩,⟨(R u32 Z1575 32),Z5618,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2363 48),Z6646,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u119 Z3254 119),(R (R (R Z7243 u74 74) u89 89) u118 118),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5097,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),Z5813,(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1791 u3 3) u33 33) 35) u51 51)⟩,⟨(R u113 (R u82 Z2552 82) 113),Z6787,(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,⟨Z3452,Z7413,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3715,Z7753,(R Z269 u2 2)⟩,⟨(R u32 Z1210 32),Z5267,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2121,(R Z6128 u89 89),Z2121,Z2121⟩,⟨Z2959,Z6965,Z2959,Z2959⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3881,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1451 96),Z5440,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2249 48),Z6340,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3104,(R Z7127 u89 89),Z3104,Z3104⟩⟩,⟨⟨Z657,Z4926,Z657,Z657⟩,⟨(R u32 Z1627 32),Z5694,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2405 48),Z6702,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3321,(R Z7281 u74 74),Z3321,Z3321⟩⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z5141,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨(R Z1865 u99 99),Z5868,(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6834 u89 89) u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3512,(R Z7448 u118 118),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3764,(R Z7825 u118 118),(R Z298 u69 69)⟩,⟨Z1255,Z5307,Z1255,Z1255⟩,⟨Z2154,(R Z6174 u74 74),Z2154,Z2154⟩,⟨Z2991,Z6999,Z2991,Z2991⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4761,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1485,Z5490,Z1485,Z1485⟩,⟨(R u112 Z2287 112),Z6446,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3144,(R Z7166 u118 118),Z3144,Z3144⟩⟩,⟨⟨Z692,Z5007,Z692,Z692⟩,⟨(R u96 Z1650 96),Z5720,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2437 112),Z6728,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3357,Z7322,Z3357,Z3357⟩⟩,⟨⟨Z996,Z5182,Z996,Z996⟩,⟨Z1950,Z5966,Z1950,Z1950⟩,⟨Z2676,(R Z6876 u118 118),Z2676,Z2676⟩,⟨Z3555,Z7488,Z3555,Z3555⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3564,(R Z7586 u89 89),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R u82 Z1016 82),Z5189,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 Z1959 101),Z5992,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨(R u49 Z2686 49),(R Z6884 u74 74),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z308,Z3773,(R Z7834 u118 118),Z308⟩,⟨Z1307,Z5314,Z1307,Z1307⟩,⟨Z2159,(R (R Z6192 u74 74) u89 89),Z2159,Z2159⟩,⟨Z2997,Z7020,Z2997,Z2997⟩⟩,⟨⟨Z545,Z4766,Z545,Z545⟩,⟨(R Z1515 u89 89),Z5498,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2307,(R Z6510 u89 89),Z2307,Z2307⟩,⟨(R Z3157 u117 117),(R Z7175 u74 74),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z721,Z5028,Z721,Z721⟩,⟨(R u96 Z1655 96),Z5738,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2461 48),Z6735,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3384,Z7330,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z179,Z3637,Z7622,Z179⟩,⟨(R u21 Z1058 21),Z5232,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R u48 Z2039 48),Z6040,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 Z2830 119),(R Z6910 u74 74),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3847,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1375,Z5375,Z1375,Z1375⟩,⟨Z2193,(R Z6250 u89 89),Z2193,Z2193⟩,⟨Z3037,(R Z7050 u74 74),Z3037,Z3037⟩⟩,⟨⟨Z590,Z4807,Z590,Z590⟩,⟨(R u96 Z1548 96),Z5573,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u101 Z2341 101),Z6560,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨(R Z3208 u118 118),(R Z7200 u74 74),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z749,Z5068,Z749,Z749⟩,⟨Z1758,Z5775,Z1758,Z1758⟩,⟨(R u112 Z2483 112),(R Z6763 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3430,Z7380,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3677,(R Z7716 u89 89),(R u21 (R u1 Z200 1) 21)⟩,⟨(R Z1173 u55 55),Z5256,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u112 Z2076 112),Z6098,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 Z2873 119),(R Z6935 u89 89),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z383,Z3869,Z383,Z383⟩,⟨(R u32 Z1420 32),Z5418,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2228,(R Z6306 u89 89),Z2228,Z2228⟩,⟨Z3075,Z7097,Z3075,Z3075⟩⟩,⟨⟨Z634,Z4861,Z634,Z634⟩,⟨(R u32 Z1580 32),Z5657,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2378 112),Z6664,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7251 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5117,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u35 Z1824 35),Z5848,(R u35 Z1824 35),(R u35 Z1824 35)⟩,⟨(R u113 Z2603 113),(R Z6807 u89 89),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3460,Z7421,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z287,Z3733,(R Z7760 u118 118),Z287⟩,⟨(R u32 Z1221 32),Z5287,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2133 u97 97),Z6146,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6982 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z3886,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1466,Z5455,Z1466,Z1466⟩,⟨(R u48 Z2260 48),Z6348,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3114,Z7135,Z3114,Z3114⟩⟩,⟨⟨(R Z668 u69 69),Z4934,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1636 32),Z5702,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2410 48),Z6712,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3326,(R Z7290 u74 74),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5146,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z5883,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,⟨Z2664,Z6846,Z2664,Z2664⟩,⟨Z3521,(R Z7469 u118 118),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3596,(R Z7592 u118 118),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1025,Z5203,Z1025,Z1025⟩,⟨(R (R Z2001 u37 37) u55 55),Z6008,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨Z2742,(R Z6890 u89 89),Z2742,Z2742⟩⟩,⟨⟨(R Z321 u3 3),Z3800,(R Z7846 u118 118),(R Z321 u3 3)⟩,⟨(R Z1329 u18 18),Z5337,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2167,(R Z6208 u74 74),Z2167,Z2167⟩,⟨Z3006,Z7025,Z3006,Z3006⟩⟩,⟨⟨Z557,Z4773,Z557,Z557⟩,⟨Z1519,Z5506,Z1519,Z1519⟩,⟨Z2318,(R Z6522 u89 89),Z2318,Z2318⟩,⟨Z3167,(R Z7182 u74 74),Z3167,Z3167⟩⟩,⟨⟨Z736,Z5053,Z736,Z736⟩,⟨Z1712,Z5743,Z1712,Z1712⟩,⟨(R u48 Z2471 48),Z6742,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3393,(R Z7347 u89 89),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z183,Z3644,Z7630,Z183⟩,⟨(R u21 (R Z1065 u17 17) 21),Z5238,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u48 Z2047 48),(R Z6058 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z6915 u74 74),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z357,Z3854,Z357,Z357⟩,⟨Z1394,Z5381,Z1394,Z1394⟩,⟨Z2201,Z6268,Z2201,Z2201⟩,⟨Z3046,(R Z7057 u89 89),Z3046,Z3046⟩⟩,⟨⟨(R Z613 u74 74),Z4811,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1558 96),Z5583,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2350 48),Z6568,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3233 u55 55),(R Z7221 u74 74),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z768,Z5072,Z768,Z768⟩,⟨(R Z1762 u97 97),Z5784,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R Z6774 u118 118),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3437,Z7386,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z247,Z3699,(R Z7721 u89 89),Z247⟩,⟨(R u119 Z1192 119),Z5260,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6106,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2924 113),(R Z6941 u118 118),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z401,Z3874,Z401,Z401⟩,⟨(R u32 Z1431 32),Z5433,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2237 u99 99),Z6322,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3081,Z7104,Z3081,Z3081⟩⟩,⟨⟨(R Z643 u9 9),Z4900,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1600 96),Z5662,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2388 112),Z6670,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7272 u74 74),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u82 Z922 82),Z5127,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1834,Z5855,Z1834,Z1834⟩,⟨(R u113 Z2616 113),(R Z6813 u118 118),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3467,(R Z7438 u89 89),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z291,Z3756,Z7767,Z291⟩,⟨(R u96 Z1236 96),Z5292,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2138,Z6158,Z2138,Z2138⟩,⟨Z2979,(R Z6989 u89 89),Z2979,Z2979⟩⟩,⟨⟨Z512,Z4741,Z512,Z512⟩,⟨Z1478,Z5467,Z1478,Z1478⟩,⟨(R u112 Z2274 112),Z6411,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3121,Z7155,Z3121,Z3121⟩⟩,⟨⟨Z676,Z4955,Z676,Z676⟩,⟨(R u96 Z1643 96),Z5708,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2430 112),Z6716,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3333,(R Z7296 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z971,Z5158,Z971,Z971⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R Z5934 u118 118),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨Z2669,Z6866,Z2669,Z2669⟩,⟨Z3527,Z7476,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3616,Z7612,Z158⟩,⟨(R u82 Z1030 82),Z5213,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u119 (R u101 Z2017 101) 119),Z6026,(R u119 (R u101 Z2017 101) 119),(R u119 (R u101 Z2017 101) 119)⟩,⟨Z2754,(R Z6896 u118 118),Z2754,Z2754⟩⟩,⟨⟨Z334,Z3823,Z334,Z334⟩,⟨(R (R Z1356 u74 74) u89 89),Z5359,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2183,(R Z6222 u74 74),Z2183,Z2183⟩,⟨(R (R Z3021 u51 51) u57 57),Z7036,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R Z563 u67 67),Z4779,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1523 32),Z5529,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u101 Z2329 101),(R Z6532 u89 89),(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3181,(R Z7187 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z740,Z5059,Z740,Z740⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5747,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2475 112),(R Z6748 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3399,Z7355,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z187,Z3651,(R Z7691 u89 89),Z187⟩,⟨(R u21 Z1099 21),Z5243,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u112 Z2061 112),Z6076,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 (R Z2839 u117 117) 119),Z6922,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z372,Z3859,Z372,Z372⟩,⟨Z1404,Z5405,Z1404,Z1404⟩,⟨Z2205,Z6282,Z2205,Z2205⟩,⟨Z3050,Z7069,Z3050,Z3050⟩⟩,⟨⟨Z618,Z4843,Z618,Z618⟩,⟨Z1572,Z5601,Z1572,Z1572⟩,⟨(R u48 Z2360 48),(R Z6636 u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u119 Z3248 119),(R (R Z7238 u74 74) u89 89),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z775,Z5088,Z775,Z775⟩,⟨(R u35 (R (R Z1787 u3 3) u33 33) 35),Z5788,(R u35 (R (R Z1787 u3 3) u33 33) 35),(R u35 (R (R Z1787 u3 3) u33 33) 35)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z6782 u89 89),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3446,Z7395,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z263,Z3706,(R Z7749 u118 118),Z263⟩,⟨(R u32 Z1203 32),Z5264,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2113,Z6118,Z2113,Z2113⟩,⟨(R u113 Z2936 113),(R Z6960 u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u65 Z443 65),Z3878,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1445 96),Z5437,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2243 48),(R Z6330 u118 118),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3099,(R Z7121 u89 89),Z3099,Z3099⟩⟩,⟨⟨Z648,Z4911,Z648,Z648⟩,⟨(R u96 Z1606 96),Z5671,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),(R Z6684 u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3318,(R Z7277 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u82 Z928 82),Z5137,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨Z1858,Z5860,Z1858,Z1858⟩,⟨Z2647,(R Z6829 u89 89),Z2647,Z2647⟩,⟨Z3505,(R Z7443 u89 89),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3761,Z7821,(R Z295 u69 69)⟩,⟨(R u96 Z1244 96),Z5304,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2145,Z6168,Z2145,Z2145⟩,⟨Z2988,Z6995,Z2988,Z2988⟩⟩,⟨⟨Z531,Z4756,Z531,Z531⟩,⟨Z1482,Z5475,Z1482,Z1482⟩,⟨(R u112 Z2281 112),(R Z6432 u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3132,Z7160,Z3132,Z3132⟩⟩,⟨⟨Z680,Z4984,Z680,Z680⟩,⟨(R u96 Z1647 96),Z5715,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2434 112),Z6724,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3341,Z7304,Z3341,Z3341⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5172,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1943,Z5960,Z1943,Z1943⟩,⟨Z2673,Z6872,Z2673,Z2673⟩,⟨Z3536,(R Z7481 u118 118),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3620,Z7617,(R (R Z163 u2 2) u3 3)⟩,⟨(R u21 Z1045 21),Z5222,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨Z2030,(R Z6034 u74 74),Z2030,Z2030⟩,⟨(R u119 Z2818 119),(R Z6902 u74 74),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3830,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1370,Z5368,Z1370,Z1370⟩,⟨(R Z2187 u74 74),(R Z6232 u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3028,(R Z7043 u74 74),Z3028,Z3028⟩⟩,⟨⟨Z568,Z4800,Z568,Z568⟩,⟨(R u32 Z1534 32),Z5540,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u101 Z2336 101),Z6548,(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨Z3191,(R Z7195 u74 74),Z3191,Z3191⟩⟩,⟨⟨Z745,Z5064,Z745,Z745⟩,⟨Z1751,Z5760,Z1751,Z1751⟩,⟨(R u112 Z2479 112),(R Z6757 u74 74),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3418,Z7360,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3658,(R Z7696 u89 89),(R Z191 u67 67)⟩,⟨(R u82 Z1138 82),Z5250,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u112 Z2070 112),(R Z6084 u118 118),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2862 u55 55),Z6929,(R Z2862 u55 55),(R Z2862 u55 55)⟩⟩,⟨⟨Z378,Z3863,Z378,Z378⟩,⟨(R Z1408 u89 89),Z5414,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u35 Z2209 35),Z6290,(R u35 Z2209 35),(R u35 Z2209 35)⟩,⟨Z3055,(R Z7077 u118 118),Z3055,Z3055⟩⟩,⟨⟨Z627,Z4854,Z627,Z627⟩,⟨(R u32 Z1576 32),Z5624,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2364 48),Z6648,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u119 Z3257 119),(R (R Z7245 u74 74) u89 89),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5104,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1818,Z5815,Z1818,Z1818⟩,⟨(R u113 Z2556 113),(R Z6788 u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3454,Z7416,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3716,(R Z7754 u118 118),(R Z270 u2 2)⟩,⟨(R u32 Z1215 32),Z5272,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2122,Z6130,Z2122,Z2122⟩,⟨Z2962,(R Z6966 u118 118),Z2962,Z2962⟩⟩,⟨⟨Z471,Z3882,Z471,Z471⟩,⟨(R u96 Z1452 96),Z5442,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2253 48),Z6342,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3105,Z7130,Z3105,Z3105⟩⟩,⟨⟨Z660,Z4927,Z660,Z660⟩,⟨(R u32 Z1628 32),Z5695,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2406 48),Z6704,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3322,(R Z7282 u74 74),Z3322,Z3322⟩⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z5142,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R Z1866 u99 99),Z5869,(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6837 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3514,Z7450,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z299,Z3765,(R Z7826 u118 118),Z299⟩,⟨(R (R Z1275 u9 9) u17 17),Z5308,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2155,(R Z6175 u74 74),Z2155,Z2155⟩,⟨Z2993,Z7000,Z2993,Z2993⟩⟩,⟨⟨Z539,Z4762,Z539,Z539⟩,⟨(R u21 Z1486 21),Z5494,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2292,Z6448,Z2292,Z2292⟩,⟨(R Z3152 u117 117),Z7170,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z694,Z5014,Z694,Z694⟩,⟨(R u96 Z1651 96),Z5724,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2456 48),Z6729,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3359,Z7325,Z3359,Z3359⟩⟩,⟨⟨Z999,Z5183,Z999,Z999⟩,⟨(R u101 Z1951 101),Z5970,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨Z2677,(R Z6877 u118 118),Z2677,Z2677⟩,⟨Z3557,(R Z7578 u89 89),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z3566,(R Z7587 u89 89),(R u65 Z62 65)⟩,⟨(R u82 Z1017 82),Z5192,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1963,Z6002,Z1963,Z1963⟩,⟨(R u49 (R u21 Z2688 21) 49),Z6885,(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩⟩,⟨⟨Z309,Z3774,(R Z7835 u118 118),Z309⟩,⟨Z1310,Z5321,Z1310,Z1310⟩,⟨Z2162,(R Z6194 u74 74),Z2162,Z2162⟩,⟨Z2998,Z7021,Z2998,Z2998⟩⟩,⟨⟨Z548,Z4769,Z548,Z548⟩,⟨(R Z1516 u85 85),Z5499,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2311,(R Z6512 u89 89),Z2311,Z2311⟩,⟨Z3158,(R (R Z7177 u74 74) u89 89),Z3158,Z3158⟩⟩,⟨⟨(R Z723 u74 74),Z5030,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1656 96),Z5740,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2462 48),(R Z6737 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3385,Z7331,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z180,Z3639,(R Z7624 u118 118),Z180⟩,⟨(R u21 Z1062 21),Z5233,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R u48 Z2041 48),Z6042,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 Z2831 119),(R Z6911 u74 74),(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z353,Z3848,Z353,Z353⟩,⟨Z1376,Z5376,Z1376,Z1376⟩,⟨(R u35 Z2198 35),(R Z6252 u89 89),(R u35 Z2198 35),(R u35 Z2198 35)⟩,⟨Z3041,(R Z7051 u74 74),Z3041,Z3041⟩⟩,⟨⟨Z591,Z4808,Z591,Z591⟩,⟨(R u96 Z1549 96),Z5574,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2344,Z6562,Z2344,Z2344⟩,⟨(R Z3210 u118 118),(R Z7201 u74 74),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z761,Z5069,Z761,Z761⟩,⟨(R Z1759 u97 97),Z5776,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2484 112),Z6764,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3433,Z7382,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3679,(R Z7717 u89 89),(R u1 Z205 1)⟩,⟨Z1180,Z5257,Z1180,Z1180⟩,⟨Z2083,Z6100,Z2083,Z2083⟩,⟨(R u119 Z2876 119),Z6936,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z386,Z3870,Z386,Z386⟩,⟨(R u32 Z1425 32),Z5423,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2231,(R Z6308 u89 89),Z2231,Z2231⟩,⟨Z3077,Z7100,Z3077,Z3077⟩⟩,⟨⟨Z638,Z4875,Z638,Z638⟩,⟨(R u32 Z1581 32),Z5658,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2385 112),Z6665,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7252 u74 74) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5120,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u35 Z1826 35),Z5849,(R u35 Z1826 35),(R u35 Z1826 35)⟩,⟨(R u113 Z2605 113),Z6808,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3462,Z7422,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z288,Z3735,(R Z7761 u118 118),Z288⟩,⟨(R u96 Z1229 96),Z5288,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2134 u97 97),Z6148,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2973,(R Z6985 u89 89),Z2973,Z2973⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4733,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u21 Z1471 21),Z5458,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u48 Z2261 48),(R Z6408 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3115,Z7136,Z3115,Z3115⟩⟩,⟨⟨(R Z669 u69 69),Z4935,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1638 32),Z5704,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2411 48),Z6713,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3327,(R Z7291 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5147,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),(R Z5887 u74 74),(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z2665,Z6847,Z2665,Z2665⟩,⟨Z3522,Z7471,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3613,Z7594,(R u65 Z68 65)⟩,⟨(R u82 Z1027 82),Z5208,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u119 (R u101 Z2006 101) 119),(R Z6012 u118 118),(R u119 (R u101 Z2006 101) 119),(R u119 (R u101 Z2006 101) 119)⟩,⟨Z2748,Z6891,Z2748,Z2748⟩⟩,⟨⟨(R Z322 u3 3),Z3810,(R Z7847 u118 118),(R Z322 u3 3)⟩,⟨(R Z1333 u18 18),Z5352,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2170,(R Z6212 u74 74),Z2170,Z2170⟩,⟨Z3009,(R Z7028 u118 118),Z3009,Z3009⟩⟩,⟨⟨(R Z559 u67 67),Z4774,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1520 32),Z5508,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2319 u37 37),(R Z6524 u89 89),(R Z2319 u37 37),(R Z2319 u37 37)⟩,⟨Z3175,(R (R Z7183 u74 74) u118 118),Z3175,Z3175⟩⟩,⟨⟨Z737,Z5056,Z737,Z737⟩,⟨Z1723,Z5744,Z1723,Z1723⟩,⟨(R u112 Z2472 112),(R Z6743 u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3394,(R (R Z7348 u89 89) u118 118),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z184,Z3645,Z7631,Z184⟩,⟨(R u21 (R Z1067 u17 17) 21),Z5239,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u48 Z2048 48),Z6062,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z6916 u74 74),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z359,Z3855,Z359,Z359⟩,⟨Z1395,Z5389,Z1395,Z1395⟩,⟨Z2202,Z6272,Z2202,Z2202⟩,⟨Z3047,Z7058,Z3047,Z3047⟩⟩,⟨⟨(R Z614 u74 74),Z4831,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1559 96),Z5585,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),Z6630,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3234,(R (R Z7222 u74 74) u118 118),Z3234,Z3234⟩⟩,⟨⟨Z771,Z5077,Z771,Z771⟩,⟨(R Z1763 u97 97),Z5785,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2506 113),Z6777,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3439,Z7387,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z249,Z3701,(R (R Z7725 u89 89) u118 118),Z249⟩,⟨(R u119 Z1193 119),Z5261,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6108,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u113 Z2927 113),Z6943,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z403,Z3875,Z403,Z403⟩,⟨(R u32 Z1432 32),Z5434,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2238,Z6324,Z2238,Z2238⟩,⟨Z3086,Z7105,Z3086,Z3086⟩⟩,⟨⟨(R Z644 u9 9),Z4903,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1603 96),Z5666,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2389 112),Z6672,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7273 u74 74) u118 118),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u82 Z923 82),Z5128,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1844,Z5856,Z1844,Z1844⟩,⟨Z2628,Z6815,Z2628,Z2628⟩,⟨Z3498,(R (R Z7439 u89 89) u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z292,Z3758,Z7768,Z292⟩,⟨(R u96 Z1238 96),Z5293,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2139,Z6162,Z2139,Z2139⟩,⟨Z2982,(R Z6990 u89 89),Z2982,Z2982⟩⟩,⟨⟨Z518,Z4745,Z518,Z518⟩,⟨Z1479,Z5468,Z1479,Z1479⟩,⟨(R u112 Z2275 112),Z6422,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3127 u57 57),Z7156,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z677,Z4959,Z677,Z677⟩,⟨(R u96 Z1644 96),Z5712,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2431 112),Z6718,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3335,Z7297,Z3335,Z3335⟩⟩,⟨⟨Z980,Z5160,Z980,Z980⟩,⟨Z1924,Z5951,Z1924,Z1924⟩,⟨Z2670,Z6867,Z2670,Z2670⟩,⟨Z3528,Z7477,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3617,(R Z7613 u118 118),Z159⟩,⟨(R u82 Z1031 82),Z5214,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z2018 101),Z6028,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R Z2755 u50 50),Z6898,(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z335,Z3827,Z335,Z335⟩,⟨Z1360,Z5360,Z1360,Z1360⟩,⟨(R Z2184 u74 74),(R Z6224 u74 74),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7038 u74 74),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z564 u67 67),Z4780,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1531 32),Z5533,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u101 Z2332 101),Z6542,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3182,(R Z7189 u74 74),Z3182,Z3182⟩⟩,⟨⟨Z741,Z5060,Z741,Z741⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5749,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2476 112),(R Z6749 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3412,Z7356,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3652,(R (R Z7692 u89 89) u118 118),(R Z188 u67 67)⟩,⟨(R u21 Z1105 21),Z5244,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u112 Z2064 112),Z6078,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2840,Z6925,Z2840,Z2840⟩⟩,⟨⟨Z374,Z3860,Z374,Z374⟩,⟨Z1405,Z5409,Z1405,Z1405⟩,⟨(R u35 Z2206 35),Z6284,(R u35 Z2206 35),(R u35 Z2206 35)⟩,⟨Z3051,(R Z7071 u89 89),Z3051,Z3051⟩⟩,⟨⟨Z621,Z4848,Z621,Z621⟩,⟨(R u32 Z1573 32),Z5602,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2361 48),Z6642,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u119 Z3251 119),(R (R Z7241 u74 74) u89 89),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z777,Z5089,Z777,Z777⟩,⟨(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),Z5801,(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51),(R (R u35 (R (R Z1788 u3 3) u33 33) 35) u51 51)⟩,⟨(R u113 Z2550 113),Z6783,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3447,Z7397,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z267,Z3708,Z7751,Z267⟩,⟨(R u32 Z1206 32),Z5265,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2116,Z6120,Z2116,Z2116⟩,⟨Z2946,Z6961,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1446 96),Z5438,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2247 48),(R Z6332 u118 118),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3101,(R Z7122 u89 89),Z3101,Z3101⟩⟩,⟨⟨Z650,Z4915,Z650,Z650⟩,⟨(R u96 Z1607 96),Z5679,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2403 48),(R Z6686 u118 118),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3319,(R (R Z7278 u74 74) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z5138,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨Z1859,Z5862,Z1859,Z1859⟩,⟨Z2648,(R Z6832 u89 89),Z2648,Z2648⟩,⟨Z3506,Z7446,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3762,Z7822,(R Z296 u69 69)⟩,⟨(R u96 Z1245 96),Z5305,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2146,(R Z6170 u74 74),Z2146,Z2146⟩,⟨Z2989,(R Z6996 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4757,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u21 Z1483 21),Z5480,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2285 112),Z6440,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3134,Z7161,Z3134,Z3134⟩⟩,⟨⟨Z688,Z4992,Z688,Z688⟩,⟨(R u96 Z1648 96),Z5716,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2435 112),Z6725,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3351,Z7305,Z3351,Z3351⟩⟩,⟨⟨Z989,Z5173,Z989,Z989⟩,⟨(R Z1946 u37 37),(R Z5963 u74 74),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2674,Z6873,Z2674,Z2674⟩,⟨Z3542,(R Z7482 u118 118),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3632,(R Z7618 u118 118),(R (R Z164 u2 2) u3 3)⟩,⟨(R u21 Z1050 21),Z5224,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨(R u48 Z2032 48),(R Z6035 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u119 Z2821 119),(R Z6904 u74 74),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3831,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1371,Z5369,Z1371,Z1371⟩,⟨(R Z2188 u74 74),Z6234,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3031,(R Z7046 u74 74),Z3031,Z3031⟩⟩,⟨⟨Z581,Z4802,Z581,Z581⟩,⟨(R u32 Z1535 32),Z5541,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u101 Z2338 101),(R Z6550 u118 118),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3194,(R Z7196 u74 74),Z3194,Z3194⟩⟩,⟨⟨Z746,Z5065,Z746,Z746⟩,⟨Z1753,Z5770,Z1753,Z1753⟩,⟨(R u112 Z2480 112),(R Z6758 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3420,Z7361,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3660,(R Z7712 u89 89),(R Z192 u67 67)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5252,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u112 Z2071 112),Z6090,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2864 u55 55),Z6930,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z379,Z3864,Z379,Z379⟩,⟨(R Z1409 u89 89),Z5415,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2212,Z6292,Z2212,Z2212⟩,⟨Z3056,Z7080,Z3056,Z3056⟩⟩,⟨⟨Z628,Z4856,Z628,Z628⟩,⟨(R u32 Z1577 32),Z5649,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2375 112),Z6650,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3260,(R (R Z7246 u74 74) u89 89),Z3260,Z3260⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5105,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u35 Z1819 35),Z5816,(R u35 Z1819 35),(R u35 Z1819 35)⟩,⟨(R u113 (R u82 Z2557 82) 113),Z6790,(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,⟨Z3455,Z7417,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3719,Z7756,(R Z272 u2 2)⟩,⟨(R u32 Z1216 32),Z5280,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2128,Z6132,Z2128,Z2128⟩,⟨Z2965,Z6968,Z2965,Z2965⟩⟩,⟨⟨Z472,Z3883,Z472,Z472⟩,⟨(R u96 Z1456 96),Z5448,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),Z6343,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3107,Z7131,Z3107,Z3107⟩⟩,⟨⟨Z663,Z4931,Z663,Z663⟩,⟨(R u32 Z1629 32),Z5696,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2407 48),Z6706,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3323,(R (R Z7284 u74 74) u118 118),Z3323,Z3323⟩⟩,⟨⟨Z936,Z5143,Z936,Z936⟩,⟨(R Z1869 u99 99),Z5870,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2659,(R Z6838 u89 89),Z2659,Z2659⟩,⟨Z3515,Z7451,Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z300,Z3767,Z7830,Z300⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5309,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2156,(R Z6176 u74 74),Z2156,Z2156⟩,⟨Z2994,Z7016,Z2994,Z2994⟩⟩,⟨⟨Z541,Z4763,Z541,Z541⟩,⟨Z1489,Z5495,Z1489,Z1489⟩,⟨Z2295,(R Z6494 u89 89),Z2295,Z2295⟩,⟨(R Z3153 u117 117),Z7171,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z695,Z5015,Z695,Z695⟩,⟨(R u96 Z1652 96),Z5727,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2457 48),Z6730,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3372,Z7326,Z3372,Z3372⟩⟩,⟨⟨Z1008,Z5184,Z1008,Z1008⟩,⟨(R u101 Z1954 101),Z5980,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2678,Z6881,Z2678,Z2678⟩,⟨Z3559,(R Z7581 u89 89),Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35451 ok35451)
