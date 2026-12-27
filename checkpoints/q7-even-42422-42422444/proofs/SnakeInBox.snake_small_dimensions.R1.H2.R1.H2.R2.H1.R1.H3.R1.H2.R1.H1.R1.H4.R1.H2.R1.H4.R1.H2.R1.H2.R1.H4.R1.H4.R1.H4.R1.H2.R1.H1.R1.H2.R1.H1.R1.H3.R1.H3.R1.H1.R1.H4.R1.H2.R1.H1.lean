import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s39470 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 3522857) (lf 9002749782979330211866) (lf 2113542)) (node (lf 1351843) (lf 1080981569252753494) (lf 1351843) (lf 1351843)) (node (lf 2105529) (lf 9372080995515052818484) (lf 2105529) (lf 2105529)) (node (lf 6376054863) (lf 7231763262812585050120) (lf 6376054863) (lf 6376054863))) (node (node (lf 1207006484530167821) (lf 3539297) (lf 909817292870205476) (lf 1207006484530167821)) (node (lf 4094009357) (lf 9371927853336512643088) (lf 4094009357) (lf 4094009357)) (node (lf 44535388921925) (lf 725164211529007112) (lf 44535388921925) (lf 44535388921925)) (node (lf 138554573144236) (lf 945830696726446088) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 10403111059) (lf 810737553325326360) (lf 945863681269973060) (lf 10403111059)) (node (lf 134702591025317) (lf 8043600157037493141532) (lf 134702591025317) (lf 134702591025317)) (node (lf 120410819158163) (lf 945844442500841494) (lf 120410819158163) (lf 120410819158163)) (node (lf 1117028513516011702) (lf 76974002126860) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 102814874558611) (lf 837765199141748782) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466222637210) (lf 9372026940224896368670) (lf 104466222637210) (lf 104466222637210)) (node (lf 14564384969) (lf 141298385240102) (lf 14564384969) (lf 14564384969)) (node (lf 3293443) (lf 78073513754638) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1543577607) (lf 3359031) (lf 1107970178647736346) (lf 1543577607)) (node (lf 1368103) (lf 7600743184681767469072) (lf 1368103) (lf 1368103)) (node (lf 116561924391109) (lf 7822338323837052616762) (lf 116561924391109) (lf 116561924391109)) (node (lf 761945) (lf 6051225685288554807304) (lf 761945) (lf 761945))) (node (node (lf 7526974222789667537028) (lf 3375481) (lf 91267652796454) (lf 7526974222789667537028)) (node (lf 7449468943) (lf 6715425574329711493144) (lf 7449468943) (lf 7449468943)) (node (lf 121509793849485) (lf 1107974028146950152) (lf 121509793849485) (lf 121509793849485)) (node (lf 1657395039200477232) (lf 9076437672385918910476) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 30238247673863) (lf 819744752848519196) (lf 111058862587978) (lf 30238247673863)) (node (lf 93694038668630720082395158) (lf 8043735265026314502172) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7852433477) (lf 84671052791834) (lf 7852433477) (lf 7852433477)) (node (lf 69827377979483) (lf 693632411296284686) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1286173) (lf 954862087988478004) (lf 1286173) (lf 1286173)) (node (lf 12685107373) (lf 6862999539014284247086) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195859) (lf 17247977522) (lf 67626341195859) (lf 67626341195859)) (node (lf 3326221) (lf 7453223278585886048278) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9740061028098951421958) (lf 3424585) (lf 945840592331096090) (lf 9740061028098951421958)) (node (lf 100067236438178) (lf 9150296708473952649232) (lf 100067236438178) (lf 100067236438178)) (node (lf 14564270277) (lf 9372081006510169096264) (lf 14564270277) (lf 14564270277)) (node (lf 1777825) (lf 9002749773083725561864) (lf 1777825) (lf 1777825))) (node (node (lf 9961593105864873598982) (lf 3441021) (lf 1098969576329035814) (lf 9961593105864873598982)) (node (lf 3288702993) (lf 6346391615862070296604) (lf 3288702993) (lf 3288702993)) (node (lf 14027448463) (lf 945844441829752844) (lf 14027448463) (lf 14027448463)) (node (lf 139104664576181) (lf 9076536751577721241612) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782161559) (lf 837759151492251678) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655849) (lf 8855220868584682405918) (lf 3825655849) (lf 3825655849)) (node (lf 65426781003799) (lf 747687706754334756) (lf 65426781003799) (lf 65426781003799)) (node (lf 14020102025498824769596) (lf 738668412401909774) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 34636696870935) (lf 900822190994817082) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228309023) (lf 9297996778346138517550) (lf 4228309023) (lf 4228309023)) (node (lf 999920078253867210) (lf 1157560357721391178) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3375385) (lf 945838390623223830) (lf 3375385) (lf 3375385)))) (node (node (node (lf 900812294652559497) (lf 3195219) (lf 909817289648783396) (lf 900812294652559497)) (node (lf 11879653541) (lf 8043591143241168617488) (lf 11879653541) (lf 11879653541)) (node (lf 181425459003467) (lf 9298239996915272777818) (lf 181425459003467) (lf 181425459003467)) (node (lf 16644964552) (lf 1107960283043086344) (lf 16644964552) (lf 16644964552))) (node (node (lf 9346855575561) (lf 837759150552727568) (lf 111058862293042) (lf 9346855575561)) (node (lf 32439284441139) (lf 8043537106642709839900) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027448525) (lf 945844441963970574) (lf 14027448525) (lf 14027448525)) (node (lf 8121147447) (lf 76974001635340) (lf 8121147447) (lf 8121147447))) (node (node (lf 972865490711134344) (lf 981877088682983464) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12416524441) (lf 9150422816960100646942) (lf 12416524441) (lf 12416524441)) (node (lf 16577716439) (lf 91268122558502) (lf 16577716439) (lf 16577716439)) (node (lf 140754602934462) (lf 7453367389375915655182) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 105014031999119) (lf 981896879892283468) (lf 105014031999119) (lf 105014031999119)) (node (lf 516145) (lf 9298239972726016966702) (lf 516145) (lf 516145)) (node (lf 14832853205) (lf 134151224115316) (lf 14832853205) (lf 14832853205)) (node (lf 3408159) (lf 945838392502534166) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204363) (lf 3260715) (lf 7231871359099246788634) (lf 1204363)) (node (lf 1315079681447624741) (lf 1080983768276009050) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 9445588753034933305504) (lf 9371846809433940754486) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070935) (lf 9076437670186895654920) (lf 14967070935) (lf 14967070935))) (node (node (lf 112711552835723) (lf 3375473) (lf 945846089889234980) (lf 112711552835723)) (node (lf 12684992677) (lf 5829873772398985314328) (lf 12684992677) (lf 12684992677)) (node (lf 51132458639373) (lf 747672313591545864) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523751535) (lf 9076897037348888281096) (lf 8523751535) (lf 8523751535))) (node (node (lf 3557007385) (lf 927831143637172248) (lf 1098986069003452484) (lf 3557007385)) (node (lf 134153036562613) (lf 7822257242551085383708) (lf 134153036562613) (lf 134153036562613)) (node (lf 133605361344659) (lf 1098966829831716886) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872528070710259286072) (lf 6051207674188580175886) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 120407194820755) (lf 954858789453594670) (lf 120407194820755) (lf 120407194820755)) (node (lf 1548349) (lf 9371783751342576058408) (lf 1548349) (lf 1548349)) (node (lf 16711885013) (lf 141300800766002) (lf 16711885013) (lf 16711885013)) (node (lf 3416479) (lf 6051225692985136201750) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2617434119) (lf 3375425) (lf 882790196742488090) (lf 2617434119)) (node (lf 3691323431) (lf 5829873768000938803216) (lf 3691323431) (lf 3691323431)) (node (lf 14430101705) (lf 8855364999165921312826) (lf 14430101705) (lf 14430101705)) (node (lf 106390194915959185433296928) (lf 7453178234893030866952) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 7527046286980976582788) (lf 3473785) (lf 9002893904764476096550) (lf 7527046286980976582788)) (node (lf 855780697969049742) (lf 9371765728147973521432) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121509793800333) (lf 1157503178955145228) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662547) (lf 7231799293808627335180) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830836371463) (lf 954852741669879836) (lf 115456909099090) (lf 47830836371463)) (node (lf 105015642742935) (lf 9150566931048665137180) (lf 105015642742935) (lf 105015642742935)) (node (lf 134705007206611) (lf 1157536165243994138) (lf 134705007206611) (lf 134705007206611)) (node (lf 1702429936701104186) (lf 693632415322816526) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 51129237069837) (lf 1135006073083625524) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685058205) (lf 7600878309163263246382) (lf 12685058205) (lf 12685058205)) (node (lf 50033349713947) (lf 141300398407748) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375377) (lf 9076536757075279380502) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110510650499205) (lf 3162443) (lf 9076897047244492931098) (lf 110510650499205)) (node (lf 22542605918217) (lf 6420241635954756255760) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399305) (lf 9372062994310682837068) (lf 14027399305) (lf 14027399305)) (node (lf 1990891) (lf 7231871349203642138632) (lf 1990891) (lf 1990891))) (node (node (lf 113810124972175) (lf 3359103) (lf 1098969576731738150) (lf 113810124972175)) (node (lf 7583703057) (lf 7379409283991684235292) (lf 7583703057) (lf 7583703057)) (node (lf 14966972559) (lf 1157559254048997388) (lf 14966972559) (lf 14966972559)) (node (lf 136905641074869) (lf 7453232280287582666764) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 118209782210711) (lf 981874339568369694) (lf 118209782210711) (lf 118209782210711)) (node (lf 3825639449) (lf 6862999530218191224862) (lf 3825639449) (lf 3825639449)) (node (lf 14564384979) (lf 1157536165915082788) (lf 14564384979) (lf 14564384979)) (node (lf 16980353213) (lf 7748380186566983991310) (lf 16980353213) (lf 16980353213))) (node (node (lf 52231030431771) (lf 963872585778118714) (lf 52231030431771) (lf 52231030431771)) (node (lf 8523341855) (lf 8855364992568851546158) (lf 8523341855) (lf 8523341855)) (node (lf 990912328639266970) (lf 141301337931858) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3490073) (lf 82471559774230) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10403045515) (lf 3342675) (lf 1107975676205875236) (lf 10403045515)) (node (lf 12416524425) (lf 7896044212248988041232) (lf 12416524425) (lf 12416524425)) (node (lf 113813212455051) (lf 9372063014101892137072) (lf 113813212455051) (lf 113813212455051)) (node (lf 136355549610152) (lf 882780301137838088) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 82209907356971112272592904) (lf 954852740864573456) (lf 115456908869682) (lf 82209907356971112272592904)) (node (lf 168229171806259) (lf 6862972507520915324956) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027432137) (lf 88520216494094) (lf 14027432137) (lf 14027432137)) (node (lf 69826975031351) (lf 882782500966400012) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1269787) (lf 1144006675268616232) (lf 1269787) (lf 1269787)) (node (lf 4094124059) (lf 8043699237328807100446) (lf 4094124059) (lf 4094124059)) (node (lf 1777753) (lf 909818389160312865) (lf 1777753) (lf 1777753)) (node (lf 1056889) (lf 9076680867865308987406) (lf 1056889) (lf 1056889))) (node (node (lf 8191210140627843104918) (lf 1144026466477916236) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96718788214909369626001440) (lf 9372080992216517935150) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832804045) (lf 5239505895649074839560) (lf 14832804045) (lf 14832804045)) (node (lf 3522847) (lf 1098960780236013590) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 9463472261) (lf 3391789) (lf 9002758790178584969242) (lf 9463472261)) (node (lf 160532187676709) (lf 1144046257687216240) (lf 160532187676709) (lf 160532187676709)) (node (lf 1459212463857270853) (lf 8043735279319965663286) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038159) (lf 675614714251886600) (lf 14967038159) (lf 14967038159))) (node (node (lf 95118293082253) (lf 3482023) (lf 1098968477220110372) (lf 95118293082253)) (node (lf 1433647) (lf 6420178589958019465240) (lf 1433647) (lf 1433647)) (node (lf 12249052440094493409292) (lf 1157532865501102088) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 62129856700463) (lf 6051171644292049518604) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 151736094523416) (lf 1080953530968047640) (lf 1098986069406154820) (lf 151736094523416)) (node (lf 1499191) (lf 9297996768450533867548) (lf 1499191) (lf 1499191)) (node (lf 1089990970819895442) (lf 88520753365014) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 136905775554745) (lf 7453160223793056235534) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 120409073868947) (lf 1116988376039227438) (lf 120409073868947) (lf 120409073868947)) (node (lf 8389107771) (lf 9371765739143089799212) (lf 8389107771) (lf 8389107771)) (node (lf 16711884953) (lf 17247879218) (lf 16711884953) (lf 16711884953)) (node (lf 3547567) (lf 7453178242589612261398) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541129293831) (lf 3506497) (lf 7748542322750639390746) (lf 22541129293831)) (node (lf 3154436103) (lf 7600761199080276983824) (lf 3154436103) (lf 3154436103)) (node (lf 1753294) (lf 8855419042361449857082) (lf 1753294) (lf 1753294)) (node (lf 2105567) (lf 9076491713382424199176) (lf 2105567) (lf 2105567))) (node (node (lf 43432789811215) (lf 3219847) (lf 909818391576526886) (lf 43432789811215)) (node (lf 855780697969049742) (lf 7822338305145354944536) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1695823) (lf 1157509776025010188) (lf 1695823) (lf 1695823)) (node (lf 68727597867093) (lf 675616918106980364) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10256777031044749778950) (lf 1116982328255512604) (lf 134148606820462) (lf 10256777031044749778950)) (node (lf 855785096552431766) (lf 9372062967922403770396) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 9003002018649834406084) (lf 141297579835418) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2072701) (lf 6125057700878335901710) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730843) (lf 927841589735833654) (lf 121508719730843) (lf 121508719730843)) (node (lf 16980091037) (lf 9297978763947629002798) (lf 16980091037) (lf 16980091037)) (node (lf 104576584825608357357895706) (lf 1107993271278157892) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3490065) (lf 7453232285785140805654) (lf 3490065) (lf 3490065)))) (node (node (node (lf 92919001391241) (lf 3342667) (lf 7231871364596804927524) (lf 92919001391241)) (node (lf 10920724719606218129416) (lf 9371720687753653223440) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 13490495625) (lf 9372026969911710318676) (lf 13490495625) (lf 13490495625)) (node (lf 974959) (lf 9002758780282980319240) (lf 974959) (lf 974959))) (node (node (lf 113811198697611) (lf 3506559) (lf 107759522054194) (lf 113811198697611)) (node (lf 16174686383) (lf 7895918118056491204636) (lf 16174686383) (lf 16174686383)) (node (lf 7583965263) (lf 725164211931660302) (lf 7583965263) (lf 7583965263)) (node (lf 1117027414004367540) (lf 9076545758776975998988) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 963870386419859607) (lf 810740302842593320) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8120639513) (lf 6863008537417445982238) (lf 8120639513) (lf 8120639513)) (node (lf 14564384919) (lf 1098968476816801825) (lf 14564384919) (lf 14564384919)) (node (lf 69827243663455) (lf 747675611656667150) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 86441664369572614550798350) (lf 1135009371618508858) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 17114325179) (lf 9371900848231422787630) (lf 17114325179) (lf 17114325179)) (node (lf 6241869901) (lf 1157560358258262098) (lf 6241869901) (lf 6241869901)) (node (lf 3293467) (lf 9002893895968383074326) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1155085) (lf 3539291) (lf 882795694300626980) (lf 1155085)) (node (lf 19998818348) (lf 8043681215233716191248) (lf 19998818348) (lf 19998818348)) (node (lf 129207314800843) (lf 88520082333708) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980467917) (lf 7748542312855034740744) (lf 16980467917) (lf 16980467917))) (node (node (lf 79724190736521) (lf 1116982327450206224) (lf 1108019656671526962) (lf 79724190736521)) (node (lf 33538661834789) (lf 8043564128240474112028) (lf 33538661834789) (lf 33538661834789)) (node (lf 16174948497) (lf 738678859641421846) (lf 16174948497) (lf 16174948497)) (node (lf 136905775538359) (lf 9076707888363561631756) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 50031738740763) (lf 837764099630121004) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341787) (lf 9298086841542593069086) (lf 4228341787) (lf 4228341787)) (node (lf 5973401625) (lf 945847192018108454) (lf 5973401625) (lf 5973401625)) (node (lf 2105593) (lf 9076707889463073259534) (lf 2105593) (lf 2105593))) (node (node (lf 270367) (lf 1144027565989544014) (lf 270367) (lf 270367)) (node (lf 1564833) (lf 7822257255745224917044) (lf 1564833) (lf 1564833)) (node (lf 14832738461) (lf 7453115184498247565320) (lf 14832738461) (lf 14832738461)) (node (lf 3260709) (lf 1098960780638715926) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 13221601413) (lf 3227955) (lf 909811792090644506) (lf 13221601413)) (node (lf 810742502202319010) (lf 5829855753602429288464) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 117111747322053) (lf 9372026953419035902006) (lf 117111747322053) (lf 117111747322053)) (node (lf 14966972575) (lf 675614718278418440) (lf 14966972575) (lf 14966972575))) (node (node (lf 112710479093893) (lf 3277173) (lf 945847186716246054) (lf 112710479093893)) (node (lf 4228243495) (lf 8043492068447412797464) (lf 4228243495) (lf 4228243495)) (node (lf 121509793849541) (lf 88519813742600) (lf 121509793849541) (lf 121509793849541)) (node (lf 69826438094895) (lf 7453124193896525578252) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1237015) (lf 756694358065217564) (lf 9076743951245441122378) (lf 1237015)) (node (lf 30239992635415) (lf 8043699236229295472668) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995625029) (lf 738675009941438490) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114361) (lf 9076473702282449567758) (lf 16712114361) (lf 16712114361))) (node (node (lf 8043618172539944263826) (lf 837768497676632116) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 4094009373) (lf 9371927868729675431980) (lf 4094009373) (lf 4094009373)) (node (lf 67626206978123) (lf 135250735710258) (lf 67626206978123) (lf 67626206978123)) (node (lf 3211529) (lf 9076491721079005593622) (lf 3211529) (lf 3211529)))) (node (node (node (lf 22541666230281) (lf 3227973) (lf 909811795312066586) (lf 22541666230281)) (node (lf 819750800968704162) (lf 6346391609265000529936) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1477229061188648968) (lf 9372026955618059157562) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2105565) (lf 7231862342004387381256) (lf 2105565) (lf 2105565))) (node (node (lf 43433863667727) (lf 3342715) (lf 945847188595556390) (lf 43433863667727)) (node (lf 3288719401) (lf 9372026936926361485336) (lf 3288719401) (lf 3288719401)) (node (lf 61029271330831) (lf 1157516373094875148) (lf 61029271330831) (lf 61029271330831)) (node (lf 1675407239156768820) (lf 693631316616495116) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 100615582834835) (lf 774708756708950046) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 6862963501421172195358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653364932) (lf 1157560354500165658) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 14020102025499227619420) (lf 7748371179367729233934) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 8117414157133615939724) (lf 1080963977066709046) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341807) (lf 7896044228741662457902) (lf 4228341807) (lf 4228341807)) (node (lf 122610245066955) (lf 945866983227408458) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293461) (lf 9076545764274534137878) (lf 3293461) (lf 3293461)))) (node (node (node (lf 756688309946753156) (lf 3490125) (lf 9002758795676143108132) (lf 756688309946753156)) (node (lf 11342766245) (lf 9150368766067990708240) (lf 11342766245) (lf 11342766245)) (node (lf 50033081294923) (lf 9372026971011221946454) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712081609) (lf 909801896485994504) (lf 16712081609) (lf 16712081609))) (node (node (lf 927837190414786698) (lf 756694357259911184) (lf 945866977925742642) (lf 927837190414786698)) (node (lf 11879653521) (lf 9297870667660967264284) (lf 11879653521) (lf 11879653521)) (node (lf 5436448785) (lf 1157516373229092878) (lf 5436448785) (lf 5436448785)) (node (lf 8523817079) (lf 945832893065084940) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825410071) (lf 918826693899681832) (lf 3825410071) (lf 3825410071)) (node (lf 16711622839) (lf 7822257243650597011486) (lf 16711622839) (lf 16711622839)) (node (lf 122609976631447) (lf 1157560355171254308) (lf 122609976631447) (lf 122609976631447)) (node (lf 115457138711704186097745982) (lf 78072707956750) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 122606218076311) (lf 981894680869027912) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819226783) (lf 9150566940944269787182) (lf 12819226783) (lf 12819226783)) (node (lf 8389369941) (lf 141303753916526) (lf 8389369941) (lf 8389369941)) (node (lf 3440925) (lf 909809595483504662) (lf 3440925) (lf 3440925)))) (node (node (node (lf 42334217805837) (lf 3440993) (lf 7748542328248197529636) (lf 42334217805837)) (node (lf 3288703013) (lf 9371873810140984098832) (lf 3288703013) (lf 3288703013)) (node (lf 1053955576194228362) (lf 10805583994) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16980517037) (lf 909801899707416584) (lf 16980517037) (lf 16980517037))) (node (node (lf 7674566190327676371080) (lf 734173610880778264) (lf 909834884250943556) (lf 7674566190327676371080)) (node (lf 7852171315) (lf 7822230220953321111580) (lf 7852171315) (lf 7852171315)) (node (lf 185823505580115) (lf 88520752775190) (lf 185823505580115) (lf 185823505580115)) (node (lf 135805995245751) (lf 9076743917160580661260) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1270064576834289691) (lf 981879287706239020) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 67623924949019) (lf 8855419026968287068190) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901705) (lf 141298385141798) (lf 8120901705) (lf 8120901705)) (node (lf 3195139) (lf 9076743918260092289038) (lf 3195139) (lf 3195139))) (node (node (lf 1319071) (lf 1117009266760155220) (lf 1319071) (lf 1319071)) (node (lf 1548449) (lf 7822338320538517733428) (lf 1548449) (lf 1548449)) (node (lf 6376087639) (lf 5534662808028219293704) (lf 6376087639) (lf 6376087639)) (node (lf 3309863) (lf 7231862351899992031258) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 1138821) (lf 3162411) (lf 9076536759274302636058) (lf 1138821)) (node (lf 1368227) (lf 1117010366271782998) (lf 1368227) (lf 1368227)) (node (lf 1450145) (lf 8043618185729653817398) (lf 1450145) (lf 1450145)) (node (lf 8523604055) (lf 7453124191697502322696) (lf 8523604055) (lf 8523604055))) (node (node (lf 95117487743115) (lf 3359079) (lf 945846089083928612) (lf 95117487743115)) (node (lf 11068316686594672459788) (lf 9372026932528314974224) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 51132458688581) (lf 738678858701897736) (lf 51132458688581) (lf 51132458688581)) (node (lf 131957100478636) (lf 1098953083654619144) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 14161207443) (lf 819744752580083736) (lf 9002956971651933814852) (lf 14161207443)) (node (lf 134702859460773) (lf 9371765730346996776988) (lf 134702859460773) (lf 134702859460773)) (node (lf 133605361377491) (lf 1157540563022135318) (lf 133605361377491) (lf 133605361377491)) (node (lf 1144050661371592886) (lf 1098955283080577036) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 120407060603027) (lf 900815593925050414) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466222637210) (lf 9372080983420424912926) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711885015) (lf 107762944606258) (lf 16711885015) (lf 16711885015)) (node (lf 3318163) (lf 9076897040647423164430) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 84670583029786) (lf 2617319431)) (node (lf 30239724216359) (lf 7822104113566684741648) (lf 30239724216359) (lf 30239724216359)) (node (lf 112163609419908) (lf 8043699252721969889338) (lf 112163609419908) (lf 112163609419908)) (node (lf 761937) (lf 6125012661583527231496) (lf 761937) (lf 761937))) (node (node (lf 7527046280383705464964) (lf 3408249) (lf 7453367402570055188518) (lf 7527046280383705464964)) (node (lf 61026049777679) (lf 6862999526919656341528) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980237) (lf 88519813840904) (lf 13758980237) (lf 13758980237)) (node (lf 1974481) (lf 639588121087950860) (lf 1974481) (lf 1974481))) (node (node (lf 47830433718279) (lf 837759151358033948) (lf 1098989367941038154) (lf 47830433718279)) (node (lf 93696104730989123407757334) (lf 8043744272225569259548) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311307530437) (lf 141297579343898) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827377979451) (lf 7231817309306648477710) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1946378253) (lf 963869287243235380) (lf 1946378253) (lf 1946378253)) (node (lf 12685107357) (lf 7822230230848925761582) (lf 12685107357) (lf 12685107357)) (node (lf 52232909905947) (lf 909834887673495620) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211535) (lf 7748371183765775745046) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205143287027277830) (lf 3457353) (lf 1098962979259269146) (lf 9740205143287027277830)) (node (lf 1384489) (lf 9297870661063897497616) (lf 1384489) (lf 1384489)) (node (lf 1646789) (lf 9371873843126332932172) (lf 1646789) (lf 1646789)) (node (lf 2105553) (lf 9076536749378697986056) (lf 2105553) (lf 2105553))) (node (node (lf 96216999387275) (lf 3473789) (lf 1107976775717994534) (lf 96216999387275)) (node (lf 7583703085) (lf 6420178592157042720796) (lf 7583703085) (lf 7583703085)) (node (lf 14966972619) (lf 1157540562351046668) (lf 14966972619) (lf 14966972619)) (node (lf 134706483601589) (lf 738667312890281996) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 100615985488019) (lf 927831144039825438) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655833) (lf 9150368773764572102686) (lf 3825655833) (lf 3825655833)) (node (lf 12617996333166656897046) (lf 882795697723179044) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 16980549853) (lf 747675606824828942) (lf 16980549853) (lf 16980549853))) (node (node (lf 52228882915351) (lf 918836589504331834) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523341879) (lf 9371783754641110941742) (lf 8523341879) (lf 8523341879)) (node (lf 8191345281055680184474) (lf 111061479931978) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3408153) (lf 82470754467862) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9597722763) (lf 3227987) (lf 945846087204618276) (lf 9597722763)) (node (lf 12416524453) (lf 9371765723749927010320) (lf 12416524453) (lf 12416524453)) (node (lf 181425459019851) (lf 9372026973210245202010) (lf 181425459019851) (lf 181425459019851)) (node (lf 16644964520) (lf 74774978379784) (lf 16644964520) (lf 16644964520))) (node (node (lf 26939175854093) (lf 900809545336029200) (lf 115456103563314) (lf 26939175854093)) (node (lf 1378133375436881971) (lf 6862963500321660567580) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027448521) (lf 88520216395790) (lf 14027448521) (lf 14027448521)) (node (lf 66528440148023) (lf 7748515293456293724172) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 972878685320454294) (lf 1080956280485314600) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 16711622825) (lf 9297996769550045495326) (lf 16711622825) (lf 16711622825)) (node (lf 14967038103) (lf 141298384650278) (lf 14967038103) (lf 14967038103)) (node (lf 2105473) (lf 7748515294555805351950) (lf 2105473) (lf 2105473))) (node (node (lf 122606218043535) (lf 1080976071694614604) (lf 122606218043535) (lf 122606218043535)) (node (lf 499761) (lf 9372026949020989390894) (lf 499761) (lf 499761)) (node (lf 14832853197) (lf 141303619731572) (lf 14832853197) (lf 14832853197)) (node (lf 3440927) (lf 9002956946363166375958) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335435) (lf 3309867) (lf 7453232287984164061210) (lf 1335435)) (node (lf 1315079681447624741) (lf 1117012565295038554) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1613893) (lf 9298077847537477845046) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 639585922064695304) (lf 14967070927) (lf 14967070927))) (node (node (lf 86321394720901) (lf 3408241) (lf 1098968476817408036) (lf 86321394720901)) (node (lf 11611185293) (lf 6862891440528599253016) (lf 11611185293) (lf 11611185293)) (node (lf 12249052440094493458500) (lf 88519813251080) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7584210991) (lf 1098953084057321480) (lf 7584210991) (lf 7584210991))) (node (node (lf 5704491033) (lf 954852741401444376) (lf 1107993268392411204) (lf 5704491033)) (node (lf 134152768102564) (lf 8043618171436002656284) (lf 134152768102564) (lf 134152768102564)) (node (lf 1089990970954121427) (lf 1157559254720086038) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 13872528070710125068344) (lf 6124994650483552600078) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 102815008776331) (lf 963865988708352046) (lf 102815008776331) (lf 102815008776331)) (node (lf 4094124085) (lf 9371927866530652176424) (lf 4094124085) (lf 4094124085)) (node (lf 14564368537) (lf 115459526115378) (lf 14564368537) (lf 14564368537)) (node (lf 3449251) (lf 6125012669280108625942) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9666265043505212620807) (lf 3408193) (lf 9002893898167406329882) (lf 9666265043505212620807)) (node (lf 2751782919) (lf 6420169578360718196752) (lf 2751782919) (lf 2751782919)) (node (lf 14362984648) (lf 9371873833230728282170) (lf 14362984648) (lf 14362984648)) (node (lf 1827037) (lf 7748326140072920563720) (lf 1827037) (lf 1827037))) (node (node (lf 1171471) (lf 3506553) (lf 9076680881059448520742) (lf 1171471)) (node (lf 104465417232550) (lf 8043618169236979400728) (lf 104465417232550) (lf 104465417232550)) (node (lf 13758931085) (lf 725162012774154252) (lf 13758931085) (lf 13758931085)) (node (lf 16577880275) (lf 7748308127873434304524) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832447049751) (lf 963859940924637212) (lf 1098993765987549266) (lf 47832447049751)) (node (lf 135802505322663) (lf 9298140883638609985564) (lf 135802505322663) (lf 135802505322663)) (node (lf 134704470319301) (lf 945844442769276954) (lf 134704470319301) (lf 134704470319301)) (node (lf 13946306041455445753914) (lf 9002704740385986658318) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 85837127663781805736280076) (lf 1144013272338382900) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091061) (lf 7896026214343152943150) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694811) (lf 1098986069003108385) (lf 67626072694811) (lf 67626072694811)) (node (lf 3408145) (lf 738672810448420886) (lf 3408145) (lf 3408145)))) (node (node (node (lf 92919001325701) (lf 3244363) (lf 1098962979661971482) (lf 92919001325701)) (node (lf 31338833158153) (lf 6862963493724590800912) (lf 31338833158153) (lf 31338833158153)) (node (lf 1777865) (lf 9372081008709192351820) (lf 1777865) (lf 1777865)) (node (lf 1925283) (lf 7453232278088559411208) (lf 1925283) (lf 1925283))) (node (node (lf 113811198713999) (lf 3383707) (lf 1107976775986495526) (lf 113811198713999)) (node (lf 11879702701) (lf 7526983236581629083676) (lf 11879702701) (lf 11879702701)) (node (lf 999913480378728590) (lf 88520082276364) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104664330421) (lf 7748380185467472363532) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 819742003801809042) (lf 1080953531370700830) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8120639541) (lf 7822230222052832739358) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415315) (lf 945846092506480676) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153060609204125884) (lf 747675610851360782) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 86440483642843358226989070) (lf 981886984287633466) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12819325111) (lf 9150512897748741242926) (lf 12819325111) (lf 12819325111)) (node (lf 999919527894007962) (lf 1098993765584617505) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162395) (lf 7453367393773962166294) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13624270987) (lf 3359063) (lf 90168141168676) (lf 13624270987)) (node (lf 6789194545579406164104) (lf 8043618164838932889616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 129207314784459) (lf 9372081028500401651824) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925323) (lf 9002893888271801679880) (lf 1925323) (lf 1925323))) (node (node (lf 82209907429036952849072140) (lf 963859940119330832) (lf 134148204118066) (lf 82209907429036952849072140)) (node (lf 1482805) (lf 7527055294175667142684) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 141296774627342) (lf 16174948557) (lf 16174948557)) (node (lf 7986667575) (lf 7748542315054057996300) (lf 7986667575) (lf 7986667575))) (node (node (lf 32437673631771) (lf 783720904101576748) (lf 32437673631771) (lf 32437673631771)) (node (lf 8254890043) (lf 8043708244528061857822) (lf 8254890043) (lf 8254890043)) (node (lf 5973401685) (lf 909818394999078950) (lf 5973401685) (lf 5973401685)) (node (lf 1056881) (lf 882783600478027790) (lf 1056881) (lf 1056881))) (node (node (lf 8191210140627843104910) (lf 981897979403911246) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1564861) (lf 7896026217641687826484) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 6124949611188743929864) (lf 16980353237) (lf 16980353237)) (node (lf 3178789) (lf 1107967979624972310) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 11074084997) (lf 3457325) (lf 9076545766473557393434) (lf 11074084997)) (node (lf 99517413531813) (lf 1135043456478969976) (lf 99517413531813) (lf 99517413531813)) (node (lf 178125984563269) (lf 9371900852629469298742) (lf 178125984563269) (lf 178125984563269)) (node (lf 17114587351) (lf 7231799291609604079624) (lf 17114587351) (lf 17114587351))) (node (node (lf 112710479126669) (lf 3506545) (lf 1107975676474867748) (lf 112710479126669)) (node (lf 3288719399) (lf 6641539518842936737816) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082885) (lf 909815644542287880) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523735119) (lf 6124958620587021942796) (lf 8523735119) (lf 8523735119))) (node (node (lf 151738242007064) (lf 1116982327987077144) (lf 1107993268660912196) (lf 151738242007064)) (node (lf 31339772796967) (lf 9371783744745506291740) (lf 31339772796967) (lf 31339772796967)) (node (lf 1089990970954113170) (lf 141297311498262) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16712130777) (lf 7748308128972945932302) (lf 16712130777) (lf 16712130777))) (node (node (lf 120409073868939) (lf 1135002774548742190) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094074925) (lf 7527109346167288709164) (lf 4094074925) (lf 4094074925)) (node (lf 1794139) (lf 134148203626529) (lf 1794139) (lf 1794139)) (node (lf 3383707) (lf 7748326147769501958166) (lf 3383707) (lf 3383707)))) (node (node (node (lf 22541666164743) (lf 3522881) (lf 909811794506760218) (lf 22541666164743)) (node (lf 3691307015) (lf 7822122127965194256400) (lf 3691307015) (lf 3691307015)) (node (lf 1646665) (lf 9150566947541339553850) (lf 1646665) (lf 1646665)) (node (lf 1826977) (lf 693629117593239560) (lf 1826977) (lf 1826977))) (node (node (lf 43433863553039) (lf 3244411) (lf 9002920926362240368678) (lf 43433863553039)) (node (lf 104465350049934) (lf 9371864807339775852568) (lf 104465350049934) (lf 104465350049934)) (node (lf 44535523139599) (lf 738678858970333196) (lf 44535523139599) (lf 44535523139599)) (node (lf 68727597867061) (lf 693631311784656908) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10256777044238889312262) (lf 1134996726765027356) (lf 135248118464622) (lf 10256777044238889312262)) (node (lf 1107989974287311014) (lf 9372080982320913285148) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 990910679573217476) (lf 1098966830100152346) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 68727732084829) (lf 738668407570071566) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 121508719730829) (lf 954863187500105782) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298010295745849426076) (lf 9371765740242601426990) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 121510733439179) (lf 1157560357318737988) (lf 121510733439179) (lf 121510733439179)) (node (lf 3522833) (lf 7748380190965030502422) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110511187435657) (lf 3391821) (lf 7453232293481722200100) (lf 110511187435657)) (node (lf 97318121824421) (lf 6715398548333900709904) (lf 97318121824421) (lf 97318121824421)) (node (lf 14027399305) (lf 9372062998708729348180) (lf 14027399305) (lf 14027399305)) (node (lf 909351) (lf 9076545756577952743432) (lf 909351) (lf 909351))) (node (node (lf 113811198828687) (lf 3539327) (lf 1098986069003108402) (lf 113811198828687)) (node (lf 11879686313) (lf 8043492070646436053020) (lf 11879686313) (lf 11879686313)) (node (lf 5436465169) (lf 1157509776159227918) (lf 5436465169) (lf 5436465169)) (node (lf 1135041812513849524) (lf 747674512145039372) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 963870386419851410) (lf 819747502097350696) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12416639157) (lf 8043600158137004769310) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415255) (lf 1098968479837356068) (lf 135804250415255) (lf 135804250415255)) (node (lf 69827243663423) (lf 882783596854001678) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 86441664369572614550765582) (lf 1144016570873266234) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819292335) (lf 9150548926545760272430) (lf 12819292335) (lf 12819292335)) (node (lf 8389369947) (lf 115459526443090) (lf 8389369947) (lf 8389369947)) (node (lf 3326235) (lf 9076680872263355498518) (lf 3326235) (lf 3326235)))) (node (node (node (lf 24740957921293) (lf 3318163) (lf 9002893903664964468772) (lf 24740957921293)) (node (lf 19998916652) (lf 9371846788543219826704) (lf 19998916652) (lf 19998916652)) (node (lf 120410416439435) (lf 88521021857818) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980467885) (lf 909801898902110216) (lf 16980467885) (lf 16980467885))) (node (node (lf 97316511015053) (lf 1134996725959720976) (lf 134148606820402) (lf 97316511015053)) (node (lf 4094074931) (lf 9150368772665060474908) (lf 4094074931) (lf 4094074931)) (node (lf 1728595) (lf 747686058896179222) (lf 1728595) (lf 1728595)) (node (lf 140204444672215) (lf 909804098730672140) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1270046982769180699) (lf 918828892922937388) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8254906427) (lf 9371873817837565493278) (lf 8254906427) (lf 8254906427)) (node (lf 5973385289) (lf 945847189870624806) (lf 5973385289) (lf 5973385289)) (node (lf 2105585) (lf 909805198242299918) (lf 2105585) (lf 2105585))) (node (node (lf 270365) (lf 963886879429279828) (lf 270365) (lf 270365)) (node (lf 2105535) (lf 7896044232040197341236) (lf 2105535) (lf 2105535)) (node (lf 16980353181) (lf 7748263089678137262088) (lf 16980353181) (lf 16980353181)) (node (lf 3309861) (lf 1107967979893473302) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 13221798021) (lf 3277107) (lf 945840589646479386) (lf 13221798021)) (node (lf 774711505958748292) (lf 6420151563962208682000) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 112713432342661) (lf 9372062982216054931510) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587295) (lf 9002686722688942260232) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552835717) (lf 3309941) (lf 91266847490086) (lf 112711552835717)) (node (lf 3154436111) (lf 9371720692151699734552) (lf 3154436111) (lf 3154436111)) (node (lf 13758980293) (lf 141296371875848) (lf 13758980293) (lf 13758980293)) (node (lf 13503584177088541343790) (lf 7748272099076415275020) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 17044108140551) (lf 774708756574732316) (lf 945866980610162762) (lf 17044108140551)) (node (lf 65424633258023) (lf 9371864809538799108124) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135158341) (lf 747686059164614682) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641107641) (lf 675618017618608142) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 8043618172539944263818) (lf 900818892459933748) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8389107757) (lf 9372026947921477763116) (lf 8389107757) (lf 8389107757)) (node (lf 51133398212635) (lf 141303753916466) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178765) (lf 693636814174634006) (lf 3178765) (lf 3178765)))) (node (node (node (lf 40133852274697) (lf 3260741) (lf 945840591525789722) (lf 40133852274697)) (node (lf 819750800968704162) (lf 6862900443329807499280) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1477229061658451976) (lf 9372062984415078187066) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1810593) (lf 7453223270889304653832) (lf 1810593) (lf 1810593))) (node (node (lf 9961448981879765196806) (lf 3375485) (lf 9002956955159259398182) (lf 9961448981879765196806)) (node (lf 3288719377) (lf 9372062965723380514840) (lf 3288719377) (lf 3288719377)) (node (lf 12322848423588720623630) (lf 88520081686540) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1675405039931916340) (lf 738667308058443788) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 118207768879251) (lf 783715955963707422) (lf 118207768879251) (lf 118207768879251)) (node (lf 1107989974220062870) (lf 8043555122140730982430) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1098999269854716100) (lf 88521021800474) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 14020102025499227619388) (lf 738668411596603406) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 990895282853224588) (lf 1116992774085738550) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341791) (lf 8043618181331607306286) (lf 4228341791) (lf 4228341791)) (node (lf 122610245066907) (lf 1157540566511796298) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326229) (lf 747680009703178262) (lf 3326229) (lf 3326229)))) (node (node (node (lf 900803498022609028) (lf 3359055) (lf 9076545771971115532324) (lf 900803498022609028)) (node (lf 11879653543) (lf 9371729694952907980816) (lf 11879653543) (lf 11879653543)) (node (lf 1486237360290627659) (lf 9372062999808240975958) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16712081577) (lf 945830694041829384) (lf 16712081577) (lf 16712081577))) (node (node (lf 927837191354318991) (lf 783715955024183312) (lf 111058056986674) (lf 927837191354318991)) (node (lf 16174686377) (lf 9371657643955939688476) (lf 16174686377) (lf 16174686377)) (node (lf 7583965257) (lf 88520215904270) (lf 7583965257) (lf 7583965257)) (node (lf 69827109511255) (lf 76973196328972) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5972893705) (lf 927833893154439208) (lf 5972893705) (lf 5972893705)) (node (lf 12416622761) (lf 7896044219945569435678) (lf 12416622761) (lf 12416622761)) (node (lf 16577650899) (lf 90170759004196) (lf 16577650899) (lf 16577650899)) (node (lf 115457138711701987074490430) (lf 1098956382189010958) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 105014032031887) (lf 1080973872671359048) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325167) (lf 9298140893534214635566) (lf 17114325167) (lf 17114325167)) (node (lf 8389369933) (lf 8658042990) (lf 8389369933) (lf 8389369933)) (node (lf 3473693) (lf 9002920917566147346454) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1206988891270283277) (lf 3473761) (lf 909817292064899108) (lf 1206988891270283277)) (node (lf 3288702989) (lf 8043735258429244735504) (lf 3288702989) (lf 3288702989)) (node (lf 1053962173263995018) (lf 1157502079175065608) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16174915757) (lf 945830695921139720) (lf 16174915757) (lf 16174915757))) (node (node (lf 7674638256168252850316) (lf 756694357796782104) (lf 9002920942854914785348) (lf 7674638256168252850316)) (node (lf 3825639461) (lf 8043591149838238384156) (lf 3825639461) (lf 3825639461)) (node (lf 185823505596499) (lf 141297310908438) (lf 185823505596499) (lf 185823505596499)) (node (lf 140204310192311) (lf 945832895749701644) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 87421711769747) (lf 1135001675037114412) (lf 87421711769747) (lf 87421711769747)) (node (lf 8254873627) (lf 9150566932148176764958) (lf 8254873627) (lf 8254873627)) (node (lf 5973286937) (lf 1157559255793827878) (lf 5973286937) (lf 5973286937)) (node (lf 3227907) (lf 945833995261329422) (lf 3227907) (lf 3227907))) (node (node (lf 1319069) (lf 1135023665269669972) (lf 1319069) (lf 1319069)) (node (lf 2105533) (lf 9371864822732938641460) (lf 2105533) (lf 2105533)) (node (lf 6376087631) (lf 6051171642093026263048) (lf 6376087631) (lf 6376087631)) (node (lf 3424553) (lf 7453223280784909303834) (lf 3424553) (lf 3424553)))))) (node (node (node (node (node (lf 1204357) (lf 3195179) (lf 738675009471676442) (lf 1204357)) (node (lf 1351717) (lf 1135024764781297750) (lf 1351717) (lf 1351717)) (node (lf 2105521) (lf 9297996782744185028662) (lf 2105521) (lf 2105521)) (node (lf 6376054815) (lf 639585921259388936) (lf 6376054815) (lf 6376054815))) (node (node (lf 112709673787531) (lf 3285391) (lf 9002956954059747770404) (lf 112709673787531)) (node (lf 11879686309) (lf 9372062961325334003728) (lf 11879686309) (lf 11879686309)) (node (lf 42336231399437) (lf 747672307484598280) (lf 42336231399437) (lf 42336231399437)) (node (lf 138554170245292) (lf 1107960283043577864) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 14161240211) (lf 837759151089598488) (lf 9076743947946906239044) (lf 14161240211)) (node (lf 103366442524836) (lf 7379535384781250838556) (lf 103366442524836) (lf 103366442524836)) (node (lf 120410953375891) (lf 88520753266710) (lf 120410953375891) (lf 120410953375891)) (node (lf 1144050111280234678) (lf 1107962482335334412) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 102814874558603) (lf 918829992434565166) (lf 102814874558603) (lf 102814874558603)) (node (lf 12617998490) (lf 9371765736944066543656) (lf 12617998490) (lf 12617998490)) (node (lf 14564384921) (lf 141300398063666) (lf 14564384921) (lf 14564384921)) (node (lf 3326211) (lf 1098956382592204814) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543626759) (lf 3522871) (lf 7453367395972985421850) (lf 1543626759)) (node (lf 3154452519) (lf 8043465042451602014224) (lf 3154452519) (lf 3154452519)) (node (lf 116561655931012) (lf 9371864826031473524794) (lf 116561655931012) (lf 116561655931012)) (node (lf 729169) (lf 693629112761401352) (lf 729169) (lf 729169))) (node (node (lf 7527046286980976582794) (lf 3424633) (lf 7748515307749944885286) (lf 7527046286980976582794)) (node (lf 97318524477583) (lf 7822230218754297856024) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432077) (lf 141296371974152) (lf 14027432077) (lf 14027432077)) (node (lf 1974449) (lf 6124994649384040972300) (lf 1974449) (lf 1974449))) (node (node (lf 47832447000599) (lf 900809546141335580) (lf 1107996567195795530) (lf 47832447000599)) (node (lf 101717107859607) (lf 9371909845535072895004) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771155) (lf 882794047985975322) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727731871803) (lf 7453178238191565750286) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 6241361947) (lf 981883685752750132) (lf 6241361947) (lf 6241361947)) (node (lf 16980091067) (lf 9371756733043346669614) (lf 16980091067) (lf 16980091067)) (node (lf 52232909840411) (lf 945863679390810145) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 738672809643114518) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740205152083120300038) (lf 3490121) (lf 1107970178648227866) (lf 9740205152083120300038)) (node (lf 26940786663461) (lf 9371657637358869921808) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490495625) (lf 9371927886321861476428) (lf 13490495625) (lf 13490495625)) (node (lf 1712289) (lf 738665113867026440) (lf 1712289) (lf 1712289))) (node (node (lf 113809185431691) (lf 3506557) (lf 91267653287974) (lf 113809185431691)) (node (lf 3288670225) (lf 6641539521041959993372) (lf 3288670225) (lf 3288670225)) (node (lf 13893197967) (lf 141296640311308) (lf 13893197967) (lf 13893197967)) (node (lf 139104933028053) (lf 747674507313201164) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118208171532435) (lf 954852741804097566) (lf 118208171532435) (lf 118208171532435)) (node (lf 8120639543) (lf 9297942726354516951070) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151126) (lf 1157532867380150308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549821) (lf 7231871352502177021966) (lf 16980549821) (lf 16980549821))) (node (node (lf 34636696870927) (lf 927843788759089210) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228243487) (lf 9371864819434403758126) (lf 4228243487) (lf 4228243487)) (node (lf 999920078253867162) (lf 141300801159242) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3424537) (lf 1098960780235522070) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10403029131) (lf 3277139) (lf 90167335862308) (lf 10403029131)) (node (lf 11342749833) (lf 7527109330774125920272) (lf 11342749833) (lf 11342749833)) (node (lf 120410416455883) (lf 9372063002007264231514) (lf 120410416455883) (lf 120410416455883)) (node (lf 16107765928) (lf 7453367386077380771848) (lf 16107765928) (lf 16107765928))) (node (node (lf 26939175854089) (lf 918823943845543952) (lf 1098993765584617522) (lf 26939175854089)) (node (lf 168228903354419) (lf 8043555121041219354652) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948559) (lf 141296774529038) (lf 16174948559) (lf 16174948559)) (node (lf 8523800663) (lf 882782500161093644) (lf 8523800663) (lf 8523800663))) (node (node (lf 7969822190145161576584) (lf 1116985077504344104) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 16711622809) (lf 9371783745845017919518) (lf 16711622809) (lf 16711622809)) (node (lf 16577650839) (lf 882796797234806822) (lf 16577650839) (lf 16577650839)) (node (lf 1056895) (lf 882783599672721422) (lf 1056895) (lf 1056895))) (node (node (lf 7010483411371519295630) (lf 1117004868713644108) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 466993) (lf 9298276001523035996206) (lf 466993) (lf 466993)) (node (lf 16980353243) (lf 135250735743094) (lf 16980353243) (lf 16980353243)) (node (lf 3473695) (lf 9076743922658138800150) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335443) (lf 3326251) (lf 7748380193164053757978) (lf 1335443)) (node (lf 160531650773029) (lf 1135026963804553306) (lf 160531650773029) (lf 160531650773029)) (node (lf 46734412161093) (lf 9371864823832450269238) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587355) (lf 6051207670890045292552) (lf 17114587355) (lf 17114587355))) (node (node (lf 95117487743109) (lf 3441009) (lf 1107975676206366756) (lf 95117487743109)) (node (lf 12684992653) (lf 8043483061248158040088) (lf 12684992653) (lf 12684992653)) (node (lf 100344237589254090412032012) (lf 141296371384328) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826572574799) (lf 1107960283312078856) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 5704687641) (lf 963859940656201752) (lf 107760327704644) (lf 5704687641)) (node (lf 134153036538020) (lf 8855274910680699322396) (lf 134153036538020) (lf 134153036538020)) (node (lf 981902380739747986) (lf 1107974029086474262) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 16712130805) (lf 675618012786769934) (lf 16712130805) (lf 16712130805))) (node (node (lf 120407194820747) (lf 981880387217866798) (lf 120407194820747) (lf 120407194820747)) (node (lf 4094124077) (lf 9372026945722454507560) (lf 4094124077) (lf 4094124077)) (node (lf 16711885001) (lf 141301337702450) (lf 16711885001) (lf 16711885001)) (node (lf 3482023) (lf 693636809342795798) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1122313) (lf 3440961) (lf 9076680874462378754074) (lf 1122313)) (node (lf 30239724199943) (lf 6641530507245635469328) (lf 30239724199943) (lf 30239724199943)) (node (lf 1687752) (lf 8043735281518988918842) (lf 1687752) (lf 1687752)) (node (lf 1827033) (lf 693629116787933192) (lf 1827033) (lf 1827033))) (node (node (lf 17043571204103) (lf 3539321) (lf 882796794617561126) (lf 17043571204103)) (node (lf 96768768655502) (lf 9297996766251510611992) (lf 96768768655502) (lf 96768768655502)) (node (lf 14832738445) (lf 1157507577001721868) (lf 14832738445) (lf 14832738445)) (node (lf 135256306770130) (lf 675616917301673996) (lf 135256306770130) (lf 135256306770130))) (node (node (lf 47832446984199) (lf 981874339434151964) (lf 1108000965242306642) (lf 47832446984199)) (node (lf 135802505322647) (lf 9371927859933582409756) (lf 135802505322647) (lf 135802505322647)) (node (lf 134704738771141) (lf 1157540563290570778) (lf 134704738771141) (lf 134704738771141)) (node (lf 1702428837122097210) (lf 9076491716680959082510) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 103914386186381) (lf 837769597188259894) (lf 103914386186381) (lf 103914386186381)) (node (lf 12684992669) (lf 8855256906177794457646) (lf 12684992669) (lf 12684992669)) (node (lf 67626072629275) (lf 1098986072023400516) (lf 67626072629275) (lf 67626072629275)) (node (lf 3440913) (lf 747680004871340054) (lf 3440913) (lf 3440913)))) (node (node (node (lf 110511187370117) (lf 3260747) (lf 1107970178916728858) (lf 110511187370117)) (node (lf 10920724719606218145828) (lf 7600833256674315042832) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14564270217) (lf 9372026966613175435342) (lf 14564270217) (lf 14564270217)) (node (lf 1990819) (lf 7748380183268449107976) (lf 1990819) (lf 1990819))) (node (node (lf 96217938911371) (lf 3441023) (lf 909834881834975282) (lf 96217938911371)) (node (lf 11879702697) (lf 7600770212876601507868) (lf 11879702697) (lf 11879702697)) (node (lf 1712209) (lf 141296640409612) (lf 1712209) (lf 1712209)) (node (lf 1135043461982863572) (lf 747674511339733004) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 963857191877664914) (lf 1134996726899245086) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 3825541145) (lf 7896017198347805163550) (lf 3825541145) (lf 3825541145)) (node (lf 119311441748119) (lf 90170758905892) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089087) (lf 9002758783581515202574) (lf 2089087) (lf 2089087))) (node (node (lf 86441664234464075638292494) (lf 1080966176089964602) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819325103) (lf 9298086850338686091310) (lf 12819325103) (lf 12819325103)) (node (lf 1810525) (lf 1098993768604794962) (lf 1810525) (lf 1810525)) (node (lf 3244315) (lf 7748515298953851863062) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13624369291) (lf 3424599) (lf 7453367401470543560740) (lf 13624369291)) (node (lf 3959808045) (lf 9297996761853464100880) (lf 3959808045) (lf 3959808045)) (node (lf 120410282221707) (lf 9372081032898448162936) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175161549) (lf 9076680864566774104072) (lf 16175161549) (lf 16175161549))) (node (node (lf 82209907429036952849072136) (lf 981874338628845584) (lf 135247849963570) (lf 82209907429036952849072136)) (node (lf 31339638579237) (lf 7600842270470639566876) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027432081) (lf 725164212468531222) (lf 14027432081) (lf 14027432081)) (node (lf 140204444672243) (lf 909804097925365772) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 50029859676187) (lf 810742501865848876) (lf 50029859676187) (lf 50029859676187)) (node (lf 67624059232283) (lf 8855364983772758523934) (lf 67624059232283) (lf 67624059232283)) (node (lf 5973401673) (lf 909818392851595302) (lf 5973401673) (lf 5973401673)) (node (lf 2105599) (lf 7748542316153569624078) (lf 2105599) (lf 2105599))) (node (node (lf 8191210140627843072142) (lf 1080977171206242382) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1564857) (lf 8043600170231632674868) (lf 1564857) (lf 1564857)) (node (lf 14832803997) (lf 630578717978099720) (lf 14832803997) (lf 14832803997)) (node (lf 3195173) (lf 82471560265750) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 13221568645) (lf 3506477) (lf 747682208726433818) (lf 13221568645)) (node (lf 95119098552453) (lf 1144050655733727352) (lf 95119098552453) (lf 95119098552453)) (node (lf 178126521434181) (lf 9150566945342316298294) (lf 178126521434181) (lf 178126521434181)) (node (lf 14967038111) (lf 7453160220494521352200) (lf 14967038111) (lf 14967038111))) (node (node (lf 112711552868493) (lf 3539313) (lf 882796790993535014) (lf 112711552868493)) (node (lf 3288719375) (lf 6862900447727854010392) (lf 3288719375) (lf 3288719375)) (node (lf 14027432139) (lf 945844441561317384) (lf 14027432139) (lf 14027432139)) (node (lf 8523735087) (lf 639588116256112652) (lf 8523735087) (lf 8523735087))) (node (node (lf 151738242203672) (lf 1134996726496591896) (lf 945866979804856394) (lf 151738242203672)) (node (lf 31339772796951) (lf 8043681221830785957916) (lf 31339772796951) (lf 31339772796951)) (node (lf 1744981) (lf 738675003700289562) (lf 1744981) (lf 1744981)) (node (lf 16712130745) (lf 675618016813301774) (lf 16712130745) (lf 16712130745))) (node (node (lf 6862900449933387776138) (lf 1144009973803499566) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4094074909) (lf 8043618180232095678508) (lf 4094074909) (lf 4094074909)) (node (lf 51133398278219) (lf 134151224066098) (lf 51133398278219) (lf 51133398278219)) (node (lf 3424519) (lf 693636813369327638) (lf 3424519) (lf 3424519)))) (node (node (node (lf 40133852209159) (lf 3547567) (lf 9002920919765170602010) (lf 40133852209159)) (node (lf 10846928735012546469894) (lf 8043483056850111528976) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 44535120437257) (lf 9298140900131284402234) (lf 44535120437257) (lf 44535120437257)) (node (lf 1810649) (lf 6125057697579801018376) (lf 1810649) (lf 1810649))) (node (node (lf 25840603750407) (lf 3277179) (lf 9076707902657212792870) (lf 25840603750407)) (node (lf 1450033) (lf 8043735262827291246616) (lf 1450033) (lf 1450033)) (node (lf 52232104534031) (lf 1157515273583230988) (lf 52232104534031) (lf 52232104534031)) (node (lf 66528305913909) (lf 9002704739286475030540) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10256777044239291965446) (lf 1144003926019784732) (lf 1108019656939978868) (lf 10256777044239291965446)) (node (lf 1107989974287310998) (lf 6862945487022662680606) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 1098999269854716114) (lf 1157559254988521498) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 68727732084797) (lf 7231862345302922264590) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 990879889489084556) (lf 963870386754863158) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1564735) (lf 7600896323561772761134) (lf 1564735) (lf 1564735)) (node (lf 121510733439131) (lf 107762945048644) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178773) (lf 747680008897871894) (lf 3178773) (lf 3178773)))) (node (node (node (lf 110512261177481) (lf 3440973) (lf 7748380198661611896868) (lf 110512261177481)) (node (lf 101716168335525) (lf 7527055287578597376016) (lf 101716168335525) (lf 101716168335525)) (node (lf 14564270217) (lf 9372081013107238862932) (lf 14564270217) (lf 14564270217)) (node (lf 974887) (lf 747672313121783816) (lf 974887) (lf 974887))) (node (node (lf 783713206245908618) (lf 734170311808974864) (lf 1107993268392067122) (lf 783713206245908618)) (node (lf 11879686289) (lf 8855148809891132719132) (lf 11879686289) (lf 11879686289)) (node (lf 5436448841) (lf 738678859104550926) (lf 5436448841) (lf 5436448841)) (node (lf 1135043461982617780) (lf 882782497342373900) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1253401) (lf 837761900606865448) (lf 1253401) (lf 1253401)) (node (lf 12416639145) (lf 7379535385880762466334) (lf 12416639145) (lf 12416639145)) (node (lf 14967038163) (lf 1098968477689872420) (lf 14967038163) (lf 14967038163)) (node (lf 69826975227999) (lf 909805195020877838) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 87421577519247) (lf 918844286085726280) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819292319) (lf 9371909855430677545006) (lf 12819292319) (lf 12819292319)) (node (lf 6241869853) (lf 141301338030162) (lf 6241869853) (lf 6241869853)) (node (lf 3375389) (lf 882787998524538902) (lf 3375389) (lf 3375389)))) (node (node (node (lf 42333143965709) (lf 3375457) (lf 9076680879959936892964) (lf 42333143965709)) (node (lf 19998916654) (lf 9371864802941729341456) (lf 19998916654) (lf 19998916654)) (node (lf 1053962173398221003) (lf 17247879201) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 15772262573) (lf 9002920909869565952008) (lf 15772262573) (lf 15772262573))) (node (node (lf 114908697059465) (lf 1144003925214478352) (lf 135248118464562) (lf 114908697059465)) (node (lf 3557187621) (lf 9371729701549977747484) (lf 3557187621) (lf 3557187621)) (node (lf 50033618231379) (lf 747680010172940310) (lf 50033618231379) (lf 50033618231379)) (node (lf 140204444672183) (lf 945832894944395276) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1270064574955225115) (lf 954857689941966892) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 3959840795) (lf 8043735266125826129950) (lf 3959840795) (lf 3959840795)) (node (lf 8120901717) (lf 1157540564095877158) (lf 8120901717) (lf 8120901717)) (node (lf 3162371) (lf 945833994456023054) (lf 3162371) (lf 3162371))) (node (node (lf 270361) (lf 981901277938794580) (lf 270361) (lf 270361)) (node (lf 1548473) (lf 8043618184630142189620) (lf 1548473) (lf 1548473)) (node (lf 9298154428528259072156) (lf 630578722004631560) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3326245) (lf 6125057707475405668378) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 882795696314450053) (lf 3309875) (lf 84669777723418) (lf 882795696314450053)) (node (lf 810740302977712260) (lf 6641512492847125954576) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 117111478853765) (lf 9372080996614564446262) (lf 117111478853765) (lf 117111478853765)) (node (lf 778333) (lf 9076473698983914684424) (lf 778333) (lf 778333))) (node (node (lf 112711552966797) (lf 3342709) (lf 1098969576328544294) (lf 112711552966797)) (node (lf 7449468967) (lf 7527055291976643887128) (lf 7449468967) (lf 7449468967)) (node (lf 112713566560397) (lf 1098966828892192776) (lf 112713566560397) (lf 112713566560397)) (node (lf 13577380161132323012656) (lf 639588120282644492) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 30238650343447) (lf 783715955829489692) (lf 1098989367538335818) (lf 30238650343447)) (node (lf 65424633258007) (lf 8043708243428550230044) (lf 65424633258007) (lf 65424633258007)) (node (lf 5704933445) (lf 1157516374034399258) (lf 5704933445) (lf 5704933445)) (node (lf 16711884985) (lf 6051225688587089690638) (lf 16711884985) (lf 16711884985))) (node (node (lf 8043618171440365453450) (lf 918833290969448500) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8389107741) (lf 9372062976718496792620) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978075) (lf 8187691041) (lf 67626206978075) (lf 67626206978075)) (node (lf 3244301) (lf 6125057705276382412822) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40134926016521) (lf 3293509) (lf 9002956948562189631514) (lf 40134926016521)) (node (lf 95668787273890) (lf 8043492064049366286352) (lf 95668787273890) (lf 95668787273890)) (node (lf 12101460473106039078920) (lf 9372080998813587701818) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1777873) (lf 7748371176069194350600) (lf 1777873) (lf 1777873))) (node (node (lf 9961593097067841052678) (lf 3391869) (lf 9076743931454231822374) (lf 9961593097067841052678)) (node (lf 7583703087) (lf 9372080980121890029592) (lf 7583703087) (lf 7583703087)) (node (lf 14027448523) (lf 882794047046451212) (lf 14027448523) (lf 14027448523)) (node (lf 1675407238955171892) (lf 738667312084975628) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 100615985504407) (lf 810737553727979550) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515577) (lf 9371720695450234617886) (lf 1515577) (lf 1515577)) (node (lf 1761367) (lf 141297579933722) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658288700) (lf 9002749776382260445198) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1302559) (lf 1135007172595253302) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 8855274920576303972398) (lf 8523341883) (lf 8523341883)) (node (lf 122610245001371) (lf 141300801060938) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211543) (lf 882787994900512790) (lf 3211543) (lf 3211543)))) (node (node (node (lf 900812294115631236) (lf 3457359) (lf 747687706284572708) (lf 900812294115631236)) (node (lf 12416524455) (lf 6862999522521609830416) (lf 12416524455) (lf 12416524455)) (node (lf 1486237360290627659) (lf 9372081014206750490710) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16174882985) (lf 74774173073416) (lf 16174882985) (lf 16174882985))) (node (node (lf 927837191354310794) (lf 810737552788455440) (lf 1098989367538040882) (lf 927837191354310794)) (node (lf 16174686353) (lf 6862945485923151052828) (lf 16174686353) (lf 16174686353)) (node (lf 5436416017) (lf 882794047180668942) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511223) (lf 1098955282677383180) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 84628054252200188107210760) (lf 954855490918711336) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416622745) (lf 8043618172535514284062) (lf 12416622745) (lf 12416622745)) (node (lf 14430134423) (lf 141298251022372) (lf 14430134423) (lf 14430134423)) (node (lf 140754603131102) (lf 1107963581577969678) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 122606218076303) (lf 1117002669690388552) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325151) (lf 9371927869829187059758) (lf 17114325151) (lf 17114325151)) (node (lf 6241755165) (lf 17247977582) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 9076707893861119770646) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1207006483456327693) (lf 3490145) (lf 9002920925262728740900) (lf 1207006483456327693)) (node (lf 4094009381) (lf 9150566924451595370512) (lf 4094009381) (lf 4094009381)) (node (lf 1053962173398212746) (lf 725157614459142152) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16980222125) (lf 9002956938666584981512) (lf 16980222125) (lf 16980222125))) (node (node (lf 7674638256168252850312) (lf 774708756306296856) (lf 9076707919149887209540) (lf 7674638256168252850312)) (node (lf 4094074917) (lf 9371756723147742019612) (lf 4094074917) (lf 4094074917)) (node (lf 120410953392339) (lf 882794047717539862) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144050661371822294) (lf 1098955282677874700) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 102815008792731) (lf 810743601377476654) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466222637210) (lf 9298140884738121613342) (lf 104466222637210) (lf 104466222637210)) (node (lf 8120901657) (lf 1157560355305472038) (lf 8120901657) (lf 8120901657)) (node (lf 3252619) (lf 1098956382189502478) (lf 3252619) (lf 3252619))) (node (node (lf 1319065) (lf 1144030864524427348) (lf 1319065) (lf 1319065)) (node (lf 1515697) (lf 9150539922645040398388) (lf 1515697) (lf 1515697)) (node (lf 8523604059) (lf 6124958618387998687240) (lf 8523604059) (lf 8523604059)) (node (lf 3457321) (lf 7748371185964799000602) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 1335429) (lf 3244331) (lf 747682203894595610) (lf 1335429)) (node (lf 29140078370853) (lf 1144031964036055126) (lf 29140078370853) (lf 29140078370853)) (node (lf 2105505) (lf 9371783759039157452854) (lf 2105505) (lf 2105505)) (node (lf 8523603999) (lf 9002650693891923230728) (lf 8523603999) (lf 8523603999))) (node (node (lf 112710479093899) (lf 3309935) (lf 9076743930354720194596) (lf 112710479093899)) (node (lf 11879686285) (lf 9372080975723843518480) (lf 11879686285) (lf 11879686285)) (node (lf 44535388872717) (lf 747686057956655112) (lf 44535388872717) (lf 44535388872717)) (node (lf 138554572898476) (lf 74774978871304) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 115459056910483) (lf 900809545872900120) (lf 945863682075279428) (lf 115459056910483)) (node (lf 1098981675520925860) (lf 7527109337371195686940) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 133605092909203) (lf 141297311399958) (lf 133605092909203) (lf 133605092909203)) (node (lf 113643749955258445950812216) (lf 5682272792713718054926) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 120409073885339) (lf 927837191689322542) (lf 120409073885339) (lf 120409073885339)) (node (lf 12752216218) (lf 8043618178033072422952) (lf 12752216218) (lf 12752216218)) (node (lf 14564368585) (lf 111061479538738) (lf 14564368585) (lf 14564368585)) (node (lf 3350935) (lf 1107963581846962190) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 7748515301152875118618) (lf 2617368583)) (node (lf 30239321546759) (lf 9371630615761105649680) (lf 30239321546759) (lf 30239321546759)) (node (lf 116561924366468) (lf 8043708259921224646714) (lf 116561924366468) (lf 116561924366468)) (node (lf 1056849) (lf 7231817306008113594376) (lf 1056849) (lf 1056849))) (node (node (lf 7527046286980775231620) (lf 3449251) (lf 882796793812254758) (lf 7527046286980775231620)) (node (lf 105015105872015) (lf 7896017195049270280216) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832738501) (lf 725157614727577612) (lf 14832738501) (lf 14832738501)) (node (lf 16577896691) (lf 675616913275142156) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650327047) (lf 918823944650850332) (lf 1108000964973805650) (lf 30238650327047)) (node (lf 135802102669479) (lf 8855419025868775440412) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330785989) (lf 909815645750247450) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827243499579) (lf 7748326143371455447054) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 33537051025421) (lf 1116991674574110772) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685058221) (lf 6863008546213539004462) (lf 12685058221) (lf 12685058221)) (node (lf 67626072694859) (lf 945863684692525124) (lf 67626072694859) (lf 67626072694859)) (node (lf 3293455) (lf 9002749780780306956310) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740205152083657170950) (lf 3539273) (lf 84670583521306) (lf 9740205152083657170950)) (node (lf 31338833174565) (lf 9371702673355143708688) (lf 31338833174565) (lf 31338833174565)) (node (lf 1712329) (lf 9372026965513663807564) (lf 1712329) (lf 1712329)) (node (lf 9445732885817342951584) (lf 747672308289945608) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 96217938927759) (lf 3539325) (lf 9076897053841562697766) (lf 96217938927759)) (node (lf 7583703081) (lf 6862900449926877265948) (lf 7583703081) (lf 7583703081)) (node (lf 122609439694991) (lf 1098966829160628236) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104933028021) (lf 7231871351402665394188) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118209782145171) (lf 963859941058854942) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825639465) (lf 6715425577628246376478) (lf 3825639465) (lf 3825639465)) (node (lf 12618104422856315822102) (lf 909817295487451172) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 139104664395965) (lf 7453232281387094294542) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 52228882915343) (lf 954865386523361338) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341871) (lf 8043708253324154880046) (lf 8523341871) (lf 8523341871)) (node (lf 999920078253801626) (lf 115459526344786) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3473689) (lf 1107967979624480790) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13624254603) (lf 3293523) (lf 1098968476816916516) (lf 13624254603)) (node (lf 11879653513) (lf 7822257235954015617040) (lf 11879653513) (lf 11879653513)) (node (lf 129206509478091) (lf 9372081016405773746266) (lf 129206509478091) (lf 129206509478091)) (node (lf 16644636840) (lf 7748515291257270468616) (lf 16644636840) (lf 16644636840))) (node (node (lf 26939175837705) (lf 927831143100301328) (lf 1108000964973576242) (lf 26939175837705)) (node (lf 168229171789875) (lf 9297933718055750565916) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448465) (lf 1157559254183215118) (lf 14027448465) (lf 14027448465)) (node (lf 8523800631) (lf 9076680866765797359628) (lf 8523800631) (lf 8523800631))) (node (node (lf 972878685320454280) (lf 1134999476013858856) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1531963) (lf 8043681222930297585694) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061571222) (lf 1157532867514368038) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056893) (lf 9002893891570336563214) (lf 1056893) (lf 1056893))) (node (node (lf 8191075032088930599054) (lf 1135019267223158860) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1056825) (lf 9372062977818008420398) (lf 1056825) (lf 1056825)) (node (lf 14832853149) (lf 141303753949302) (lf 14832853149) (lf 14832853149)) (node (lf 3490079) (lf 945838393307840534) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 89070240874628) (lf 3375405) (lf 747682207921127450) (lf 89070240874628)) (node (lf 160532187643941) (lf 1144034163059310682) (lf 160532187643941) (lf 160532187643941)) (node (lf 1459212463857270853) (lf 7822347328837284118582) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070879) (lf 6124994647185017716744) (lf 14967070879) (lf 14967070879))) (node (node (lf 112709673787525) (lf 3457393) (lf 90168141660196) (lf 112709673787525)) (node (lf 846773498580074636) (lf 9371648634557661675544) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12249052440094493458444) (lf 882794046778015752) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 69826572574767) (lf 5534662810227242549260) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5704687645) (lf 981874339165716504) (lf 9076897070334237114436) (lf 5704687645)) (node (lf 1098981675520925860) (lf 9150422815860589019164) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1089988771796639890) (lf 1157560354231730198) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 136905775554777) (lf 7231799294908138962958) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 120409073901723) (lf 1080959579020197934) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094124061) (lf 9372080988917983051816) (lf 4094124061) (lf 4094124061)) (node (lf 14564270233) (lf 7382384673) (lf 14564270233) (lf 14564270233)) (node (lf 3514795) (lf 7231817313704694988822) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13745036271623) (lf 3473729) (lf 882790197547794458) (lf 13745036271623)) (node (lf 3691372583) (lf 6862891436130552741904) (lf 3691372583) (lf 3691372583)) (node (lf 1753288) (lf 9371909862027747311674) (lf 1753288) (lf 1753288)) (node (lf 1827025) (lf 9002704737087451774984) (lf 1827025) (lf 1827025))) (node (node (lf 25840603766799) (lf 3187075) (lf 7748542329347709157414) (lf 25840603766799)) (node (lf 104465417232526) (lf 9371783742546483036184) (lf 104465417232526) (lf 104465417232526)) (node (lf 8117504253868195217548) (lf 725164211797442572) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007157) (lf 9076473701182937939980) (lf 2007157) (lf 2007157))) (node (node (lf 10256632915856673923078) (lf 1080953531236483100) (lf 1108019656671527022) (lf 10256632915856673923078)) (node (lf 135801968320663) (lf 9372026939125384740892) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206597) (lf 88521021702170) (lf 134705007206597) (lf 134705007206597)) (node (lf 1702429936633724986) (lf 693632416128122894) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 121506572230797) (lf 918834390481076278) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980091053) (lf 9150404811357684154414) (lf 16980091053) (lf 16980091053)) (node (lf 104576584825608357357961242) (lf 1157559257807093828) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3457297) (lf 7231871356900223533078) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110512261111941) (lf 3293515) (lf 747687701452734500) (lf 110512261111941)) (node (lf 10920724719606218145800) (lf 8043555114444149587984) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1646729) (lf 9372081009808703979598) (lf 1646729) (lf 1646729)) (node (lf 16242262178) (lf 747672312316477448) (lf 16242262178) (lf 16242262178))) (node (node (lf 113810124955787) (lf 3473791) (lf 945863679390810162) (lf 113810124955787)) (node (lf 11879702673) (lf 7822131141761518780444) (lf 11879702673) (lf 11879702673)) (node (lf 5436465229) (lf 725162012908371982) (lf 5436465229) (lf 5436465229)) (node (lf 1135043461982863540) (lf 9002758782482003574796) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 963870386017198226) (lf 783718705078321192) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8120639529) (lf 8043591150937750011934) (lf 8120639529) (lf 8120639529)) (node (lf 16577667287) (lf 141298250924068) (lf 16577667287) (lf 16577667287)) (node (lf 69827243729007) (lf 9076545759876487626766) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 86441664369572614550798358) (lf 1116994973108994106) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325087) (lf 9371873826633658515502) (lf 12819325087) (lf 12819325087)) (node (lf 6241869909) (lf 1108000967859552338) (lf 6241869909) (lf 6241869909)) (node (lf 3277083) (lf 882787997719232534) (lf 3277083) (lf 3277083)))) (node (node (node (lf 909811796654784651) (lf 3359067) (lf 7748515306650433257508) (lf 909811796654784651)) (node (lf 163831125229612) (lf 9371783738148436525072) (lf 163831125229612) (lf 163831125229612)) (node (lf 129206375243915) (lf 88519813898248) (lf 129206375243915) (lf 129206375243915)) (node (lf 16175161517) (lf 882780301943144456) (lf 16175161517) (lf 16175161517))) (node (node (lf 82209907429036952849055752) (lf 1080953530431176720) (lf 8188182578) (lf 82209907429036952849055752)) (node (lf 3825639475) (lf 7822203199355556839452) (lf 3825639475) (lf 3825639475)) (node (lf 14027399313) (lf 1157509776696098838) (lf 14027399313) (lf 14027399313)) (node (lf 136905775538391) (lf 9002920912068589207564) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 50031738724379) (lf 819749701120606252) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228341811) (lf 9150512888952648220702) (lf 4228341811) (lf 4228341811)) (node (lf 8120901719) (lf 945847186716147745) (lf 8120901719) (lf 8120901719)) (node (lf 2105597) (lf 909805197436993550) (lf 2105597) (lf 2105597))) (node (node (lf 1318945) (lf 1135020366734786638) (lf 1318945) (lf 1318945)) (node (lf 1564849) (lf 9371765743541136310324) (lf 1564849) (lf 1564849)) (node (lf 16980353229) (lf 7231754255613330292744) (lf 16980353229) (lf 16980353229)) (node (lf 3227941) (lf 9076897045045469675542) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 11074117765) (lf 3162419) (lf 882790193923768346) (lf 11074117765)) (node (lf 99517413499013) (lf 1144052854756982908) (lf 99517413499013) (lf 99517413499013)) (node (lf 178126521466949) (lf 9298140897932261146678) (lf 178126521466949) (lf 178126521466949)) (node (lf 17114587343) (lf 7748308125674411048968) (lf 17114587343) (lf 17114587343))) (node (node (lf 95118293049477) (lf 3178869) (lf 909818389160411174) (lf 95118293049477)) (node (lf 7449485359) (lf 7600770210677578252312) (lf 7449485359) (lf 7449485359)) (node (lf 114912724082829) (lf 1157540562082611208) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449731119) (lf 7231763265011608305676) (lf 7449731119) (lf 7449731119))) (node (node (lf 151738242203676) (lf 1144003925751349272) (lf 9002956974950468698186) (lf 151738242203676)) (node (lf 34638307680295) (lf 7822338307344378200092) (lf 34638307680295) (lf 34638307680295)) (node (lf 48933972369477) (lf 738678859909857306) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712114393) (lf 9002686725987477143566) (lf 16712114393) (lf 16712114393))) (node (node (lf 8043492070650799079562) (lf 819754099167117364) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8389107765) (lf 9371783753541599313964) (lf 8389107765) (lf 8389107765)) (node (lf 67626206978131) (lf 141303619682354) (lf 67626206978131) (lf 67626206978131)) (node (lf 3178761) (lf 9002704744784033169430) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40134925950983) (lf 3178821) (lf 9076707896060143026202) (lf 40134925950983)) (node (lf 100617059377319) (lf 9371648630159615164432) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933166948361) (lf 9371927876426256826426) (lf 48933166948361) (lf 48933166948361)) (node (lf 1810641) (lf 738665109035188232) (lf 1810641) (lf 1810641))) (node (node (lf 43432789794823) (lf 3309947) (lf 909818392381833254) (lf 43432789794823)) (node (lf 3288719405) (lf 9371909843336049639448) (lf 3288719405) (lf 3288719405)) (node (lf 61028197556239) (lf 747686058225090572) (lf 61028197556239) (lf 61028197556239)) (node (lf 68727329169461) (lf 9076491715581447454732) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 87421443301523) (lf 756694358199435294) (lf 87421443301523) (lf 87421443301523)) (node (lf 1107986675685179542) (lf 8043537107742221467678) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1098997070630109380) (lf 1107974029354909722) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 68727731888189) (lf 7453223274187839537166) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 990895282853224602) (lf 981884785264377910) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4228341815) (lf 7822257252446690033710) (lf 4228341815) (lf 4228341815)) (node (lf 121510733373595) (lf 141300398506052) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277077) (lf 9002758787979561713686) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110512261243017) (lf 3457357) (lf 747687705479266340) (lf 110512261243017)) (node (lf 92919941079177) (lf 8855220860888101011472) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663051) (lf 9298140915524447191126) (lf 1663051) (lf 1663051)) (node (lf 196820501119014) (lf 882780298319118344) (lf 196820501119014) (lf 196820501119014))) (node (node (lf 927828394321764490) (lf 734173610343907344) (lf 107760327360562) (lf 927828394321764490)) (node (lf 16174686381) (lf 9150296715071022415900) (lf 16174686381) (lf 16174686381)) (node (lf 7583965261) (lf 747686058359308302) (lf 7583965261) (lf 7583965261)) (node (lf 2023543) (lf 909804095509250060) (lf 2023543) (lf 2023543))) (node (node (lf 1677910025) (lf 900812295390167080) (lf 1677910025) (lf 1677910025)) (node (lf 12416639129) (lf 7527109338470707314718) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068499) (lf 1157559255659610148) (lf 135804653068499) (lf 135804653068499)) (node (lf 115457138711704186634616894) (lf 945833992576712718) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 105014032031895) (lf 954873083104755784) (lf 105014032031895) (lf 105014032031895)) (node (lf 17114325175) (lf 8855419035764380090414) (lf 17114325175) (lf 17114325175)) (node (lf 6241820749) (lf 141303619682414) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 7748542320551616135190) (lf 3391773) (lf 3391773)))) (node (node (node (lf 42334217707533) (lf 3408225) (lf 882795695105933348) (lf 42334217707533)) (node (lf 1417261) (lf 9150512881256066826256) (lf 1417261) (lf 1417261)) (node (lf 981897982156300426) (lf 134151224172660) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16980517069) (lf 9076707886164538376200) (lf 16980517069) (lf 16980517069))) (node (node (lf 114908697043081) (lf 734172511369134104) (lf 7748542345840383574084) (lf 114908697043081)) (node (lf 64324987412517) (lf 6862999529118679597084) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823237144659) (lf 1157516373765963798) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905775308983) (lf 9002956940865608237068) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1270064576834273307) (lf 963864889196724268) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8254873651) (lf 8043744273325080887326) (lf 8254873651) (lf 8254873651)) (node (lf 5973385241) (lf 91270270533670) (lf 5973385241) (lf 5973385241)) (node (lf 3187075) (lf 9002956941965119864846) (lf 3187075) (lf 3187075))) (node (node (lf 270353) (lf 1080980469741125716) (lf 270353) (lf 270353)) (node (lf 1548465) (lf 9371783757939645825076) (lf 1548465) (lf 1548465)) (node (lf 1826911) (lf 630578722809937928) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 738675004639838234) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1006706695) (lf 3326259) (lf 1098962979258777626) (lf 1006706695)) (node (lf 810742502000967812) (lf 6862873421732043227152) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747289221) (lf 8043681238323460374586) (lf 117111747289221) (lf 117111747289221)) (node (lf 778329) (lf 675614719083724808) (lf 778329) (lf 778329))) (node (node (lf 6346382602072256233604) (lf 3252619) (lf 1107976775717503014) (lf 6346382602072256233604)) (node (lf 4228243471) (lf 7600842268271616311320) (lf 4228243471) (lf 4228243471)) (node (lf 14832738507) (lf 1157559253780561928) (lf 14832738507) (lf 14832738507)) (node (lf 13577380161132323012656) (lf 9002650696090946486284) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 47830836387863) (lf 810737553593761820) (lf 1107996566927294538) (lf 47830836387863)) (node (lf 65424633159703) (lf 9371873816738053865500) (lf 65424633159703) (lf 65424633159703)) (node (lf 7852433491) (lf 88521021210650) (lf 7852433491) (lf 7852433491)) (node (lf 9445854497302812229816) (lf 6125012664882062114830) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 8043618172539877081226) (lf 927840490224205876) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107381) (lf 9372080991117006307372) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905995) (lf 10805526578) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293453) (lf 738672805616582678) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 9076743924857162055706) (lf 40134926082057)) (node (lf 100066833784994) (lf 8855148803294062952464) (lf 100066833784994) (lf 100066833784994)) (node (lf 14027399365) (lf 9372026963314640552008) (lf 14027399365) (lf 14027399365)) (node (lf 2105561) (lf 738665113061720072) (lf 2105561) (lf 2105561))) (node (node (lf 9961593105863934074886) (lf 3416479) (lf 945847189400862758) (lf 9961593105863934074886)) (node (lf 3288703017) (lf 6198817663272125448220) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300559) (lf 1157536164304470028) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905641320629) (lf 9002749775282748817420) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 118208171548823) (lf 819744752982736926) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655861) (lf 7600842271570151194654) (lf 3825655861) (lf 3825655861)) (node (lf 52232641470487) (lf 747687700647411745) (lf 52232641470487) (lf 52232641470487)) (node (lf 14020102025499227422780) (lf 9076536752677232869390) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 17044242358287) (lf 1144014371850010678) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228309039) (lf 9150422825756193669166) (lf 4228309039) (lf 4228309039)) (node (lf 120410684874907) (lf 1107996569813041226) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277079) (lf 909809593067388950) (lf 3277079) (lf 3277079)))) (node (node (node (lf 900812294652502148) (lf 3162451) (lf 882795691481907236) (lf 900812294652502148)) (node (lf 11342766217) (lf 7822230214356251344912) (lf 11342766217) (lf 11342766217)) (node (lf 181424653697099) (lf 9150666044325327929434) (lf 181424653697099) (lf 181424653697099)) (node (lf 16711753897) (lf 1098953083654127624) (lf 16711753897) (lf 16711753897))) (node (node (lf 1187857) (lf 819744752043212816) (lf 1107996566926999602) (lf 1187857)) (node (lf 8855234388183685070992) (lf 7822176177757792567324) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 7583965201) (lf 909815644944941070) (lf 7583965201) (lf 7583965201)) (node (lf 8121147479) (lf 1107962482066341900) (lf 8121147479) (lf 8121147479))) (node (node (lf 828750302635278472) (lf 963862690173468712) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16711622837) (lf 8855274911780210950174) (lf 16711622837) (lf 16711622837)) (node (lf 135804116164759) (lf 91262820859937) (lf 135804116164759) (lf 135804116164759)) (node (lf 1153061708849987774) (lf 78073513263118) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 122608365592731) (lf 954875282128011340) (lf 122608365592731) (lf 122608365592731)) (node (lf 9371806279240076607646) (lf 9150666020136072118318) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369885) (lf 1157560360539963508) (lf 8389369885) (lf 8389369885)) (node (lf 3359007) (lf 909809596288811030) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1207006484530069517) (lf 3514795) (lf 9076707901557701165092) (lf 1207006484530069517)) (node (lf 3020201997) (lf 9298140877041540218896) (lf 3020201997) (lf 3020201997)) (node (lf 1679437) (lf 725162012505718792) (lf 1679437) (lf 1679437)) (node (lf 138554573144268) (lf 9076743914961557405704) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 7674638256168252833928) (lf 783715955561054232) (lf 909834885056249924) (lf 7674638256168252833928)) (node (lf 7852171301) (lf 6863008536317934354460) (lf 7852171301) (lf 7852171301)) (node (lf 118211795902611) (lf 909815645481811990) (lf 118211795902611) (lf 118211795902611)) (node (lf 1144050661371822262) (lf 1107962482066833420) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 120407194837147) (lf 819750800632234030) (lf 120407194837147) (lf 120407194837147)) (node (lf 12752224443) (lf 9371927861033094037534) (lf 12752224443) (lf 12752224443)) (node (lf 14564384981) (lf 91270270631974) (lf 14564384981) (lf 14564384981)) (node (lf 3260675) (lf 1107963581578461198) (lf 3260675) (lf 3260675))) (node (node (lf 1319057) (lf 981902377450422358) (lf 1319057) (lf 1319057)) (node (lf 1515681) (lf 9372026952319524274228) (lf 1515681) (lf 1515681)) (node (lf 6376087583) (lf 639585917232857096) (lf 6376087583) (lf 6376087583)) (node (lf 3506473) (lf 738675008666370074) (lf 3506473) (lf 3506473)))))))
set_option maxRecDepth 524288 in
private def p39470 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x101c202809501fd298e5318c0d8ee21dcc3314b918fe620f6439883c94c71dcc3b788110d021db43b88c1b183a26fc20083fb07e6298c8ee8bef0d66378c9154a638d52193a408c3fb102210043b886490ede45b46ab404f809e003a408c76d0ee2306c3b78c1d14c6204435786b1243a304c33587730ee21dbc32186630cc2084c902868690233034102876d0ee630643b78c1d0ec601c41458b9105860e6c141881110261e243c6888b11861d0431186a0981b298c33586490eda1dc43b98c190ede30743b186430c72101c1fd81bb1606177c1ce8741117a1e244458af30d9a48bc9028687181a084c26b8b85058e1a82579c3fb08020c22531c6490eda1dc460d876f183a18e420383fb17de1b3c359921d199206ec5798a62a45f1dc4916c7730cc148ae1bf8c06a44f05bc911c7251a79378e6f183771b2d4876038876d0ee2306c3b98c190ede30743b1863f0c72355c102828b17221a1c161839b050612ac409853b0f1a304c46186b10bb21d026abc76d0ee2306c3b78c1d08020fec1878bef0d66339e6738d56a2eb46f44514af395e62c0a69ac639080e0fec0dd4af395e61db431f840708020fec080830902c62fbc0848aa895e7068c69a4a6394c634d4664876d0c720fec20381b903462c0a531c76d137e18e4203840107f606ec5818a63001e2bcc6ab830f17de339e17a8d9695e71db431f8407080245d40098c1302ce042c5544a6399921db44df8643080e10141fd8ce700d203ec579823f14c6095c039828f1721339e6bd876d080a0fcc0348ce705520a6c5d94af399ce1db43218407080a327c07e80e114c521961bb917e900f01a40cf47eb86fe067a3dac4fb0f37000443288850efd1e5e0ea81968f0722bc3cb477b8ef636f23bec55d08611dee3b9876f0cfe3774324868704ee09c4403877d10c6200c3bb87eb106e20644058783109e48746d492230ef61ed43cd8dd70ede1dcc34382770cfe192c31f8639080e0fec9128d4f0516006c66281bb0002109c29a92270a2a2bcc0d18d3124530414034800ea44f10141f98ce5055e009c00f8d791936095c11e4af38ee210141f9807b022e044c01782eb0d66326c10e8af304ae0aaa912c2ff0421488e3b8876f0d9a14542958dc92443169c27c521d8ee61dbc33f8ddd0c9248746eb87710ede1b3c1758d91243f0ddc173521d8ee61dbc6ee868704ee1dc43b6921d1a9e0a2c662848508c2105c39086b1189148763b98771041a090c331521b8eda185c323418b879e062c0f54ae7a4360e441c68ae6a4372b8c1cd8b10a4331da42b785f90c51485e8f7882ca42b0fcc31881ea830b07ec0db4181830a0604007521380ca028a3c5c6290f1621e2908c3a903f6060c0db520783f6179c903520f87d220b43c5c78b114a1c22464c8c9119622ea906c1fb07460f2c204520b87a647c28fed1fd0b8544de1fe83ed226d2a4605980b115214826032800ea40f182c323419b8b0e14d20ccc19b001206628ffc60b240647fa902c4190bd212ba901c5e10bc6109a54bca97015e2a7a900c82b07d147fe27184410c8d47f62e3850ca3f70804101826aa3f31a9c37f51f780ca027a8fac37705d147ce3c88880a3e308dc19851ef8f16229243ec78f10fa18a240ac5db0506124440a885990fe216219fc33f0dd20fa48df882923db232c46447bd91621ef28f5c26b0483080c12051e9a11216a484051e789f205e465ac8630f9b227c3e64cb385a60e9c1098cb5196610228f2c2d3074e084c14751e39ab6357420451e183fa472c31f8408a3bf022400751dd84260e9c183415f83fa057a0f2c1f903c9476e3ee83e923b31e3c41851d78542426a8eac3cb06f9474e4428808a3a341fc328907aa39f11fc22f51cd88be456e8ad827282cb07f42c78164a39707f40b251c988c2471e4258862a38b21cc45b51c3913e1e923adc7650c061d6a8e0c47f08c146fe3b2875aa37b22fc3eb51bb8ed61a7c8dcc3e9111e224441751b790c622ce44f88b2a36b110c215486b919621aa3dfc8850f7d062631c8631080e0fcc0c485c5020607a28d9c40507e60aaa8d8c643080e101404a80faa35f458c23151ada34209d28d5c77b000146a614d8274a34f45843e651a580c645e28d1c1bd02f11e1e3c3880ca343202c3c0c0010f061e028cfc46322b609d23d1c8b10f4546762ae8152a3370054007484b913e212a8ccc837115e205a8cbc807041a1df43f747f58f0e1fd28c0c7730ede46028cac019093a109a8c9d16f100546468aa885ea29300048a482108f97068c0bb81170f96463e45787b4a31b068c0bb518b8d661ac48c4c2e7230f45f427c486790e6219a8c2c88510c9460e2218660a303126c33f517f89f60ba48bec86710e620728bdc31b22e545e600c800ea2ef068c08b51758c7e18e400d853aa2e70c646875171902e45be45787eaa2db0c14367516b85ee0b9a8b4c8af0f35459e442881aa2cb11848b1c0011096458644f877aa2bf018c06c515d8dd22f9a8abd1570825456e405915990e6213a8abc84922ab22bc41b51538ee21db42ad86fca2a3018c07880d8a29f1dcc3b68bd717ba1a34231514d841e452e00091498fd622bc3ba514780c6003a8a2c3fb07e60df28a1c80b04e9450644f8806a27f192489ec55d0a251fde45887f6a2770a746835139853a09d289bc2030551) (ReplayFast.packedGroup 6 0x1aac57ec76d0ee618fc31c840107f60c2429a9278828b051426d48a1905a0fa20a2c7730eda20845088145001e13fe1fd8401002e0c145ff8c4515721dbc0848b2f012e026434341458eda1dc43b98c690c7e18c420383f309fe1b8c62c81450ace04140f44821880e018c92944ff8eda1dcc6228ab90c7e18c427f8101020a343c2b3928089ff18c420383f309fe07a20bdc639080e0fec0bd81b689ff046404182210eda1dc43b98c69188a2ae41a8857d0ec60fec1f98afd0d5e1c1c450879310420c8c1db927281071dcc3b68a110ee231a493e84ff0106003c0808ceb1702050c0a284db18b21c0c3718d391b3645146f38379187133ae3b6877309fe49f45088083001e311455c8afd0d5e1dc463483510afa1d8c675878911461c2a675c76f0eda1dcc63583fb09fe49f45088083001e040431c8407036e2cbc1ce85df188a2ae408181f500e218c43eb81ab02da171463140838ee61dbc3b68407080a0fcc031806519d60aa490a8be3170202bc541808501061a1a57ec76d0ee618fc31c840708020fec0818101061214d40db8afd18a113fe93e876d0ee6311455c8a1108020fec89d927719d6003c91d83090ee61dc43b7876d0c7e18c420083f324d60cc436684db024a316427f92370acd48ee3b987710ede1db45ff92830ede1db43b98c6b0ee231a4359923aa5071b3c935c7730eda18fc318840107e61a9c35483390ace49aa940c12518b149f63b98771080a100400b801104d6198a93ccc51021a2ffa675c76f0eda1dcc63586390c620fec1f9806300ca019c1c185c719d630e43928c62a4ef44ec3b68773188a2ae4318840708020fcc05581ed1702047419884daa4eb0424597513b99ee1dcc3b691b322762f8a90bd21707d149b63e288a70f5949ae62c812509b531169348c450ee61db43b88c69026e49ac09d813902022e045978c5909b61c0c37192771a71209645683230f222092622d26d24d2046403887730eda284420383fb07e6003c031806500ce311490a8b2f170249e426d814118b2181493a927ca4ff0a846bc527d8ede1db43b98c6b073a177c0f983fb07e606ac3ea87930fbe073c1dd9272a4f31dbc3b6877318d60e742ef81f30c7218c41e0927903561f543c987df039e17fc93dc5c718c549e63b6877324ef0fec1f9927582d649ce1be8c38a4e3232c410526f8d5e1acc1848bfea4db18fc20384010022059a935c639080e0fec9348101036d311631c840707f63112934c407080218fc0b152678ee61db43218639080e10141fd84af08da01ac036846918c603ec0dc9215189a2a0c5978b81016205b4669526590fe1f22931c06b001d2aa63598aa8a477365c6bd840107e6342c198923aa4c31dcc3b8876f0d9a1924340525f8c5203ac3c6887aa4bb496443a47af8c521f1445388788f1b1e343d7525b8f2221c292cc8cb0fbd06360c6800ea4af1dc43b7876d0d4e1bf437f86cf0a7a0c44175925589ee45f4172524f8ee21db4927525380ca4852928c7710eda10041f9833106661a9c927c5650df949363b8876f0c9a1b3a925c5a710c9492632486cc843b080410e524795761b8c55b52458ee21dbc3b68c6d0dc631728b9c351243935f66cd91731af9490e2288422a47f105c5c8cb91041d48ee18c84da98931e443d94c478ee21dbc31f86390d9e1b543548532988b01940db4bfb8c86101c202805501fd2f163b9877104b2198a559c31b09b529d68f2866293d327a453a876f0ee61a1c3b88c430426198a4f4ca7515661dbc3b689e90ee231246258bfb16361acc621821d04b2375c3b6840507e60aac6bd829d1789310e3b7877324761a1a612c4131722083258dc7730ee21dbc36786490cfd29d63b8876d18921dbc6258a750d6648fc5fd4a758ede1dcc34380710eda311c3b186430c6210141f9867f0cd6309458d809114ea07dc16484df0d42224c3c787b101d602ac15784cb178a02cc6214c258eda1dbc62587630c7218c41fd83f303e6177c1ce8741118a1e3c3ee81ab02d20e0c2e38c2502de3112447c78d111d4906041800ea47f1dbc20087730d0e0a2c1fd86af061d2ace3b787730d0e1dc43b68c4918961d8c31f840708020fec91f8097163600440b3924115662fec2be8351243a1abc00b830ea4831dc43b68c4906961dbc62586b30ec618fc2038401247e025c58d8167243a15f4559523f8ee21db4624876f18961d8c31f8639080e10041fd923b0026085c5fd816703761acc1a58ab3163648f62be921ca47710141fd828ea4731dcc3b8866300ae198291bc7710eda1bfa91ac105001d210e454889110852bf6086810b15f948ce00b800ea46310f4205853a90031e44400522b8ee21dbc20083fb0daa109c00d83049837084c1874c198202003a609c067001d3026036800e94c71c2c357853a90230b2426f80ee89b720443b6877118361dcc3b7863f0c7219fc53184db0aea15e46098c09083214ca5c2c5ad1b752c0e16484df0d412aa61cb874089b7298c3b9876f102219fc340876d0c72101c1fd922b09b62c0c04e81ba89b71db43b88c1b0ee630643b78c1d0ec618fc20384010bbe0e743a0921d117a0f941a783510f122e14554888b02ce1a8402b84db181148ae3b6877118361dbc60e863f0c721abc3588535182548761ce85df0e161d048b6c8a31aaf22fc45e4cc98c86)) (q (ReplayFast.packedGroup 6 0x4643b7876d0ee631ac1ce85df01061dc463487630c8618fc31c8631031231443348ab90afa0d4427f86af026e27a490284af0a561d0445e878911461c1c36b8567085d04de041876d0ee607cc3b78c6b0bbe0e741f08137035601e45cd847f0cd22ae43b88c690afa0d440848bff09fe1abc066811914221d8c20083f318861d0410988bd0f12228c38386d7066a136c11f831d063e358a27fc76d0ee619a455c810915e62ffa09bc76d0ee619a455c810917fe10041fd81370fae1e24451876d0ee619a455c877118d215f41a884fe87c3038c06681190ee61db431c8631080e0fcc0b481e9170205b493d41898eda1dcc40a40e3819a04643b687730c7e101c20080e318a2042c1f040e381c620ac3b9876d0bf6318c2df806d019a18fc31c81890a661dcc3b68a11233506262df81190ee61db4508863f0c72101c20083f3000a06240b1853317022ae408e811f09b6316419a86f90c9e1114235842281c71dcc3b685fb18c6033408c8a11080a10041fd83f323c22ae407181891702047408f84db18b20cd437c818b8cd6193a071c7730eda038c628876d0ee620ac0368a11001e14543b68773080a0fcc1fd8401019a04648f08ab90c86101c04180ff150620ac2fd8c630b7e21bc61f803b18f6325c03a84f913d2217c0c58777192220dc20b486f8c7e18e420e85328bf71dcc3b6886f019a046431885fb189a0fcc20385ff170213140f6486f8ede1db43b98c6b15fa30e4392886e971b0a3c3404afd87f60fcc1bf4a63868a0efc1f4486f905605a422b876f0eda1dcc635839d0bbe1dc4634876308020fec2d8886f0f2622ec937873c9057033408c87730eda18c420383f303d22e044158c6302da34f43b7876d0ee631ac1fd83f30e4a49ca415c0cd02321db43b9863f080e10041f0876d0ee60fcc31880cd0232101c0f48b810c72047c62c810b18a213f42e248158cd2042c55c4669819a046493443e182c62ae21a7c39d0bbe1cf40c6d16d0e0d062e3b9876d002a107c0718c50828b1dcc3b78686819b03343c488bd0ede1db43b98c6b073a177c3b88c690ec610041fd8aa90e822ffc09bc6af061103960348c1881c71dcc3b6863f080e10040858167157103363b7876d0ee631ac1ce81f301061dc463487630c8618fc31c8407080a1f0c45180e317fe033455c857d06a20574016810b01fe3144541803900762e3461f80e5040a084c5cd807314c60b04205841913d2136440a40e58ec610041fd8144819b18fc203840102c6020c3b687710ee6190c2038405019a2a0c07f805100a619a2066c76d0ee21dcc63480e518b2038c5ff83e1019a0d3c09b8b8c819b1db43b980e317fe039462c882b03e61dbc3b6877318d60e743b188a30ee231a42b783e107d221dc31f840708020fec0b38137019a004c0a2c30f0d5e1c2a066c407080218fc0b380df0eda1dc43b98c690ade28443b183fb00ba0334007814506121abc38340cd8eda1dc43b98c690ade1dbc63585df03e6020c3b180cd1702181431484d913d2111493340cd8ee61db43188407027a136c1db83bf18722f8c066818a826f101c200863f02ce00b43b687710ee631a42b788770f561dbc63585df03e628443b18057009630fc26e8629243203b43028c6301562e0409b818d242903963b6877310561dbc635839d03e61dc46348763027e05045c084db068a0f041f4876d0ee6038c5ff87710c7e101c200816701ca0f8454180510cd10f8604187730eda0b141608b8d23ca2e6a072c7730eda014c02b8a83058a2e32071c82b0fc21dbc3b6877318d60e740f980830ee231a43b18643080e10141a5810915722bf430f856f0af2316461f9269027e05045c084db07820fa40e980ab01f62a0c07287730eda18fc20083e1058a038c5c681d300ae2e0409f91ca81cb1db43b9877118d22bf42bc8c3f0ade316430f810915720d2c41587e10ede31ac1ce81f301061d8c656813f02822e0426d83c107d2074c16280e5171a015c63d4afd8eda1dcc3b88c6906961dbc63586b3114613fe3b1870a828b1db43b8877318d204ec09c8c590dc6136a041c76d0ee6311455c808317fe49d457e84ff0eda1dcc0a28b81188a2ae40fa8a110c72101c1fd81b702d201940c0923b001e30e445d818307761e4c63187df0bfe073a91dc76f0eda1dcc635877118d2020c5ff86b3072e13fc508876300ca06040078c390306318c2e987250e792bf63b7876d0ee61dc40418bff09fe05145c08c451572284420083f30232047c08e8c5909b60cd437c8109165e48ec032800f020a1b3c57e523b8c72101c1fd81b6a44705b491147fd91221ff28fcc55b0669020e041840107f62f1418251758ee21db48fc51538ee21dbc29586a90d9934e6080920899d70fa40ae882d0f8b229c3e244ff8eda1dcc27f4ce7860a311a0a2c8210ee61db4508876f18d61dc4634840107f60fcc0a28ceb066a050c007801700320c145ff86b3188e339a675c1451042020c3b68773188a2ae45088631080e10041fd83f3065e07b4675800f234a005c1828d3922771aac8a94d398ee21dbc31f863915fa14cc36a4ceb8eda1dcc1f98631080e0514041832f03d205a436b877118d2311455c83510afa07d4038876f18d61d8c0bd8105165e2bf42ef839d0d5e06ac8ba8706828b1db43b98c4515721dc40a286ff0d4e) (q (ReplayFast.packedGroup 6 0x135c3b7876d142e1d8c20386390c620fec0388d39036e2ccc2ee8629091a115c2e18c670b3e169469640878ede1db49178217080e100431f8167157a063431c83fb18aa109c0858b33036e06ec04381010b45085e20d841d24550636917876f0eda1dc463686af080e100431f8167157a0d443b1857d0e162294453888d088630340c68429189e020c2688c470ede1db43b1840107f60c1412c8213173e0b0c34f869123662fa20c6c76d0ede101c200863f02ce2af43b8818d0d4e1bf20c6c76f0eda10041f98335031906e60329234831b1e3c60e406f842e06e403787730ede063408082390d0d1e262ae814c847308e42d1c7710ede10041fd85a3001e107c00d83050da9168e20083fb04020c14926418d842e05140c684db08020fcc11c83350d4e1dc43b786cd083248b2237c0152485063610b818d22a61dbc3b986870473190c31c84af0cd608e20c6c31122ea101c200863f02c60fec31c81bb042e1abc3b8876d0c62159c0c685a316622c94371846e8b470c448ba863f0c62159c357821707f618e420381bb0802058c0c6878f0ee61dc43b7876d0f12042c62985330b461a1a3c7c76f0eda49142378c5c8f131d8c42d418d8ee21dbc3b6876315362a3c55d8abd156e1f5c1cd85df068a15bc0c68740842f06e403786af0ee21dbc3b687630c7e18e43188407080a10041fd828f040206ec10b800f020204143c9816314e62a3c55d8abd0bbe0e743a088bd0f12228c3c784db22ea0d142b38ab70fae15bc383478f8eda101c200806f03720fec202828f0c7e080410b800f0202058c31c81bb0f2629cc54781f30ede2af42ef839d02d21abc3b18741118a1e3c3ee81ab020a190c1f9833514c61a9c016864f01fe19d4513807513d11e4e0dc806f07f610141478201042e003c08281010ee21dbc20083f319f6340c52383fb080a0a3c67d82010c7e18c418891750ace45ec67b823f23ca2c6c3c98c4694e705541fd8405051e01bc0dc8201042e003c08081050c72101c0dd86af0ee21dbc3b687630c7e18c40ab8a6309b645d4092856718ba316c42d8b2494c70fec202828f042e1dc43b7863f0c7210041f983350d4e1b3c36691e50a2a14cc4158c9724ae3232523c4db066a1a9c92b85150d9928de43f87dc90b70d4491e48378d4e193a415c44500bd1f5e3b8876d248d1e4e3b8876f0daa168e20c842e842f085c00d8c4688df049468741b9a28a06e2235c46b165a2c4c0b88ada88d71f5c5b2816d186d06e631c806f0ee21dbc3b686310372171c2e281370d52274c23786cf0d9a1404007821708d60512237c3fb080a0a3c621846b88d608e20dcc63907f6101c0dc876d0c8610141f9846f026e30dc2d180fb242a29bc5b2816d19a602bc15784fe8b471db409b8c370c720fec20381b908de01bc31f863108020fcc2d18d3d0f2634a42d38d2d0cd2058c0f48cef155e2d9408e811f09b647e46174793898a19ac23e45a381561db43b78c3d073a177c61b86af01061d8c318840707e605b45b281e90cd220ac6ea873d0b52168c45d8dc50f26131442d8c2b09a212ea415c5ab0346330a334c1030d5244f209bc82b06f604da237c76f0eda2ccc5968b130e4a20ac09bc3751b4101be3578639080e0fec09b81b900de01ac237866907f60fcc1be806b10de02ac3b7876d019e034427f883716662b6c5968b130e4a222e0b88d3c90df18e431885c6906f0fec1f9837d106e07cc3b7876d0ec630f461b8b650bbe0e743a085ff078a05b446381d10f231e443f448378eda1f5c415cd3d06ee348a237c06f00d602ac31c83fb080e04dc0dc80030d5e1dcc3b8876f0eda190c31883f3047219243668687095e48142e3838322a610b421780c5019e034427f882b106e11bc65f8cb1198609b42d48c3688df1dc43b7876d0ec618fc203840108de059c0398a85150e29cc513857922e520de3b7876d173e2cf45cc9223172d11be0f98083057a1dc43b7876d0ec618fc2038401005a016c0b1814109b611bc26f807301da2e7c5ce87b1073a4764531446f8ee21dbc3b68763150a2a1c53983450af2487211cc7730ede1a02037c1370ee61dbc11c806f028a11bc340482b81061dbc3b68763146e2b9c26f82c9105622f43c4888b0d4120ae3b7876d16661d8c31c86310e82174c2e38b2c902b46e435047d782de05ac5bf46698ee61dc4331842d088619a23bbc37922fd19a63218639095e310c2fdc213188d08e620283fb051e2f1409b863907f6101c0dc83f3080a0df403787730ede19ac33f846d055e13fc92884db0472088c6bc82a119b108e609b806f0cd646046238643080a101c07d876d23ca08e452344ff8eda17ec57a43e186f609ca11cc40507e60fec09b806f0cd61dcc3b7867f08d20abc236837d0016479411c823d24a108e626d80830592137c0fb863907f6101c0dc840507e60abc11c83e109fe17ec33481a31a3919a63b7876d04460a745c58b8f17121c946ee45fb8ede1db45f48bdd244e2f0a27fc76d195232e46668cb105360dec5e141378ee61dc43b78137163629d434343e181061dc43b7876d16622ccc5898b1f15ea0d141c883b70d2246ea09bc06d0c8601a40018137240a190c3188189899610b209bc6390c8612bc066c4430849020e3b9876d0c72101c1fd8083019a06ec59740e3888a016a066c0e3019a) (ReplayFast.packedGroup 6 0x21e4314482f90ee18a23cac8750c510fa641883e88eeb20bc1f4402b8f2a00aa000c77500011e163c280008ef31de400041cd83e207320e7c1f1039d07460f881d0839707c40e540ed83ee03b20e9c1f103a5025e04b885a8fbb1dbc3ee484783fe211a3c7c0190f1d05160fe8144975f006c2124181872e06020c6c1f703192c0e3b58b0297570d6c8ee40ff83fe03fa07cc1ff01f103f60ff80fc81f707fc07d41b583f606d20f6c1f903d907a60fc81e882cf07f40b3416183fa05820b1c1fd02c508f6101823c974f19ac8c0423f840608fa11dc20304751c7e3b8871e8437080410d4b9f820644fa10cc2010431087e100821e83cf07e40f341eb83f207aa3b0c76d0ec11d7e3b6875e8ebb1db43ae474b8ede1d2a408c1ff10211ec60fe87b0973b179c908482d849e0fa441687fb914e1fea5cdc2e9103609ca419c3e90c5247cc4194b998a2a13da414c82907d120d61f4883510652e3e17482751037474c40d4b8b83aa035a541c10103aa201a159c06915050ab615683ef05652e1618882e89707050c19a484f8e5e4714427477f8efe00025c0cd91063637625b9c0e1017d2dbe1b3917e8f4f21cc3d34b438ede1db45da8bcf179a2ea43918abd957a360259ecb4301622962599cb73015e29e2598cb6f015e29da597c5bf08f92cb63588bd0916b221445a4a8f826e2a3a203c4070c620fcc0f5810103d92c9614d927e963f2c7c5c28d2c963f16ac2d38d28963718e431885c7020a170253aca7514e61dbc26d8a750e46305a57ec3f308020ccc1fd8ddd1af237646c88dbd06362bf46e48105070234c41bc8a7495fb136c3b8876f0b4e305c60a87230db645fa57ac74f0e5d2bce2d6846295b735e46c883191a0d2af66d083191a252a165428cf71afa0c746b14abb8e5e46dc27d4ab7820207540a94a9b948e1dcc3b68c290d1e30aa406c80d0e5e209c45c4a8f8ee61dc43b68bb517862efc5de8ba70dba1a346ec4a859afa0c6c18f8cfa90431dc43b68821150a1b7436d8baa950b1db43b8882109b61b8c5ea4a8383aa037253ac76f09b6300c3908c0494e71c9c392808694c71db40438bdd0e4a2f0a52bc68d14ae02c45a048a597262b8c03a8a4a9117101405583f3055e115c31c863107f60e0c2e3888b114a2ed461382a1144d229622b86390c62171c20380ab242a12dc5138b5d01722eea445c4570c7218c42e38407015648543b7876d117a0a8425b88a5179e2f345e387231115291e34c86910105289e69885ad1bb922f6698837b1bb922963b9876d16e62db43478b3e8f4b06fc01280c1000245843d2485b875a06ea423c2d501f520865d7915d17a5204627882dd01f91f7e0e887df11961ea43ea80eb07c606aa3f4c4e90bc6191a34fc76b0d3d1a7615e869c8fbb1b2c2f5874a8faf1dbc1af86c70e3d06ee0fd81ba8f930e7439f47b3a4b21f023d8c14106ae05122d7c5810c22138c323441d881a135424841b78c5249740e94183839e16bc92d87e883031d9c2ec86b70e8105ee00091a702e505162c28162810f1f2420e814500c602ac3b7876d142e020c203863907f6021c01680f1001e2a1c3d981f70592137c0768b330f5206dc0c0817b0306232c0b48c3d1706319c3ef83bb0bfe0742043c08708020fec3b6876f0c7e1e4c31c853b18aa1dc463687d70d6a1ec23ebc76d0ede101c200863f02ce2af404387930c7214ec62a841d142e0fec64f810b02ae2ccc6858d39036d10763c98011002e10723e4c76f0eda34d459987b38f26021c3b7876d0c7e18e420083fb0a76315408787b1861230023c9c7730ee2460a2d1c28f095e1a1a0a2c145245e113c221841d810e1dbc3b684070c7e18e420083fb061e059c29d8c01157a043462a41458ede1db43b88773080e190c2028145150e03f40cdc44f0cc105160a2844f028a004c06f826500b905160a280170ede1db4038841d1882101c200863f02ce2af4043863903362ccc0858c55088614ea20ec76d0ede101c200863f02ce2af4043877118da020c01d85a3083a327a0a2c76d0ede101c200863f02ce2af410280870c720fec0dd8b330216042462a8c010a7605140398b9f042630320a2c40b0ede1db43b88c6d010610041f98c7b0b4600e46208b8f083232cc0a2478f893a019c05045a38afa137c16481f7007603bc21e87b3106a211a0cdc0870ede1db450b84070c7e18e420083fb02ce06dc55e8065001e04140cd830918aa0434600441d810e1dbc3b6863f0c72102c290853b18a908e6449821790fe1ec20c6c2c909be03aa043c6af0ede1db43b88c6d0ee61d8c917818d010e2af41a8857d0e162294453888d042e2fec331421781061dbc3b6876316062a1a043d239010d0636043876f0eda063491c8abc831b01c4043802d0d5e1dbc3b6877118da020c3b181f506a215f438588a5114e1eb40c68811150d06363b88087245e1dcc02a8662810f101c31f840107f6059c0c68087188e01bc10b80170609085e3b6876f157a285c203863f0c720fec69c81b71666042c62a85330206157400788210299021e3b7876d0ee231b420384010c7e059c55e857d06a21abc3b1870b115621fc3e481f5031a04640ae922f114a229c43c88a3117e214c3218639080a0fec2059153042e021c20c8c4b047206ec07f8b33150e042401c8c01171e47940a242398106)))) (q (q (ReplayFast.packedGroup 6 0x2bc1a88b6d16e2137c34f8895106a0e448e64ac398ea1dcc3b8876f0ec62f2425984b5167a02c41a8857d16822d14164869f1126499443e815d0bbe0384561809d19892f263b987710ede1db43b18bcf17922f345e584df05921a7c4448893112a47b459f83510afa181c1e48737906a21f439b8758a5ab10041f98334a5a74b4c6ec4b839bb2115c9678b8325a719546bc4b83847a097c12087730ede1924340867f0c9a10041f98cc925a64b54031809b01aa2e0c00752d588ae1dcc3b786490cfe190c31c8ccd095d4b4e3b9877125a310a433052cf8ee61dbc32486810cfe10b421892cf048208f406d80551991036e31883f301b2036c034814903d14b3e21687730ede1924340867f0c8618e42028401181a1e4c22784af051609aa966c27f22de083266cc2a1053a3362467c69d111e233a5c6c7730ede10141fd82010c962e32965c25704794b268a08274a58f291c3b987710eda2f7c3468be6a58b1dcc3b7847f090a1a1c1458cc48b471dcc3b786430c7210141fd85a2a58719ac03384a308f14b061bb8b9aa57f19ac23c52bd91261a828fec6350c5a162c2c291fca57717842e352b98036108a95bc25d047d4ad615682af059a08fa959c3d903d54ac602b836102cd4abe2c3857f08554ab62198664a5570f4c954c35706654a9e06e80d7254b0b3c07f52a385223132950c25924a608fc10e8353253f0f4c19a529d886610ba94dc1db054e037294cc58502cd4a5e6ab9200a52b09c4949c02123414a46188823ea51f4684139528d84b208fa945c25924a608fc944c29106222e3a943c1031f854a1628a850aa5070c7c7864a5794ae09ca940c77f0f9e05d293fc1e901b949f61d382cb081134b62908ef69987330c66084089a5734b46958408a393468413846bd8a361af2207c40f1072212c22f84b1239210c293dc58b02c549e68f7870aa4ef1394216527580461e12939c53d086149be2c984f8a4d715049235269802e451a933c8510f0e3174426440f881e10cc21791c98a7a472292ec265089e199292dc4f724af10cc29e842ea4a7096411e524d89c2132a694cd2910a12e165c28240a48f0c7463d524586ea2e3a60ac443182933be2288ceea48700943c2523d804246aa91dc29104e947c68d591b9109647c28ccd19905cd48e61749235a2ce1dfa054d199082d02960548003014948b663d8fcea4570f4c157522786b21c7a911c4470859487618e82e8a4331fbc8a08272a42b09cc908c81b05cd0cee222842e866f0cec1f68336830717fc0c1520b8886108a656ccad082d48162958426a3f31fcc8f9c83d22b2104c8f8cc1908bd479618d8e10a3c3006421151dd8a56476628791d3800a109a8e4c4f710c6217c425915508be306420751c5a39213ea8dcccad0825469e12e8325047d466e010877ea303118c8bdd1c709f145e612d823ca2eb007c7875173832e07ec0d78646a2c3147c27b515d85ea459c17347a78f4e202a8a9cc29185d32c618e8cb0a28b1e6c27b513f8a2a13e26becd7d11613716209807f0f4220fa6bec53d086210bc6b1c4b1086634f68ab845e9a531e1c1384d23887e10b268ec4430859343e124820c99f70a841384cf78ca23ed2677c0150849334e29e8ccd888610ba65fc5830e3d32e68ac88671733117c23f8b99084132ce8c9827099630bdc1724cada2aa0002654c333193f0d5c0a64c97853609c2648c311048608fa646c01f0f0931ee0ab802118db04cc3df877e98d7007c3c04c698f0220741724c678f0a214422f4c5da2ce2aa262cc3550669315617c82e498a70ec40dd48a39146355c39e4c5184a608f2254c4a9084d313e070807e989b0c441204c4b88c6311e29e84b1086131162d4842d085e12c429e8463238e225a621c42d10c612c4620c84b08c530fe01087809873219c3f94c2f85ea2f8a615c51f05f24952614c311180b090411f829104863012613c5a9112e0dd4431917f22820c4413a8c1d8522090260cc433182b12c42164c05a32e09c2458c51d1161300600f80e123561e7403f4bff85ee2f8e1728bd5a2e208425e9c37517352f463c3820d178f09c45dac243052208f2597c06522f12aa61ba8a9785ce09cc548c2eb14af09dc10f48cb8036109a44fc201113d22fe00d821e916313dc8c88416915f16a41ba846305d2229e40f8850913f005c69c48998962118a44bc5a909f522468ac8462910b223c42d47df83e61f7a19fc3c3067d060e0f8818291071a6452b434f8ece0d3a440c767243921fe1aa920a90f72a4454b487980da2cba34ec76b0d3920ae00a882a883b175c20e47c98ece1f22439c769155121161aa91f08e171da438547098ed21c220d5c1f303551d5e3b287568eb31d943ac40e983ee03a2383c7690e0d1cee3b3873a81df07dc07740eb83ee03aa350c76b0d4105760fa815c8e7b1d9c39e47418ece1d0239cc7670e711cfe3b3873e904f21fc42247e790fe1f9a3c2c8270f09207e413881e8fa7209c3e947bb904e1eea3d0c8270f411f4643987d08f7321cc3dc479f90e61e7a42ec89110b9215e448885690272244409402b914e00aa436c8a710d9210645388409047229c4114853917e214a32bc8cb0cad21de44288988f9f22143e747b7910a1eda3cec89f0f391e66458879890eb22bc44b46579106195a314c8810c51216e43d86289063) (q (ReplayFast.packedGroup 6 0x1c84041868917c112d60378d9b06ee020c3b98689177912ce448880a80df1db403784b31b360ddc0418bc28967025420083f3246e493c5e2833080df18e4318806f227617040418a6280df1db420083fb1b3601bc6ac83771bbe066e18382f717ed01be04a87710ede1b3425a925109b62a1403784b324a2066a25ac771012a1dbc366840107e609040378335147e12ce31f8639113e21bc334853288b711fc28a88ca880f025491b876d0ee21bf429e831122761dcc3b784071b9236341bb8b8f17360ba45238277103a1a1c8ac91ce880f169c4328d9109f6218c4258463148e453a1a7c5a709f504de8ac914108c629cc139409589660254041c6950d16020a04ac793026e0904188809509661dcc3b786490d0209dc1a784071b5e2f146c28bff1a89101e3538db70e9e36ca1a7c137047a090404a87730ede1924340867f0c9a1dc43b686390c6210041fd83f3010e2f9c1a784071b5e1aa403783350946026c04e8d3906fe170427f44078d5e1acc5d58ba4869f1dc43b68be7010e1a9c5d584071b5d04de04a87710eda18fc31c8137010e2f9c1a7913b0d4e1e4c22d434f812a12d409b80950f260d3a22dcdaf0a622cb21a7cd6708020fcc1998ab31b0904de04a84b308020fcc09b925114ee0ccc198913b086210bc1a7845b0ca6359a22dc76f0ee6192433f864d0c8618e431883fb07e6126c20d84cb0b8203941c08b1f17761c8c5ed434f8ca6360209bc0950ede04dc2fd85650aba116c5d8834f0f2636da2fdc0950ee21db44108703096b1e4c6d9445b812a12cc3b787730c9219fc31c86310aca157422d84b50e9e0d3c6d9849b1b8217042d38bda896b36046f3831b1b410d3e25980950ede1dcc324867f0c7218c43a787211b66126c2e0868917ad04de04a84b30ede1dcc324867f0ee21db431c8631026e44ec3538703069e17ec55e868917c22f7c39084b517ae361424d85c08df311942e045fb9b2e342c18c8d7a896b1c8425a8d03063235d21a7c7730ee22eb434692d1175104de3b98a850e6d025653c8a450ede1dcc324867f012a128c2fd840b09661a04326876d0c7e18e41fd83f306fe30345d58a43042a1d8c36b913b0a6204dc21886f90aca09045a192c7069e378c3498087080f1acc5d2434f8ee61db45208bc2826f0fec1f9837f0ee21dbc2328469001e34d4203819909fe04dc5dd8ba1176e2f045df8ae906961ad42ba8721069d1d8e32686490d5a29f4217842d0a0e1d8a53ecbc507f60fcc1bf8401066629f423284690852003c41081031bce2a1453a4a7d87f60fcc1bf8879151d29e61fd876f0ee6192433f809509461a04202828e94ef1be496a855d0d59291604a876f0ee6192433f84a3181a290c340840507f6291452ccbc5051d291666c84b2948701ac26280d917f610b20cdcc0d0ee61dc42028401033647aa22dcdd10e9e37520a1c6511bcd0256205876f0ee6192433f86430c7212bc340809501360224521864d001e027414584b304ee11fc31883fb07e629142e0837f0286116c26581ed0862066437c813704822a6c5a184ff14831a345de445b8c9a003c0a187730ee2457c25892d10ee21db420083f30e0610bc1888331086608f41218a41239a104c41c883f10961fd422d820d14e63572520cd89185e35220a1c7710eda190c31885650e0610c40a18a40948b102c3b787730c9219fc3218639095e1a0404a809b0112290c2fd86ac9487193400786430c620fcc0dc8507020607a42188a4181aa132a2fdc40b0bf628fe20083fb19cd233e1358c0c8bf71dbc3b986490bf61a023b1c469001d17ee20585fa8e6f1a245d645fb8bf63032259c76f0ee6192433f8681096636f45d38da90e6e1d8c6c8847f119e19546ec47639af21d8c11e48cfa2761a9c6e48ddd1bae146c46747639b2209dc23f87710ede1d8c6eb86a91bba372446785150daa0bac1098be31a9d233e20b883f1076207c8c282e914e613e23b1c2771af22ffc5e28d4e896712cc39bc31104821a766bc83110ee21db45c08adb0aca1c0a259c4570ee61dc431c863109661b5c89d86a71b9237742e08d911bae169c39b8763147e0f1c34e8723096a45fc62f860309be233c8df469d878e1b5c3b9876f182e318437c84df18ae1a74301888923da46fa51fc7710eda021c63286b30d62461c1724763896644ec6e48ddd0b4e18e422b86310b821dcc3b786490d0219fc3b68643147e2a043b184da947f1dbc3b986490cfe1a0422b84b3227637246ee85a7147e36443538dd70c7218c42e0847f0ee21c8c25a82e914fa20748d89159259e12c422d4a3f8c7244ec31885c10ede190c53f8c170ec7332404a86f9067612ba39bc7710ede1db45ee8bd917b612d6391918a8967115c3b9876f0c921a0433f87710eda190c3188dd91706132c67291b125a6090421892d5023205040a48ac30966296436c8a5a89671dbc3b986490cfe1a0432184570c622e0c2658ce523624b4c120843125aa04640a08149158631d43b8876d0ec629dc25984b50172286451f8a451482290c1e383510afa1cda53bc76f0ee6192433f86810c86115c3188b83099633948d892d3048210c496a8119028205245618dd90ee21db453b86d914f11cde15e869d1112224c44a91ed0e6d2b0e63a827708fe1dcc3b8876f0eda1d8c43d8ac301662ccc59883c70576) (ReplayFast.packedGroup 6 0x902606c2570026494c10e8143181708fc1e9835300dd2ffe1ab823e97f70f7430d81ea97cf09641ac823e97cb0b3c06580fa97c3146c5994bdf85a21a025dec3db17792f7600d842708f64ae42c3860b0bc2138c1c34bdb9f5a04048034bd9885a10c45d2c60917492f5e2428412979f169c8c04bcd8be206ea5e5c0e100892f26009825717852f162f483869787086c1d3821c978315940a74bbf8c2e1d825dec6170ebd2eee1b0814a976f055c0234bb18b4e2e325d6c60b0c22144a5d3c25f04792e962c087e8972312dc2314b8d88c6471c27d4b8b8bc612ba5c2c3a3030e06125c1c49908820e1a5c0c3d5029218540f64b7187aa186426581ed09c605242174b6d85a60e841c24b658a4210525a2c2590ccd2d0e3dd8868968333c463f8b3b83fe07f459d4b3d8346346a59dc01304ae0162599c417232213e2598c37f03292cb630a81e6965718441c34b258dee489a58fc1030abe1aac2874b1b8bbe355c8de873f06f606aa57ec61307ae1bec3af4ae989364afa56dc59106ca059a561c2dd01fd2af62c0858f029d2ace2c88162956319bc3274a9b8aca10c2547c4ab23c12a162f185e90a2129f601287a30f7a0304623813494f30974193823e80df01bc93e4a7780de45ca3f4c06f0fd116be03785ae94eb01bc8ff464780de481a204c06f24190e1e0378646870b01bc204430d870a0fac1c3430b861a0fd41854a73896211f2406c80d16f9298e0b68b1094b32f045e187211775291e40f82e6948b2e4420a4a43a3361efc0974a4196322da40b58c22947f2b0459d816f1671289e05880af0c8527a6078805a919f042455848bd835606343c687da91530a445c2489f86a215f4384869f111e22a2448c01b043508de23184b1046e10c2445c37b04e921be0ab8aaa90cb0c64172482f907a1052410c0691715203e2b28332901b30d40b58b2a8fd70ddc5c747a78b5a0dec8cf479388be45643f9477b8b5213e23bbd16705c91dce8ad84608ee316ac3bb476f852203723b6c06b01b91d8e3a78aba8e6f01b42df847a8d3b1e9c060468b96b62d440928a948d131c845b2463f811e03fa318c6d70ead050e0098142880f06ec0ca43f380521e6a11bc53d09f5050e12b821a80df01bc219922e80df1e4c037409585fe083a037c09508fe1dc43b9866300de18fc11b8bc50ede1db40a18d45180a09dc34086490dfe101a0a1c7710ee6198c037863f046e0fcc3b7876d0d1609dc34086490dfe104c41c91411096050c31886888d1701bc14882710826455440140958ee21dcc331806f0c7e08dc5e282430ede1db4343867f04ee192437f80948d1337043288dbc812b01bc1488271100645bc1068094880f101c6d946439a52117a31fd1b300dd18e68aa84148c6301bc14887730ede09c413a827714e64704343440586ee46b204ac0951a9d0fce33587730ede0fcc34043fb898a4b0a1f9c66b0ede1dcc33f84a300de10141fd83f314b20aaa2fdc80d04e9168e19a823e8287050c6ee44b584ee09c2203c6511b5102563288d5880df01bc33580950ee61dbc327867f09462e32200c9950d1a263a09bc2030c9d01be203813700de02543b987710eda10142008c0d0cc2113c652826b04820c443288de7249e1bf4689853d18f5101e09b806f0ca62f146c0413780de377206dc2010c9d021e8cb827280df1e4c0378dbd1b52036c25880871a9e12d409b8277080d04de10687f3026e1fba25ac2431819101e3b9876f0d0e11fc22f884922aa105c28a852124c2375a043c6430c62036c265840700c601c405584b1010e01bc6de87931b521db41fd83f30402081496280170516117c007884d10a2212c58d87cf0f0e12d469888bd144e0e0c0bb827302f230dc0d08399056e0f14303809f050603c44078c9b24b248f40e944b5802e0a2c10f82010c7e18e420083fb24520c242999260880f190c06d84b10f2601bc6d48dbd0ee61dbc31c8cc5095e121434382770e6e473206dc793096a036c5e285a281b701bc6de80db19ca222c25a8241062210c410186390c62101c2e0913b0efa17ea203c20300ca09041888689080e17ea344c3fb07e6052408087ea8bf714f431f86311a0e159c63d81b90022326a06dc4b5086210b411e8241040601bc6de879308020fcc06d85fb17f6018c06e800f02922c6c2038334896b021c3c9806f1b5236f42028401164a339425a92c50b46454446744b58ee61dbc3c9806f010e2c9467284b50d0e09dc6bc8dbd0c7218c420083f313d21a242c985c70b821184159913b10a2341c19c8dd90f0e0c7c605872304e51a260378dbd08020fec1f9837f0d3a101c1998a74896b36f43218639080a1004257915f00c6454460684b523f6003c58d840715f9021e1fd83f30d121a2c0378689010e1dec23f8dbd08c2213445a872f0e6f0ddc6c8468b8b260dfc531468980de36f404a86890ec61a2c6ec87710ede1cda3b1cdd90ee21dbc39087378db22f92345c7230ef609d423f880b22b21182344cdbd0ee21dbc3b686390c6244ec37e85c11b9214f42d391c517b611fc3bd45fb8c86101425a85a3002603fa25ac7730ede12d227fc04901fd136e6ab882e896b0234047868681072c0c11c818c80df0fec1f9837f0f2602543b987710ede1db431c86310ca201bc25a913b246e1bf42e083110a7a101c6c48dbb10ca))) (q (ReplayFast.packedGroup 6 0x1a9c68f8d3706ee30dc3edc74f1a5d1666164869e850702a43ee81f903f606642cc89cb0506193c336866f14da2e522ccc1f903f6066469d81f903f6066498a428383f207ec0cc89cb186e30c4327866b1a4e34bc347868d233d02a60fc81fb0332347c0fc81fb033234ec3ee8a5d07fe0fe420183f106ee02a4141827310161f6c69385990b4e345c6958b9b1026346c59d8c81187e1f7a409c3190fbf19a467647db86ee19ac06d866b00e20fe4201828f12e2193a141c37703f207ec0cc8caf05060a2c2cc8d168ce319ac03384a308f516661bb8dae89a745744044283995e07fc0fc81fb172e2b8c59c80a50c0e0f242ea847f0946349c8e68a2709a61f7a054c1f903f6066469d83770fba0ffc1fc81fd04ee0b04536847f0ce232bc25184ab1a4e34942cc8a6f073206ac3ed88130506081417a830515460b9c08580a894df07e40fd81991a760ffc1fc8b130e422c445378d17060a0bd457b467183f207ec0cc8a6d14ba01cc4918b130e422c44338864e94db09dc0ff81fb014a32bc03b8a6180e62c1a52ec1f903f606641ff81ff07f2100c1f886490d4e1aa468f8d2b06ee169c6938a5d04ee2984052868508f632bc001827f1a2e1b0410f4a6187e20fe41ff84031a5619040fd863b0946126c6578d2500e614cc28e8b0894bb0fc40fc81fb03320ddc69b81ff14ba4b04188831b1a3609046e492b494bb07e40fe800917360c4418e814b19d91f760fc81fb033234ec3ee8d1f03fe07ec0fe8377143e28bc0848a5c8fbb0fe40fc81fb033234ec0ff8a6114da07f43ee8d1f06ee287c517810b14cd29860fc81fb033234ec0ff83f903fa28d45128a6b15021c8c53f8a610fba042c53d4a6183fa07fc51281fb146a04245304a6f87f218ec3a581f903f6066469d83ff03fe100c1f880a51a9e005c25187dd0d82027c69380090b4e14446954a6d94da1c943908a6e94db29b43938a86a62b0ddc68f5301a60209c2989c1ff03fa099402c5311805e1e02987c06b03fe07e498045b18ba61c942d8530d84ca086a985c63307e21d82984c70d0cc14c1e3868662a60b194469b5303896e0a84321520f86a215f49074b7f8ec21a2634487250e462dfa344c68916b937560318dd4a6030a4406a52ff83f607e40fe8a890ae215f456892ef15ad4bf6567810d15894b9662492e4a5f7137c26e8b5f0cb22d5297cc10916914bde36286c716124bd60868af69147228c38541c98392137c16481a51065072616481c896f70b241a8839d25ea07260e481c707d2085c5bd52f5873a177c26f82c90afa0d444198629038a31245bd52f383f22d740fd83c9078211ac9768c02a5cf085c97352f183f20d3432f8b36a5d719041ff81f911a6231c3ab86d70e3e1abc36292eaa5df18cc1f886f30ebd37961a682c500720fa410b92e48eab07e40fd816b25da11ac0ff8a3d09be0e3c32081ef0fae489c96b8b7d0d5e379439e88c3118a223c43e87551a054bb631983f10dea1d7a975c73d16f94ba60858b74a5cf00ec26e92e5834603ba971c6c70d8a2bec0868b20a5c31b643ab52df8d922c8296ec1ff03f228ec1648b5ea5b707e40fd8b6102da2c3a531c1f903f6298a96cc1f903f607f4545816d15292dee0d1818c96532ca40b58b7aa5af05ac2ef8b7ca5ab07e40fd81fd153205ac546478b8ed20d442be878aa5a720a49388322a5a307e40fd87270e462032967c1f903f61c84531ca6316c54b1e1bc85ad15e61d3c42752c584be08fc02f866706ae2aca95fccc5070d49f6216843124db10cc29e8c64a4cb147c28e907298833104431526184fe0832928c1f303ee01ea927c35d0b16059a629c5eb18a548de0a4861503d1027604e8bcca45f14b42978386a41b126c23d5207885e138c21851ff874e0c128f0c3af239f0b2c147469d8d3a09d28e3c47b09c211f28e0c6a901b546ce3bf87b722ce045c0b782e6a363007c25b91ae8f2f00140018796a32f14748c8c4151076462e8c29172a30f186c3af4879820a21e42df86490a2512a600c84a8a2ff110421251738a3a13e28afc55b0861456e0089146a2a313e48db872ca29f110c332513b84b219926f3c0050141378e10182ab01a9377e0ff81fb002e0282407c3ff03f20fc40fe814b101e05326eec54122fd37669398aba9baf14745994dd583fe07e406b4dd183fe07e46e4c4c501ad371667085bf19a13706219805a9b7b194c6b84dbb9a6e19446974db7849230926d9c3ff07f2100c1f88cc30b7e32ba6d7c2f51b532f541734da18ca6338a6cdc1051661365e17a82e68f1307e40fe81030f11364638686ce9b1b090c3334d898c0e0f240e84d85873a1cf26c0c3f907e20dfa6bdc70d0ccd35e617a8cf8905f20bc40e4d7582120b8a6b3c10b021229126aec10b09ed2f962738be49ab30d6c1a9823e806b1ee441e8781022a00d420a4d4f802e0a2c10f4d498b5613ea6a2c2a706f934d603481d515060404698c1950bce06ea694c44f08591afe331835f0d7e0c22689cd6b063e33fa685c4851b89341e02f80590b0213bc1c34d038592137c34f4ce786a215f40ae926d01d933961a8870699b3186c0f64cc98b5613e2662c5870afe10ba652c5550861326e3158637099531d614482850709319627b8c61a322105262fc3ab0fb9315e03182a701aa0f541204c2380d6131423c4c178652) (q (ReplayFast.packedGroup 6 0x18c2360c1fd03f62a340ff8a35007600bc58a91b9083310646da4673835207ec0d38b0b101a0e443b381f915a60eec0fe8a8d0c820ffc0f787ab042e355c1f4873b06a21abc38f87da8c4f07e40fd80a90c4206a40d3880d0bb22c842ed8a4115a607fc51a86410c66191431d80ab037e02c46888b1d09961e2424d85328c43203431081a98c660fc40fc81fb015220340d381a9161518860fd81a716160e443b384b903f22b4c1dd81fd151a02a432083ff03de1cfc45d88c5118e47b441a834306a20d2458087db15f64bb423586070eae21f436b857725be1c7a25cc1fb034e2c2c0fc8ad3077607f454681ff146a02a40f786270c46136426f8a4114de19ec33b880d15ce12e439f88c7106a0d341a88ae10c3f196c3ed44b9815218cc0fc81fb07e206a6391820a834f02a40d384b90c3e0dc40d4461f83fe07e405481a702d628f40fd876b0ece29bc5be86770cf22da4052807518e112e631983f10ec207fc0fc80a9034e05ac51e82c914de07ec1608a3f0cf2203434483751b3d06a60fc80a9034e05ac1c792d503de07ec1fc863b0352187c31085710aee15f42bd8b7716ea1f6c5b392ef25e211ac41a92eb25a21b143a541a983f202a40d3816b25aa07ec0d4834306a20d245a987db169e4bb423581c9101a4b5c96887c9118a22ec8f684b90c062ddc37b8a6d0eaa29ba25cc1ff03f202a40d3816b147a07bc43e84df0eae29bc36b8a6c83930fe431d86c70e9506a60ff81f90152069c0b58a3d071e4b540f781fb0eea48041f4888f25ce07246f281a9097220cc96b85dd148219dc40a8a6e897302a40d3816b03f22cdc5b384b90d3e197453744b983f202a40d3816b0c6607ec1f884b916d610a45bb860304171d8423541a983de069c1c79201039220d446387750f1a07fc0fc80a902d628f431981fb07e206a4075861d00e601d451f8a410cfa20345bf873e839307fc0fc80a9034e05ac51e838f03f6136426f8a4114de19dc33d880d147e01cc58d41a7815207fc0fc81ef03f607f45ae8aab14d6069c10586730d821f6c3b4857d261611ac1e481c90e6a30c20d4c77510661e340d480ea9103177c3a047358ed222043858c35115a19e441a82c117291b06339820b034e07fc53581fd155602a40f792f30d8231dc40a8c310cb619645c3806100723272360c0a925e619cc10581a703fe29ac0fe8aab03f22d740f781fb261611ac3b286c118620b240e488350c4215dc4638c2d0e821b1461a46c183f207ec054930b14b211aa339c1fd15560d441a487db17ea19cc364810b185919ce0fe8aab06a21f6c1a68b8707ca0fe431d865b18621d2c339880c84171abc10546738bbe1d9c0d381ff14d607f455581f916ba02a40f781fb16f6137c3ed92f31606224c44a888f042e20d452e8343170e1cd432f92ed183e11ac2bd860710b5082e0fe8aab041604245fa420b87fe0fe418441a7815207fc53581fd15560f8c1cc81a7072a0e745ca8bf5186a19e461886730072082c5c386af175519ce0ff8a6b09be084e07782172579082e5ca867317ea07fc53581fd1556272c01c802f170e1e0410987f30416193c3608d5289b71d0426c84da902b0b2426f8814950307ec0ff8a35161602a416082c915ca19e453747398ba61ce253fc677259d221626f88851605293e0548a7f25b21abc0fc81fb261611ac97b81f903f62b1c1e485ff03fe28bc96c81fd14c64b3c2e987391176230c8f6888f0eae1b5c5818b0d0cb619645278adc94ff1abc05481ff03f207ec0fe816f02e228a4544930b08d61c9c2fe83bd14fe2b641c8873b1176230c8f6888f0eae1b5c5818ad50cb619645278abe94ff07e40fe81fb15121b1436392fc94e307e40fd80a9261611ac96a92e325a129be0fc81fb164e05ac5bc4a6d83f207ec054863307e21d7c23592d503fe07f432d865900c229b45138039007e29c2536c1f903f62b840b58b3694b31c3452c4a5d80720d3407781a7106929660ff8a6b03fa2aac32d8659170e293e0308039144f328c650874f19311f6e05487db18651ff63ba87fd04a1203605481f903f62032409c3bd0ead1f7e8bb918f00011f760b58afa8fb707e40fd8b288e6b02a40fc81fb18062d440b68afe8507019c23d41d183fe07ec527807515c9066e01291ae8153066c0fc81fb033234ec31983f90c760fc43b087dd01521d2c0e882830fb6296439387348fb734bc1ff81ff03f20fe420183f1054233449878d2701aa169c0048d2b0ea71aac2ad85128e6b29643928be8850707e40fd81991b7507460fc81fb033234bc98281f903f606646998d2f18e607bc0fe86d71a3e0ddc52c8aab186a30dc1e382bb0d1e0a7439a8c311a3608f4907865b1865066e1fc863b261602a43a581f903f6066469d819b03f207ec0cc8d1f06ee34cc148864107fe34dc38f81d1187a30ec13a86b31012459c37082e283a307e40fd81990fb634da0cdc1f903f6066469d8d1f06ee4c2c05483f90c761d2c3ee829108060fc40fe86d71a5e0abc15580ab04420a0c0cd85fd0e421d4c5888aad16c6074413a87e31012208c8b38d75023a0d0c191419b83fa2abc0cd8b3b190200e412c8b888337347c69983ff07f2066c68b4283a61630dc0fc81fb033234ec3a680a9262a07ec1ff83f903fa2c2c555810906122fd2054c1f903f6066469d80a90506) (ReplayFast.packedGroup 6 0x137c5838b0d0cf619dc573430f8afa0b1636c8ce4841707ec0ff8a2f0152069c96c81c700762c1401c8add0592197458641c783f207ec05481c1261611ac0d38ac70bfe07fc51786af01024b641a8857d0ed207bc10582c5161a071c1f182c115c619ec33c8b0709b6298a0e3c1fb03de4b640ff8a2f03f22b1c2ff82c5161a0f240e384d906da29fc58342c58592137c0e3420b83f207ec56380a903824c2c23583c9034e07fc51792d901021da40f785d30ba2173c2cd859d0bb6298c5838b091b862c3433e86cb09360b245718af71b6a0e4c20b8349107e046c3c241c1834e02a41fc863b0382174c1b441c183fe07ec0d380a9061e05b451781c1161a17fc04092d90afa1da40f78884838307ec0d380a9061e05b42ff808125b215f43b4863303f207bc1f885db03822b7425c862910fa3124462861f15c60b1458386770c3a082c531461f8bb607ec1ff83f90cf2298c4398c1b15ed0b160ff81fb145e0b0403b80ef00760b1230ec5db03f619ec33b8ae70e7e298a25cc1a701520c3c0b681fb03822b740ff8a2f09ba0b1632e8b04838302a40d3816d0bb607fc0fd8a2f0bfe020496c83510afa1da431981f903de0fc425c84d9160e19dc53181c104171c8410541c182da07ec0ff8a2f03de4b642ff85db09721364583867714c619ec5738039058a0db439f81c111821f140ae45db83f6174c2e88a630cee2c1a25cc039058a071e0e38629189203b21b6c1ff03f628bc0f7862309b22c1c33d867715ce298c41a88c70e7d0c3e05481a725b219040ff81f903f618ec51d8ac7261611ac1b6830f09b2137c5ab8b5f0cf628fc0398ccb021612ac29d8b5886db02a40d381f903f611ac18785fd158e175404092d90afa1da40f783f90c7621f446287c906d31d2c531430f87f218ec3a592ce835307e40ff8a3b03de19740d441c5807613740e1d2e50c5106a64428b5e8103069c05481ff03f207f4040816d02de28ec54a8b610352197c32d8b5516be4b7458192e7112506a60d380a9010205b40fc816f16c207f454a8b350352042c5ac86c925f106a605481a7010205bc0fe81f902da2a540ff8a3b00720b145b089410c820ffc0fd871f25f606a4077807300ea28fc5ab867d0cea193c53186ed0de21bbc344868b02a234420d4c1f903fe28ec32092fb03fa2a5401c82c50c761eb410b88411126042c3508b5916be19645aa857b246102060d380a903fe07ec1b48a4f038606a404092d9145e071418784df09ba2c3432c8b04861f07fc0fd8a2f15ba00e4162836d01d907160ff81fb145e2b7401c82c5069a07e456383ff03de0fe40df81c509722c343b58b03102a22544008251040a0bf41878af6897307fc0fe865900c231fc1f2c565085d0db60ff81fb145e2b7401c82c503f22b1c2ff864103de18ec0fe87ad042e312442088930d422c3432c8061160a31bc2bd843d0c52102c2e7853b161102061ff81a7149e070c36b80a903fe07e40fd83f903fa05c45148a8906da2afc1a682c50072020456a865900c22b2464e83e50ffe094410282ff061e2b121f2c1fb03fe07e451484dd03fa2a242bd83e4810307e40fe81fb0152069c0b88a8903fe28a401c82c5069a07bc3b584df16062224449889523da085c40080ed01de094412780270efe46ac3db879d01024bfc23587271025020643e85d10b9e45dc1038080835302a40d383690352197c25c81ff03f207bc0fd92d9145e2b1c5868b050bfe1dac16484df160615ec01d8893042e209c43e80ed087a17442e780ad195912e60d380a903fe07e40fd81fd02e228a45448ad51592137c581857b0076224c1f2c82708750db60d380a903f207ec2fe85f908d64bbc568436983f207ec96d817115ad070e0d3864107fe293c38f41a983f606a432d8b0e8353069c05481f903f605c432d8ad6834f02a40ff81fb034e2c2c51a81c3058a0b245708a6f0c3e069c0e180a903f62c2c0ff8a35059229bc1b482c515c20aec57883e503f22b4c0fe8a8d07e215f40d4815d023204744228b008353069c0e18a81101a07ec0ff8a3505822b940548b0b059229bc33d8b190bb60f8c3e18d5703521cfa0e3c1bf038e1ebc0ae436983f607fc51a82c515c207f4546803b0cba2c520e1c1f903f6069c0e180ab15a607fc51a80af03922bc21a4c57d06a233aa0e4c40307e20aba0e1c61d03f6069c58580a903f22b4c1dd81fd151a07bc1fc863b03860db43a586af261611ac3b28a710fb615f41a892791141070e0fd81a7161602a41b481fd03f6069c546861d03fe28d40e1803915c200ec58a865f0fb60d443b48b0b03f22b4c1dd81ef114247bc0fe81fb034e2a345708b150cbe1f6c1a8857d07f218ec3a586af0e15070e30e84b903f6069c58581f915a60eec0ff8a350c8207bc0768217038607243ed83490fae2bec63c838b07d107260fd81ff034e28d425c81f915a607f454683ff07e2339c08c811d066a2c020e1c1fb03fe069c51a84b901da1ea48f68217161607e456983bb03fa2a3405486d703921f6c673811d023e070c5808b230eae1bec23541c98c3a07ec0d38b0b03f22b4c1dd81ef069231e41f4838b03910d260fe81fb034e2a341a481c983922bea30ec4b903f6069c58580a903f22b4c1dd81ff146a2034310861d0bb617645208b2103524c2c23586270d8203b43d4867323da))))) (q (q (q (ReplayFast.packedGroup 6 0x219c5c4481b86ea2dfc40d916a99cf41e40828ffa99cb0ddc13a4cd983e607d4088477b8a361dea652c8010c513286080900c993b09fc1ba8dae98f33f8c080903c98ef09fc8a44c739f82040480d4c718c3207a2637d16f061d20b615c882c98b309fc9124c3da31e205a61dccad0f0a11fc434926f08f530e617b8375186709fc6d44c25a2e20b9a5e3cbc724c1307e17b8a62983720fc361c6c322e502f63d180bc981b05e43e8881c98070dd4583482f8a4220ba161c2c323752fae1ba82f905cd2fa63c08a6297bb1e045c44bd985ea0842417c2f9105d2eee405881d175722a413a45258a4a142a250c80b192d0a0e002800909420a0c2f380a6973b0dd45234b95a05e0dd486b4b8985ea298a5c3c2ff2291027e078809e970721a48b94b7f86ea09ca5bec37516f7097c5bcc23f251208f25bbd01d02023f0a5bacfa502023ffa5b5d28721c52da628d919096cf016c02c8433048630925b1c32f047d2d7e17c811496b3207c45c4b578f0a46cc43484f896ab30e404a4033806604525a7c0f1000a2d3a5a9c5a90d812d462d491ae969f18841b6c36d00b92d361ec81e8969315fc2994b47895a0e1a59bc60b2575083e8b58817103245bc8a0820f176a09d259ad1f904212cce10887f3165720f44338b29a4b61052593c55d085d2c9658a8f4e9647019c39f8387097a11e2590c53d104d2c7632a86531efd03de07b84ca963711f423c86090bc6171258cc4c30e7d2c563288f4a96270014588c44f00bd2c3e0fd81ff013d08ee157823a961b45f427b4b0b973a029a096c375103e1e1409682e8960f48d41734b05a52609ca2d1c3ef07fa096c2d14b0387b61bfa580c3cb07091cfe24b873e95ff130c6524afb8482316411e4add84be08fa562c3cb15b91f7657d87dd158a05bc5a747dd82e21f7257dcaf717ea05b45a44af1889a10ba573cbbf0dfd2b9623e91c716552b8e1ba882f905e0b9a570c325177608fa56ec3cd04812b66172812502292b5e315862d0a752a865f58b47023e2a8256acbf31692047c5514acb8c1e079a553cacb169a04745534ad19e1a0dd47834acb825604945494ac981420eb40514ac782c22a92561c3d903d92afe17f82f51eb52ace2a48aad889610ba546cf7d0ca23e0a544c37504e91fc613b80a28eef083c3bb87f0950f0f6c3b048ad8f2222b2143c28d050e0e12540c82f22d529fe3a686fe94ef20fc52ec7f5103e2972538c5a9188a13e42198c6094df0bdc52e4a6d82ae0bfc08a4a6b8b521182531c7f3103a29761078a5984864a441724a4f84be017a361c6c3082d28fe51f8f4c948319547bf4a3f8ca63df251ec0290f0927a64f48f30946b112c2a8842e945f1fcc10749e98ca63cea455c6511e9d22262f085e908f522162d484628dbf1b7c35d4865896234a2409c83f1025211640f878504660b92413c44f085d20562d4916490274a7420a480d805248d43ffc2f710c91f6e3cd8cc88a7314e431a85368f9321dc3f847c386ea1ebe91a916a8f3b0c44382478b85d21cbc188874d0e091d561248a448e7f12841c3473b8b8a020239ac3790b56462237dc7f324491bc623c847d08fe164c59946c38b261b0a376c4790d972f6423e46c388fe11ea360c79b09f10cfe3b2833e8d3f1dac442434983ea0d22345c1f710291a260fa920e8683019453b41a78682069a339c013262518c60fa878a8c4f10fc5c1462397ba11e2162c4e1058903ae16480ea83830af40e04621802227a22efc5df1b09187e335920c8c3b15f467245db80d637222e9c1032279172e2ef87c88b930f5491b409d875a02722cec06b1ba116661ee918689b70f7466c44b996763032235c583164910662788ac287c70d9455943bd8b1e4ac204bc5ed012d0e36007805b02020db61b0816286d30c0c10c430f85ea083a162c4e30845082e1f783fd066103ae26f80eb047216620e3c5cb0c5617220e2c32f0481070e00b828b04350706348869e83530ff41fb8304834f0f1c2b881250dd2088c054c15d064649c43e0408183f207ec0548081261611aa040c0810152069c0d4816f03f207f40fd817115120d442be81ff14521da40f787270bfa0ef40e08ad90ba60e4439f88c5118e21f441a84d909be0b045658ad50cf628fa0e0c1a9077a069c04080a902de07e40fe81fb02e22a241a881ff14521da40f781c10ba22b2c33b867d15aa28fc1c68814838302a40d381a902de05c40e083bd0bfa1c9c04081f903fa07ec544857d0ed207bc3ca91ed25c107060fd81ff03f228a426c84df159619dc56a41a981021da40d380a903fe07e40f781fb25b215f40e086af038e05b42ea8a3b261611ac2fe81a9007613740e281c310fa0f8c16088c50e8228fc33c8a628353069c0fc81fb015207040e3816d261611ac2fe81ff14761754357808125b215f43b481ef0352136443e88ab058906a60d380a9038e05b40fc81fb03822504985846b0bfa175404092d90afa1da45ab81a9038619b40848b490216193c3618b58838707e40ff8a3b03de2d7c96e84df038506a60fc8b5503fe28ec2be8769007206a459a41c78152069c96c81ff03f628bc0e3803b005e2c1410585d10b9e167458391b908322c22105c1a7015207e40fd8ac703fe28bc96c81c1261611ac1e485ff0d5e02041a8857d0ed207bc105830f115622b443e883509b2) (q (ReplayFast.packedGroup 6 0x40542278e231882402c2628f1f18c3007c96d4c418b4e31025d5c73b1f3a3ecc7dd938122e22eaa3bdc51b18c21dea5d5cbab1f6219ac96c93ab25d52eae2d3917310c6450442588b3279a0ddc13a872f0d32118a39dcd2722e22eaa1c0c3f10c760fe41c0873a9a4f04049594bab800a2eac6938d0118152eae9758bab27ed4fe62d391b097570ddc5d553f79a224fda5d5c787103e2eaa9fbc00518163eaa9fac5a9216d4fce28e92ef216e42cc9f8c2f90e6918e62198638a7df3f647f693ed8a3a460693e85a7096246029f5c4c51535485e121830e8e0f485c38353e9a1364cb47ac53e7a7a6438a9f2c65121354f8e86d93e18ca2437a9efc6130ec14d4e9a986530caa447a9a9d35321614f7632a8653224d4de69bc90b8a7b7194c89053698ca64452942d28508294d5e9ab936920894dae9b58f8aa68f0c749a353d98ca629c299eca710ca24cf47f253d78ca2427a9dfcb770ca24efa9eac65321314f4e32890e6a7231c349c886cf0bd614ca9e8c2f5000a00243dd87f5103e045c10882e5034209dc18c80a71d914f3e5388653194332847d953cd9f6a040480753cb8ca23d729e4c65121e94f1e32990aea78b131421853bb804a06fc9dd877ea787194c8985287804a06fc943877ea27b44f437e53c18d9a0eac18253bfa04204047e353bd8ca2416a9ddc7bf02694ee63288f3ea76f400c0808fa8a76b0a84445532fa65e041a9d9c01f22854ec678f81011e154ebe0108784a75b323471153ab9e16323470753a9981607260e49252a6930014605925307e2100c2ce82ae96771e1c9a44b0d8a822c3490e41439676050a9c2c51d27094e9e0ab8e46a74b416c3539058a7471a9c9c853a186f20ba29cfc65120fd4e7632a8feaa737009c96d5399898a49f29cbd1bf03a64e563c888d2a4fb147493e53939f92040481153918e1a1b429a5ccc910c64d2c434538f85d604529c6c02925b54e2e975881f18a9112698580050012308c22453898caa42329c3c6a70e1a1bf29c2c2f915b14e0e329907aa703099412bc44f04ae2c4a0a3c147047d4dfe8418dc7181642e29bec80b23514dee405881d1551373e32890bd1b9e302a9bbc37726ed4de632890bca6ef30fc405881d152d2eee61f8bbaa6eb32546058e4ca6e71cfc1c393718b6e11da965c37717554b1632990549793113c962425787c6199a0a1cbc92596095c0a1823f043a0b2c1e98d5907094dbe01191f0a6db487461f881ca6d719547cc53698caa403a9b3c655212d141e283864ea6cb08745e18308a6c7229c90e536186ee405269bcd371816404a9afc65120d14d762628d289817494c12c821d1816086a9adc65120414d663298f8aa6af194c3289012a6ab05e409382e880df356403753538ca242d29a8c0210052392a6f2c7010dfa3794218534f977e1bf262ec021247a1dfc8a08c5c976f00845db533d820240fa997d33d265d4cc60128f48a65f4cc454d52b3a65e071499e8a9b0c324aca9a6c85108c14d2e8a09349903e2aa29a3cf990632404a9a2c73105d61b4a9a1c4b726354d0673086511cb94cfe7ae86511eb14cf654d932f01a6071299dc7f525d54ce67ec86531f61128601384a0a2ef19447e34c2787b62efa538ca710202040c81d4a719f2a04147f048af86ea16a4613853d086212c445792a3233d1f1e28e8a70834b148417c82e7103a205c3dc883d006a21d48bb8115022e105420b86bb034a15ec26a835102ba123c42b87c6a66f0a847985331a66207128d0d1a123514cd61ba8baaa667007c706532f865e159499783e4a6630cbc2b283e509864acc997c23f077a0542996c0270f094cae18c8c68a653194c841532786ea4c9618c9238a647194c83251438f020a848a14b478a2a1052421c07515f110ee3848843087512962528b46a633055c98c919aa5f709fc24291f30fe6202c5e3444981e22d3c050844925f5083e17b820e94df1fd440f8a6e841f0dd4107532182ae045298fc55b104d4c763289118a6370a843d242e386ea0b8a98cc7b702294c5e1ba82f518df0b9c5bc8817048631ba98ac2a104e93246648830ea627194c871530f899213041c3530b8ac24c162648430a5ff10cc62252fd8c2a035a606cc0d05d14bee0d78386a5f348345c4438d871a017297bc1ad014d4bce17c92ec912f16a444b52f18b521e1444bc86910a2312c44b52ef8b5231066209172a5db045409082e4a5d71474594520f8a36483a973d07b25cb194c82952e38ca640ca970d0a10ca643ba96fc0211bf54b7601292db8a3a483a250c78109414b6600486caa5af009496ac2a123914b46329904ea59f425c32990daa59300948dc52bd80aa10b2958c179252304ac17452878f9e05e293cc44f18892b664588417107e1eec40f8ad8a4df11f458c847aa46f0f4c1545231837e479a365c59d0d95483e3c28b2990d220fc594520d8a3a2caa8ddc115024a13da8d9c6531e61461e3298ffea2fb1944801517182d2041a8aed2c9247944f63808de587ae2efa225c44b1ba3153c2174c238a9e2bc2365cc23098a1b2a6e4d06302063e7a6ddc51f09f136162908cac9aeb3efc08190d89a5f3efc08090189a573ef4080901698e731cc08281031f19349e693810502063e22693cffd02023e8a63cc2f9160d215663c81031f2d10f621e884110a9324664882e299d7) (ReplayFast.packedGroup 6 0x41c33592d908964e045718bb7190e31f45d58ca282b34be428e8143034a0464083840b001a001433588370a724d24185844b17922b8c6418d5305f22b1a0a1c1a50232041c0b481590286112467382f5107642bc18c82e5102e45bc18782430492095c738483b82b2112488d81a50232041c0b4814319ce20be17a82be889320bc0a18159034a31bc0d282f50232041c59a883b14ae0ddc6b88ecb05ce207461f92b108923932637d08914ae415256cc6a7272120be0d281590286001408c8bc917760bd453c844b020e102c59a82bf1df62b6474086a727220084417847f23e12eee8448e3d16870ddc5dd4b3584fe121459a4ad98616102c29c908922563a0417a8521158d0afe1bb8c6e828705640a181a5023220ec15f8a572702393252bc3771941050e0ac81a5000a050c1108c0b26ea374c15fc00526ed05660d28a5702b20afc973851d05ea4bac56c87bb0fea11fc08b821100f24f423ecc31909070bd417283f3903e4baa15fc15914ae14740d281190816001497c844b1792058471d8157168614e4185907d05f22a920acc51d034a0464083816907e60bd49758ad90f761fd440f84850906045408b830f04220b94173815902ae0e3c0d582bf06321f643fd824e87e7295c992851d034a4bcc6948827096214f45e784f707e64172993c86722e54c960d28119000a4be45e492f38a3a4bcc8c08e44a5e74bfc0d24ac7823200b40ab8ac69ddf0bd417c8f3c94af069408c92f3264a295c9c08e4b0ca639ca52bc1192702001452b8eef1d0d295e28e85a706ee45cc8c4886305d6450452b5325976e06925a1c44b0a3a102c353870d27223794175853d022a2d0c27b52f3834a00349798837000a096410d866f260d4bce00281430a3a2edc97593250f76207c3c292f31ce94c9628e92eb23021eec40f878525e63a2a97fc02125b54bde61e8114976f14740028157176e466c12187b7271e08725dbc021233600048c2878309ee495c5db52b199424cc43c05239a6524152909ce4d0ca639ea8e5c1bf02f1466624291f0a2f7207c9aa4a6b8b5245ec535517190ce3322777c6531ca932860149324989700a49934c41903a202c99a4c2d86f216ac611c021247a1dfc3da87cd22ce4ac25cec36123952b8e0048a47085a10c423e84790ac21fa2540c51b1651291e25e84c3070e127c2db847a948b121420748778b4e21563c287b510a2312a3b9c48504fe1dca224d30b18461294224484581be09dc909482f800a00248ff92f706091af61bb9238845b1a6439741a5905e1af41f284331a4e08b40d2800d108a193c353885506f221dc17a82e7103a205c41e916f082a0c3c2908249089e39f2453c521222d21de85d85211501215621990bf22560bd42908a450492113c7404845905e1af454d84b11a4e08b40d2883b108a19ac1bc82f505ce20748ac8af326d121161bc866b05ea42bc17388a715e520ee41d90be905f1af4693822d279d1af611681a51fce3f841bb82f505ce205c40c916f22820c3c13a865304860a4411e8fb2845b0694116854785ea2e72196c86b0a8d08b6006832d0c9e1a9c0d2822d02020f9469384330d7a20bc219904b0a360bdc5228249089e38ca35ed0110d7a4052116c537045920be17a8a468a6f0bd497587f5103e0c3c17282270f090cb60d2882f15360cb433584b10a6e211417a851d0e69211697793da865b20bc54d8d270aca069429b866b065920be0d291710a6d1cee3868de48a6f19ac29b873b02024bfc54d473b8ca64fba29bc66b045a040454d8d27202a12c4620900a845b0bd4975881f14ba0b9c1bb8fba834b1cec006882f02022a6c1f284b1086614dc422864f0d4e215443b822d08ae4b641bc8bab034a3dda43bd12b05f214845714855a082215417c8521082a0ddc8cc48458cd61cec4178565153612c429b93d90c9244f441d870d045b0de411681a5222d08b6579822d10a120ee32991288a6f20bc1f28433153612c439d800d0a6e193c353884525b221dc41d83790b562da428e91730e6a218c43482eb0f9a4cb48c68f3d1a9e3a7a41dc51d27860be497584150f76207c41d811705ce46140b7917290ef4b640808c2d19421af628e82f925d6105440f883b05ce461443b91730e4a1af2650cbab1e5530b6080939b1e5d21164228c2d06f216ac28e91730e6a218c17582f90f9a212c8c68af31dde353c83e4c2da5de448c17c8b9d973a4baa422c101108a328481a82f9148f0ddc52392ea908b412c17c884525d514de335873b105e19241f28a9b09621594080840b038e4bfc186913d0b1a147497793db06f216ac616870d0a6d4bfe258919118824b8a8c8c653208d328628e85a7232120be39d882f1941499e13a91a1845e0ba2650c6531fc11dee97f877a905f20bc39d4bab804e0ddc8d0482f905e08b49754b5785f2487a116c787103e0ddc3c282e9045a09d2417c6531fd91cee006873b17562a6c1f284b1086632845ab90bf20aa0de49338837105e42ea933c0050cd642bc9338af296af0f942b28a9b0dae003419684c50cd6193c353851d16ae0de42d58cc90e6a218c17582f90f9a4e948c68d4f1d9d2d5e7a890c905f2113c5ab93f3803e39525b4c5ab16d10cb6258800d065a193c35393f2865b12c432493f30e1a1c0437e832d177d32865d58a9b07ca12c4080873b1942))) (q (ReplayFast.packedGroup 6 0x4b6485a85a918461efa96cc37525b216ac86552d9a50e308c7a7935d1ca548c632991329ddf452c687477b804204d2395c23d047e0a44188924482431cac45781208e5704843bd8eef0a3a1caa777c51d1ddd1cae3958b530052008493c8e549ddf16a427c8b5310c621a401487cd103e4b648644ebd80524caa554c29b248929fe3298ebc8e6b1844382472b8e1a1a9c1bc85ab19921cd4431886905d622cc40f8d9105d21cc41888a7f0e5504b69aa878482430484096912125d6490c3c28f81004213146948e86825b0484096851d155104b61bc85ab025a42c418c82e9264e2072096c51d06f216ac6648869103e0ba418c812d1e9613146948c231c9d04b61bc85ab2461048628e812d02412a562628f5082433bbc0b4811909ee21a440f924325da3dcc985844b265e177453c81e902c60c341ba878505d204840938a94a65f4bb47778653216d4bb697684f710be455420a843310d2490c777865325de3d42777c5ab06f23324431914111663bba096c12d16514c96329905ca5e710cc63252ef898a10b2365c06b0d954bb653784f6a5b30de49aa4d918d4e36423e3c00500121f1a958d14122ce2a5a089c1f303ea044a318c57f0e01177619582a7048114fe28e82f918564e1462a853f103a205c3dc883d10ea045c08a84150d76177426a86308e531d943b38728a543164c338527d9aae1d0292dc66b106d48d60f180d696b31bac3728b5905d145c6353870d0d9944e63538f2da2ce22d417393450e59377618e8ddc9ddf1cbc34a888a8287050c174410789e6041a73fd17d1ffd373e329909e9b8f3b6c6dec6511dbd35c632890649a97194c7a14bdb8cd64382585c51b23011f1e33884a305162c2c6a7410797b6041c3e34d3785b203f209dc6130eb9041e099811924fa4bac08392430f0a00a4010813b212e13147a1413b801234dc09d844b1cb2322c523c66b148d1cee353873a97b704cc5ed87c69a8b4f5c84d4d3782761e140109340983b19447304bdb97b6147497591810f0a00a48504bdb8a3a4bac09d91810f0a00847314b77983a222a3e3c1330f8e2ddc0b48bdb020d34be0118dfe97b74bac3c392db17b634bc32993e92732436a697d097213619ac96c8f430542222c8504bdb8276349c5ed865121be398433592d9003e3d725edce5d21b6007c33592d91eb12dde09987c71a5e04cc5bb866b001249f432993bf17b6349c225932f19f2291a5e4c74f0bf51f1e09987c70a3a46049c94b5996b21cba5c4c0250f01050e373872e82672e24099814327b92e26099814326f234dc5e4813b171204cc0a18d450ca230fc73d4d45987e39fa5e4cd370266050c98b933c8277001409d8bc8966b2cd48434d378266050c002937f0ca2421c0028dce99070a6c7ba4b358ca2420a0acc655190504ce099815902862cd418c865509062cd418c92eb103e0ba41bb9092966b14dc32a851d276e0dd48469093166a44e2673c355066532d61bc8ca09907194c84648618ca243123dfcc45089e394a09ac541063a1dfc3da87bf22ce04d40b8921c8a8f1944849413382b2050c2a381330a3a218417a92eb0f76207c976878490c3416c2a084f710d2207c607905c82674be428e8119000a320c18e854109ee218443487bd103e48741bb8bc902663912641d2f921264be40028119179231be5a18e4298370ddc5dbc02522852dd61bb8b13804a48d490e454782b2050c5898b751836151c82b8bb706ea19ac405827525b24cda60dcb7516262edc620413b84be04ec4134bb78a3a002441e886722e613dc2c9853d085e10cc208847f174719ac23d4b1396ea2e8c2a3905b20a6415c1ba8b1320b92e8e97c851d115e31044338cc921012dd65d192f916ea19449db4aa9999229be4338c409077146c5378b2884af32d48c641a5898610c20acc159271a056441d81430a3a06942a084f710d2207c90e924306ee4d2433592d91ea1069608c866b25b2306c92182571e9d05665db86551076050c002866b25b2306c3c3881f15522b1c0d2810102b12ede41d8005176e19ac96c8c1b0f0e207c55493b1158e4eac08093ac983714740048c1190d2306a5dbd34910752cd68b8880a94fb06fc53e483b966a4e3459a883b02862edc85a85410a3a13dc434881f216e303e1bb921c826700840ab8132976f147441d8143166a046419b8c6f063a150460784f7096221a440f82e505d6353c6088bb7090a2b1c6f54c6f976e2b1c7294ba398de2e8a608c51d08be21244269155230a496c2084c0f8a3a102c2168431086614f42c0856709ee18ac304885f0a6645546078c1108b2104259ac83b028649f4975935309624bbc59a86550ca62b1c93a8e84966b2cd4637c65127992cd60028b351a6d2e8e8098b3582023ee2589c5a915c74b1c6238762958f4e044138265027704ec589483b8286095c08080051816494c9d4863b07f218cc6a284498b86020212bc005254106967188c8d1e59056670e8c8d1e31050e12b81590286069408c81070cd6112c5718dbd1b8d095e12b81590286069408c810708160034002866b106e14e4185844b17922b8c0b08c951a9637340ab82f50a422a9212bd349028505660ac8143034a102c00682570cd620dc29c866b001a20dc96c851d25d6207c3fa830b24860ab44f48eef17460b9c136821084af05640a181a50232) (q (ReplayFast.packedGroup 6 0xc0fc81fb07e22cc404d467580ca026e319863b0b8e35aa044c26f08060fe414784ab0136022464781ff03fa113c02d408984de100c1fc828f0956022413b81ff03f21bbc33a8d65004612843c08cdd10164c02377c26f04ee11fc1fc8403051e12ac67e8da300421e143c088511016343a33ac2030c660fe431d840307e20a3c04d84a30cea34e4081844986fa112233ac09b23bd19ce52c820888db009c0128cf288d3008c777426f881609dc23f81f903f60fe4322863b07e2325c257867308da119423480811b8202041b383ff03fe07e41fc840307e2041c33a8101020a340464a8cc3004230043c08ce110160354148826e8ceb02041fc83f106f911b63398c970cea18ec322840b095e09dc23f81ff03f211b4004810708fa035c37785930c6618ec2e28103194631f46688ce9199e36e694983e0994736dc6008ca3190231fc6458377250d36de65d8cab195e36ce1ba92868ddf05a40828dc51b66300464a446d87f2100c64b86750c76191420584af051e18cc0fc81fb07e21bbc236800308fa036c354837f1b7111b610083f908d91bbe6db840307f2325c14782150cf619d432083ff01b6198c38f86ef086136de31d86450816325c257840307f20a3c100846d87e2003c604846d1b6d37060cb837c9b7306542e24673992e100c1fc8673051d36066e091b89ad736040404d4d994630fc6884c978516325a6a3c3f907e248a41be4c999932193a659c37f0101325e044809b192e11fc25186750cf6351a64bc40b0c8a18ec22b84af0cea026c0448cb3192d343e230827319ab164c1b380809967080c09b800f020e32640998d8a99330fe41f892ac992f18ec322840b08ae12bc044809b051611fc0ff81f908060fc415580d504ee32646b58c96993335349818cd4992f32cc9818c991aee343c8c98c969967338c63e8cd7053a32cc6874d6b84ee2d9a6a3c2771a8e2d9c1fc83f11ad6080c09b800f020e36e4956c1050a1236de1be808096cf07fc0fe8b669ad7324c6a383ff080609ac6b592ad1b6d08de4339159046d20964128708a8930d840a254478b160582a22c5e90a69510e12a823ea88318442b3543fa87209041ec8384a87b463c990543ba86e058a5f2cbe500c150e611f82cd048150de2c2858b0a1d50d616c80fea8670dec1bb8ff6a86315fc2f58386a85f019403385c6a85b0fac182542b87aa053c0f348c986ba058a39ec6030e461d5c464873ca85318642185425a8465094007542784060cc2a12c8fd04da23faa11c905001d50861d6828e85ab0b54147541f8b1e10baa0ec941001d211e0488846a2db45b438553f78be606ea6e5c7610df936ae27893f69b4b36ac6d285211b9536ae28e851f1b55506e1d48304a833009c3c053f18cd630429f7c52927dd2c061a98b00a5234a443da52f78a3e0be497b8c5498a30a9462853db8a3e4fc2553d3db216d2a865538aa08f9302543e486baa82f3c9c7b685ad1ef5504ea099415a82a16a42d590fea82b441c2d690f6a82740bc81385a7204950468f490051ffa169c7fd51e9a3d216b42d59078a81f423c7ff85ad20f5503600d821ca817431480785ad21614fd69fa90bf201a16b485753f5a7ea16ac2d3900aa7eb4fd480a53d191124f42a04c5e308ca171aa03d00f037e3ed2a02c6350b81500e801874f1ffd5006a0090a50a3e42a2a00c5210a3a42ea9ffc56727fb16042164c7181aa31c406c53fb868e20a29fbc2dd01f54fbe3548510a7d30f4c1688384a7bb15440b3814aa7b31a0c33f83af0bd61d2a9e8c57f15c94f3e2f084fd16914f362f0857f0c120e1a9c9d393084913ae2758660a77f138c9dbc4e50cc14ec62428460a75b199c9d5c66105b647ea38dc71b0b22053c0a693a987aa0cca9d2c30d06fe0f3c0cb5393884e2e9428853918a3631929c7c61109954e361ad835f0ccd2f1621284230afe2f129c2c201061549de22392770cc14e0624e8422a6ff0a6c15090b8a6ef080c00753758b564a1a5b9d1c316e54dce35390ea8fb3146c608453f8cd614fa11ac29b094208d413b93748a7f0c643ec86550a7d1f663ec8201063200a49b9829b09423af43c0827705d61fe411a9375848608623ecc7d90ca6295c84753738caa194c36593728fef0c6401487f6a6e73df441b8f7ea69301949b9433f8c060cfa591c0651645291e0368a468d3f07dc34f468b8ed61a2a9a2c203106d070626881c081c7005407151dd8d524772937cbab211d2c8e59185bd24dd4cf6124933785ea1dda3fbc7791d7a1fdc14d8235040e1282704c6511c114cd6060859326630d9c0de819ea65f0cdc4bf532b8b26067a591d26f0b6e2c8a976c64b0d954b7617a8ebca4770a6c5c75233840220da73bc78716fd308e1009232952b113c333477b86ea0b9c40c914116fd04d691d80d4824304d4090811909e62a546168c230ef622bc3288e72984713cc08c8c2d0a820c743b893bb25b21dec7054a95826a048408c84f3152a30b46118e76985b34a4413844f04be184433385830acd2a560908119026a168c54a92d925ba3e1c6168e0898470dd44578c230b56449273bc8af1ced4b6633586ca952b34a412f823d15ba131491547bf8a2a319209ac1210f7e04d41ba92d91bba16a432890b0826b4b642a0831d27761dc454a8d29026a008472a52d9805204d23dfcc4b06ea) (ReplayFast.packedGroup 6 0x292137c80b0212042c01a419387f20fc4659845701361e2431981ff03f207ec31d81fd0b2617042308105109221448b48787032606545498003285e333c655826f04fe313c63f8b6701c633f2137c26f0f09064e3c4809b03fe07e41b3819304ea0a443d980d5199d1ece3c482a11a09105e3288d0c839b1e240ff81fb19ae2c3c0e68cfc84df1e2400f8d9a805f1abc1fc802f07fe0c22056c1f903f601b46718196811307e40fd8a30805f1abc3c4864103f207ec31d840307e200bc3d98089199e02b41378cab082e081429d87c900ea03845678b41015e0aa457747c98c8218ec29d87c8882f1e24678878904de32ac05687b3005e1abc32081fb0c7614ec17f88430f9109be01780ad04de11fc3c487b319fa07fc0fd8067014a0334689827719e231fc17f9225006a1fca137c47f0f1233f40ff81fb19fe121465580a51986353c65140ad8f12022466787b3005e33f4357864103f2191431d826f0a761f244078417095e20fc6a78cf105fe2d2c056878484df1ecc3c4802f19fa1abc320863b03fa14ec3e4880f082e09bc41f87f50f9632ac0338b0f019a00446788c7f05fe025401c8aa48f971e243d986af0c8218ec017853b0f92022466781f901c21e1423680ad1b322d02044c7b3005e1abc32086450c760224038853b0f96203c2ce84ae901f07ec0fe8bf9119e2c5a3e5c789005e33f4044848514bd1ece3c4802f0a4233f2044c789005e33f46558063019a33c417f859d0111072e1378b0e819b005c66b40898f121abc01786410c7614ec67e85210f92018c0ff81fb03fa2a940e48cd7014a005c008847f19e231fc01c923e805f1e240ff81fb143a333c0178cab0f1e006403180cd01420224587402f8f122874667802f0a2a072c6808a7b0f6602042c98501152633b440787ca952707e40fd8ab48f671e2450e8ccf03961ecc6804a5f8b3a33fa50ec78914be1e2450e8cf8945b316413f9218943b1e245518781103a0b9c1bb8d10819b00640fd81ff0f1e072410f402f8f1200bc67c8a9305f2333c6778c7f143a03846558019019928760ff81fb03fa28740858a2c95471e240ff81fd003e038c63f4a93805e1e240e58d0103f207ec0fe8cf905f21ecc57c810b15262ebc5514af983f62bdc407c78919f233441ba8cec8f671ecc1fc83f10016203c1be47b38f1233e417c836705ce205c8b78d47003600646788c59195500be3c481cb1a0207f43e487b3199e29ec4d08aa519f22be41b382e7103a1e046a3802f002a31fa57cc1f9169607ec57c878917e22ebe0b58ced020a2ad6034819494f71e2452fc2f919f11ece3c487b319fe07f40ff80e318fe007c52f85932362341252fc78901020d9c63c8cf88f671e240ff81fb0f1e1ecc6554a318b7e01b40cb47b38f121f240708bae83971e2435786410c7613cc28f853503961f245d7851f0f1207fc0fd80e119561e3c00c87b319da288e0e491f68f9307fc0fd81fd14be28cc0848a2283971e240e58cf88f6705a427987890c6607fc31d81fd19fe170c2d48b5314f600bc55a41cb8f1218ec357864109e614d428f81ff03f207f417c8b4b14be2a9451887b319e2072c3e48039175f33bc63f47b38a3e18ec357864109e614d40fe82f9154a28c40ff8a5f03f22d2ca068baf0cbe072c5fe41cd8f1e07220e5c57d06a20be428f81cd10d2207c3c28c5505ce00bc1db815d0f66072a0e6c57d06a213dc27c85f90b26073404087e306ce1f14173815d262220726cdcb4108d9366617f8b4a9aef1e246928cdd250e33f26b2cacd0089319628e8c649a2f041c6c54d1383fe07ec00880a0995b14746564bb984fe47325adc77f0f9e4632534c1ff03f22ee45ad80af14d1343e2c987b48893164c230846309621122671c5bf14552cc60fc81fb07f20fc40328b3099af07fc0fd8b0f192e0282560c47f23711e263c48ac099a301a44074ba98936108a20fc41f0a212cfe1ff83f908060fc48f183791a2d2bb6124914c958328ac0808380949b0bd46a14a498996347251cc443175d28c60fc81fb15f22d2c0b6816b231128ae1c081f903f60fe41f8866f06fe01b40ca43818c660e02514c44307c911260ff81f9089228c45148079147202e45244a2983fe07e40fd8a2b017228a2518c1f903f601dc0588075158111265188075089128c60ff81fb149a01e451841c983920ce604d80690941072666881c906712b363cc8778953f0c6418f8d989107368466b44a18136203c337444983f207ec57680af15990ce604d833908920ce46bb8277094119be31983f90c760fc41bf85c1010111260ff81f908060fc41558ce300d2035219cc09b067219bc0348448901f07e40fd83f907e2366a337c40307e20aac0ff81f901aa11263298cd6867318cc32280ab09960ce454d83ff07f218ec1f883310ec20dfc40787050102156c2e043398c66191405584cb19a2112419c866f01b6203e31983f90c760fc41bf80810b82140c21844498f12203c31983f90c760fc4080844886730fc4319875f0542191405584cb08060aac1ff81f903fa0ce44418a9f167e2ea408e8d0d19e60c6c67c4cd187f2100c14780891986328a441c3ff07e20ce40ff81f9096e220c6df8d131765330e0ff81fb0012379a651c08908060fe414781ff03f61bbe3778675014112ce259827094b309ac33246ef87f2)))) (q (q (ReplayFast.packedGroup 6 0x7ec2e180651b061cc40ca836703921184587884d002e459c52682e68e6307fc0fd8005144519be27986ee8a0b32f428284f30cde1bbe0fd81f915a607f454c86410c7614cc974466f9b0600bc2ce8cdd004a141404083670a771e0440e92908a0b033423285051baa3372282c0cd0a031194017802524e61ed20f7c59d19b905ce0d1802f004a1dfc3e781bf02e633540f744a180264c32236c021004a31f2224c5ad22c9105e2d69286867f06fc66e42b1817246b2151c27f24324982140c1a303df00940df9280839b346c1bd8d7e832712c48d7418b96e646aa066c64107fe0fe431d83f106fe07340c583090a7607bc06682a303f607f40c982811a66068c58492f515150a060c98280854707ec6d68d2505f2064c0d18af6819b07bc04d818b039a07fc0fd80cd1b5a32f46928067014a377c13b881b1a8503360f7809b039a190431d853b0316167404d83f907fe0c2401783f106fe02042c9878903fe07ec1378067014a03340e58277054630fc6a68c8106ee0ac2151c7f310160a8c69983e11bc10a8e17c8521244a2cfc5f8426f8f1236dc65341ef839a190431d853b07f20ffc184818b04de28ac1f8837f010218cc0fc81fb032a02b4668942f03de331c65e833f1995062e6c181cd1b2a09bc1fc864107fe18ec184853b0a42203c0c580ad1662361c2428cba83170734320863b0a760fe41ff83091b063654290880f1b3e0fc41bf8d1f05460dec0c5426f839a0fe41f8837f01020ffc0028cc304de041428285010612105c2248d951b3e32ec68f852106f6062c61044498102164c01781f903fa064c56a82f905ea34cc6638d53231a1f449bd441787f20ffc137830907e20dfc0408505020a00bc0fc81fd1b0636b40c982f915a909be1fc83f106fe19041ff863b0a62074418484171b5a36d46d383770a3e09ba20bc1071b9a374c19fc37705031484137c2f917e107361fc83f106fe0734515866f03a218ec32085330b3a09bc13b8133005e36d466e8377004a4a3a137c0810b2600bc1378db519ba369c1bb80251bba1dfc89c8db084df02042c9802f020e33846e9802524860ddc3bf88b90e5a3cb439886490d09074668b8d82839b0fe41f8837f0102164c017863303f207ec31d81cd03a206540568cd1285e09bc0f78d831b0e0a0466d41ef839200bc040859303de36d46e18ce905031214921934c83df07fc0fd837703de337466f84851726298453241ef86ee00bc040859303de00943c091ab1016207445b884b04e609d48fa921d05ce1cbc13d828105220a8419f844914d2156c6df426f805e329c65d8ccb004a0ddc017878110162074650827523ea4a8c65b41d187f20fc41bf809b03a20a8c01781ff03f6064c1378caf1a4a019c05281cb04ee2c14640426f8102164c017826f250e1674674426f805e02040ff81fb056209dc052826f04ea0a4420b881d23ea0c4418c8241196d105e2c9802f03fe07e43e891cb194e01ac06a426f805e02042c9826e856300bc040859307c209be40588090fa2459c13742a3813600bc0ff81fb1b06367c65d8d1f00ce02940e582771b72322a0e8c09b07f20fc41bf80810b2600bc0e88d9f1a3e0dec943859d19b5074604d819303a200bc6508d1b0d5219ac09b426fa6aa1e020e8c09b00e20fe4201866b03a2470414741d1832602042c9802f03fe07ec342873103a209bc13f88a484df47046ad41d18e5a22dc45c87d122f61e020e6c00909420fe41f8837f0102141400686a90c9e11c4218419386ea0ddc69d418b83fe07ec5338075161100be3c4819308fe062c0068cc3195600bc67e8485020e33fc680866b193100be3c4802f1a12064c23f818b000a481468084270a2a0fe41f881cd09f2164c65941cd8f1221a43c28aa3199e1674137418b8f1200bc68482b10316064c23f81ff03f607240528cab039a09fc67888cb0a5619ba0e6c789005e34240c9847f0562062c0e48cff03fe07ec0528cab1a2218cc31d81cd0006109c2958d010b82169c0e841cd83161e240c9847f0562072467f81ff03f60294655809b1a220a8c66781f908060fc40e6819710164564157844885631e240c58cff032611fc0ff81fb19fa12143778caa8547062c137c789005e34240c9847f03fe07e404d866f00d214ac8ee84210852035a0c5c789005e34240c586a91455062e137800b031509be3c4866b03fe07e420183f104de333c20b8de30c9d09be05581930f1209bc655866b03fe07ec20183f11a0a105c09b864f19e60ac4151891d00ea236a20bc7891a0a00bc68486a7082d09be0c9847f0f1207fc0fd80671bbe344c0528cf118fe09dc2ce8ccf003e35e48a441cd8f1207e40fd827307c20d9c0ca8cec83271e240c98cff0cd61e240e68d048113041404441cd8f1209bc66782a10f1209bc667802f1a1207342369345082d07363c4826f199e0734655819319fe07fc20183f103fa1f2424d80e318fe03841578a548f931e240e68cab04de333c8d591c3000245548b487830f02202c67e87c918fe038403e80bf096210b421984110216010a3e4c1ff03fa36043c481cd1956004c67887b384fe09c2137c7890326297a0e5c0110396344a0e6c789032633fc0fd81ff0f1e019c0e6859d199e004463f8cfd08060fc40fe8d05055e0a843d98277192e09c454e826f15d51ece0fd81ff0946) (q (ReplayFast.packedGroup 6 0x177c18283eb12720e6c5128a310bc625e431585cd1396250439085ff02da274c0d5875f0faa1b5c37986f510d627244d684f5025615ac2a245df874e28c42f1862b0bbe1c943918543141d177e5128a310bc625e431589cb0e42274c2a1c3dd0ec10e9e49c839b001600345128a310bc625e40ce864d119e089c9c286cd06be1abc1d386350c56173410085df117623144358a370356042c18283eb0a86272c487816b02ce25240f58a27000e002c04f4543801a001c005816f02da508ca0e83e3027e04644e485f909ea15ac2a149399462178c326800d150a28949c286af119e0e9c113897b127225d24bcc00d001625e249cc2eb001a002c49c897112f30e7c9d2493992f2246c006820300160d9c0b78725033a177c8119015208222ec1b784f524b225dc75e8f9b021623f409f89390bfe073a518c8cf074e28ae3258684944f289c77083751d71289e1bd83771d65289632688cf044e4e14366835f14470804a0d4a1f82de287428d866e943b05bc8258377203d25ce81a903d0b4e412a467c2010e860c2a465c929081a249a460c05723f51ce64ba807913bd1b26039807512e50e9e9c28743074e089c32682010d9a0d7c182438f8c9608041c742278c9608042f485eb044e01c446583a7071f19fc16b828e844f178446785ed0bd617a4325800b11120bac10093850d0a1abc364827723fe0e9c1f6833d06b60d741a98227125a24cc47b8931143a15f48b68738844f1abc2e68a1f1182284c3b4837f137a259c50681f30b9a0034101800b040206744e8822728224fd41c783b7035609148ed48c18d5e18ac2e6839d0e82230446291ef146e06ac0b4837d044e26dc505861d0dae1b743af8a0e844f05a4101820102de47a49fa89ad12aa089c8a44a1f801a001c005890f122a0e743a088c5146e06ac0b4816f06fa508a50ec72506fe248a467c00d04024fbc18548cb8c9617ac2f48684917f09fca0848a5859203b2441c3f707fa0c22421c83f0fea20e48a0827f178d203e30584308fd310c4903860b039902060a681530b1602023e5c1d502991f260cb83a306fd1e3e3be85d30aba28d430586ef240e16d40e64789865e1594381c431085e090411f865f184e1c0a2fdc37b0bf51cfe39f8e3705f2390239fc2f505fe397a398c6110846138431946ef8a1e2cdc28946ed8e861b4a250c011040212841328ac7248219d6227805c8cdf41041bb901a8c8b26c400746418a2a495231dc5930a1900be287802f272501be017806e8c6700bc5e24627805e50c2311c02f27d1170e01793d08b5f00bc572459d805e4f3229dc02f1601140601792be894b00bca1f446d805e2c8a232c02f094911760178c0a883f00bc5234403805e4d221ffc02f0dd90fe6017930e87e300bc39f4387805e2c62143c02f050d0e16017922e870700bc63a4381805e341a19fc02f17490ce60178b6c856300bc31341ff805e188a0fec02f0fd107ee01785ae83f300bc53a41ef805e486a0e6c02f070d0726017838482e7126c0b941918b4e471209ccadd149e04e41ab927a81c701a40ee92a6819b004490440ad83aa2adc044c14d01030d5c0b3404184860102017c1ef005e14f40e4402f839a00bc06681ff0b3a07f4071833f01020224158402f819a07ec0ff878f0b3a07f4071833f0102022401787b5015a07e46708cc101c2055c51281911ba60ddc50f42b18f6a362a137c78510a20ac423141f98f6a32520e6c339019a18cc3228a4882e7110c210409b85d622fa040c3f907e20df404085930136033431983f102e61d7c2ce81fb03fe1e3c3c483ff066a07f4071802f08060abc1208883039a0a6c54f8a53176609bc0708a2683a30a448ae41cd87e20fe41c1802f03f607f465b8c87167a07340ab8a8a8397237c11188da839333340664189800a107a0b9c0cd070204d62ad8ccc819b04d40c4806d019a07e40fd81c9032e11942168433026a167406681f903f60624036819708ca34a419f8ac102e5072609a8189011205cc09981d08313062409a80cd07f20fc41be842d08ca02020c4c135019a16740b9847f0866113c19f91b88223055c8cd87b7022104d604d863b0c8a033425780650e6207e40fd819506ce07fc0b981cb08fe00bc3198135192600848dc91ad08660a440c44135813607242c980cd08fe118404d863b0c8a033425780650e6207e40fd819506ce072c09a418981aa062209ac8510f0e212c0ff81f9235604d419f43418b4e375a19fc46d005d072e322863b019a12bc0b98675039505ce0b981ef8b2635aa0e4c0cd0c8218cc0ff81f903f6191431d84af03920d0400291f682e700bc0b98cbd067e337403180cd03de07245878011191e00846ea84b11b4611fc22e41ef83de0cfe280833f1b4e022469280ab1aee360c1bc8db48a0300bc01280cd08fe45946d14173867e369c31d8645019a01c425780891a4a16740b9433f8c761914066833f00e212bc2ce8cdd067e18ec32280cd00e212bc280802f004a13cc04083670dde14ec6c1417382e63372282c27f18010cfe320863303f2191465e85050b8619bc0e4833f000a1f241a08d24867f00bc0ff81fb23ee2c3c6928063067d1f2665e802f0b8619bc0df8cdd00c614146d180cd08fe07fc0fc801101ae323c258802108bb458c22e45c38c7603342828da3197a13cc23f863303f2) (ReplayFast.packedGroup 6 0x17a48fd89d500a20284471807505ea3b72022c247044e173448f804506e224cc32d865d126224942bc834a86e3091c0228371001a001c00585e50bde19e4053891b04fe0a640ce8a2712450dc6113891f0b9a196c32e8931124a15e41a5874912650d2e1a588730d6645b2022c227123e091c31a862b0c9a0034005864b04020114499867f0d0217a454285e3093e119416986d3125224b414786b70742067449189730e4a0dd48794045848e001c2f585ef084e24a4113800d0bca24b4325800b08f61934288891f0486080c10087490e861a0c14c940104ee0b4c0ce828f28260284465820d01be24943f680550f321cfc0118044848f089c326800d000e080c005864b048e17942f585ef0a2211ec2138543123e24a448c8927125a081c1a3891b075e0a640ce892327ea0e2c12283710cf224bc3b584d7111e1dd43a18da489af135c350437186de0dc22a1c6f50bca150c00685e5001606742f585ef0c96002c2f2847b0e861f5617a82ff021e4374879901f0b5a27d237ac0070bd617bc2138227001a192c00585e508f6193428889a1134a1bd40ce899902de504c28e866e8deb17942a1c3a50531091e12385430bbf17842f483208b430e643424321873228aa14cc00d00164e92123c5430bc20c84113800d00160674123895112ce24644aa829912c1091e32585e9048e1a1214cc16f0e4a0bd481142478bd2178412282470b42002c006819d0c9622241138299135224cc4e88a0d05ea0bfc0b79019204628742d3852920350a661238245001600342f0819d044e17343b385df03e60e7414c8999134a05bc39285cb2046231c1b7883485331d9c123824505ea0bfc3a088c7106a0a641b882cb13010dc61b883732045177e005800d0bc206743258889044e247c491892d05ea0bfc39290e1204643cc2d4852921d1168611385cd076a0fac1c780710b421d9c2ef891f124624b41cb82f505fe1c946ce92970e81177e3b382270b9a07cc1ce92011aae46f43a085cb03560bfc1bd89988b43002c006819d044e17344d4893313a228341ca82f503e605bc69091db03550df68ea837d13660f3411189888ad7001c25384268a87150c113864d0da60c8431a82ff1352247c4a889a10d62042c28f8521134e240456d83e306ca33bc38f8b1f219e15ac1148c2e8ad718d4315864b04ee09fc34284651dc5150e19082270ad625442a189188ad7089c12282470ad616844d4810f13f516860f982270b9a1d9c1ce8741118e20d41da82990b42080c32582ab05962f7a2d0c97d021e2622165c203059515ae1238245044e19343698203123e24cc4948207072e0bd43b381811236364c4638835076a0a6448e82cb85960aaa1cdc44f07c90c86113832112a224641cd8543821e25721cdc227064225444b38397123218dc31585cd0406002c32588890bd217844ac896105fe1d044628a3705ea427484b83850a52425484c84850b5206aa190c22706420bfc4d4891f0a8617841dd89a502d205bc1cd45438d5e089c31a820313421ac408589a712020f8c56d83650e3e33bc58f94008777089c4d4800d0406002c2f485e1134a28ac1dd83a78bc20e66006800b07424e92190c2270c9a0034101800b0c960c841d385e90bc2150c17a909d200e1b3c0ce81970d0a19fc1d083cf05ae0e622a1c2270b9a0034101800b1352247c4d2839d0e82231451b81ab00e209fc4b6838f07420eee4cc819d0e4a40521d3c2270c9a003410186d32022427417a89a1074e2a142539400874f089c32686d3000e080c21385f50b6a5002190c22702d20c8417a837507370c344cc4321844e173432680070406002c3258d61213a357c36986cf0a5222242f485e12132425c342867f0b520b5c4968a0d134a0e540d182fb02121d04762890f1176231c05083e315b60d94938811901e20a1c1da883506420ae44db923713190e6638c81c8844f24e451885e3144a18ac4bc8399073615ac1d383bb0b421c94496822702d6150c4a442279462178c113839b0776168439289f5144a0e64005800d12f2067449c864d150a080433784a70a3a09fc7fc45a1944a28c42f1893912f20e64005800d033a193454289cb093e080445f43a7801600340ce8935141e274c0b78725074d15ae1cd8a251462178c4bc83bb0e461c844e543bb92720e64005800d144a28c42f18979033a0e9c1dd81a312450eee100827f06ea41aa1d3c201074d0e6e1cc800b001a289451885e312f2067449c88cf040224cc4e88a0d02de0e6c50b8727074f09fc802439b919e089c4fd8a310bc62834005800d144a25e40ce864d150a2744499816f0cde13d450293850d9a0d7c31582010de650b43af4399801600345128a310bc625e40ce89390c9a2a144678227270a1b3431a862b0b9a0e6c49989fb13a228341cc816f035619bc1d387d50b4213d43939259140a285c37985670ebe166408c83b5039e25321cdca251462178c4bc822707760e6c4e389f502de1c941d343bb801600345128a310bc625e40ce86350c56248c2328a26874f002c0068a251462178c4bc819d0c6a18ac2328eb8873724e41cd8a310bc619344678227270a1b341af862b0b9a08041d385df060a0fac2b587250e46252450783bb02d61d7c0d586f30dea1f544ff89b724b2181409581ce8ad7080432688cf044e4e14366835f074e))) (q (ReplayFast.packedGroup 6 0x17bc2f285f3084e11ec2888245092227d403a8975075e00340058201077501d603985ef040201140038427001a17cc32685e50a22091424889df1252002c13b8079014e1682039c045044e193410086d300e601d42b5849080eb0e5400684d90c9a0114039810f0a2216d418682cb124501ce0d58277056a0804113800d09b21934369804500ea24a4833820320b218dc005864b0d0a178c54284ad093e27d48428ebf20fa0e642d4807306ce40044748ca1032e0b7407d81d51f4d06ae15a83950402089c26c864d0da6011403a89290212242c4fd906705e6080c82c85cd12ea1d042b5867b118a41cc2fa89df146e06ac75f81a3090a40042db907c835724a4038828d058206ac4ae816906ea0df44e342b5808a193411386d300ea27ec1c789750402419c00684d9072a0bbc1798d551aa2080c82c85cd0c961d0433f849f118e178c54284ad13ea0e641b3837117360ad418b8834871f192c13b868080eb0e3c26c840f044e0804022838f0c9a1b4c03a84a909220fa44e382cb072a0804022838f044e136432686d300ea12a424889fb072e1734494807102d206ac51b88c507d2271c2f1859308ca1acc4fc864b0cfe172c32d837712ba418c27c886904561e121f4c00700160e3c03a84d90bc6029c11384650402011432686d3095212441ca89fb0d6627e449481f3072e1d9c03885cd0c960e8433f865b12ba0d1c1be816903560dfc51b83b5079a0fa4149898888cb0e54022820304020be4827438f872a0114326800d0a2216d418682cb13a21adc4e342cb8402119203ac227000e13642a1864d0da60e54022864b040215d42f19203092227ec49489df0e721d9c1cb86b303e601d41c7867f13f223a41f583a10cb610644e3895d005a0d1c165898907720ae43fe457589b2103e2fa847f0aea127c2538395008a080417c906320c2103c82f4575872a1adc087893289b3193411386d3072a011400382010be2109c26c905f05f241ca26cc64d001a179c28880070be2109c11386d3008a080426c849113be27d424285750b43150c75f45758c96002c2f385f108f6011410081af2821150e1ca804504020be475d44d98c96002c2f385f108f6193411386d309af0e54022820120c20be483e4395872a0114113864d001a001c005864b040217bc2f285eb0be6109c23d89a50a22268424887470777504414c819c872b0114113864d001a001c10083950da626841dd85f10bce109c288849087770e541dd8227001a268432686d3008a080418684d70a220a6424883f5044e247c4d0848f0c6a33bc0b344d7808a001c10092030b6a12421ddc227000e0e544d0864d0da6011410089990776480c24885b508cb50cc2324491a4ca41bc290908488cb0804835837520090eee1138999123e26a4022800d001608044d2819d02de1c948024395808a089c006800b040217842f683bb13320e540ce837506ee40121ddc5ed0bbd0e66006800b04020674a0843959332247c4d4800d001626940ce816f0e4a408a1a5c5ad06f6272a190d09505af194c8684247890a29aa122c2270c9a1bb2022c2270b9a193400680070016192c10080450bda17c42f385f30da6109c288847b0cfe1a1416b8277284201c404881af048e26844d282450642147487d85a920550c86872877b2079091602285f1044e17342f685e70be61934369864b0d0a080433f82d7284201c404881af048e267446e84d9000e109c101800d0a222684a0089a90d62269c32d8951048a092407787ab10a6107432c899a848f0bfc325800b08f61934006851106420d2c12382f521c9091e2d4824686970bd480f432185ea4372123ca0d13ea278447683970e82136446188570a3a12420c0c80b0fa205da022c0450a86192c12385e90bc21a141cc8227030201142a182470bc2269400589a9001a26640ce816f0e4a46441dd4247808a150c11381811352091c32682030c960804369856b13420e541698465051e0d2c1f583210cfe267432d865d134e266c15586b1081a25f4854829d22110c86113864d001a2a142f1849f0641119611389a10c6a18ac23282c1091d0e561138181134201141ca848f821624021a5c20105a60d2a1cac2270302091c1de899b0c6a0d840b3805111ba137401689a1008a150c4d4839d0b9a192c340896d0cb609fc13c89a701de1ac493e87aa86e308041a5c3a1051d0c864d2800d001626640ce8a1f282506060228543048e089c31a862b0c9a0034005864b0402060433f86810bd2178c232849f05a60a3c36983a1033a1f52160c361000e002c05380a105a601448fd4181808a150c12382270c9a001c00582db03020b041b091fb00a2196c47986cf05ea0bfc08789fb0bd2279c05080751db90b0602285430302042448a41818ece091c16d80450a86089c326865b0cba1b3c1a589dd0582060446188c510ae0c844f285e9021e27e2190ca37072a07cc31b85cd09aa21f4190848f035610742d289f90bc2282a190c07100ea23c4a1a80510212244a0c0c64b0302172c4fc85e90bc2282c39285a1139d0b0602283950a86091c12186370b9a18942b685730af6280c4fc89130b3a17a41b08a0b13ca47ec016805111e20b042e587250642273a160c075118623143c68a3701de06ac160816f010d0d2e2e6800700161acc1a585790afa15d448389d706c2) (q (ReplayFast.packedGroup 6 0x7343b581e30382196402f81cb0e7e265a0e5c7ed23ca38720e0c1cb06ca0d641af83630b3619ec0f1833d07ea0ff41f682030556177c3a081c10446263c16384d1049e09443fd888d0d41093e111897d04021bb4103828f021216920e0c201132e26e44bf82c7038222544008251040e25bc14781090b95078e33d859b0e32001c101820106c60d7c1ac8365067a0ff41f681e3132e26c4312805f0cb226e4163824f0ff622340e082ab12fd078e0e59223008a1c740e687150cf6001c1b1835906ca0ff458881e29023261c4f6868f13e11f060068007001650920d3c045040614c4a00890b13fa26240d389f28ed700340a58615029d078e006820301fa391c3a48e0f03c6052a0e5d223008a1c740e687150cf6166c38c80070406002c100836306be0d641b280590396391c31289970f821d2489b92351c1d072e3b581ca8fdb080c3a4831f1cc1072e2cd8359226e072c1ac859b226e1d041b28363000e016433d871904020d7c3f6899712fe02cc7038dfb05ee37fa3f6c2010e7e1f023a0c9b10446261a2efc5df120519ee911859b008a0d8c1ac83650e3a07343f6867b1206242446a803d120e1964488876b226e177c3a0476b8406002c1fe83ed055603623a0c203226e1dac34880b31e9519ee91180450e3a07343f6859b001a080c1ac836500721d0446f88e70cb223bc21886130c2a19ec47a814b11ae44dc346811d0ed6088c7da47fd8ac210c21cbc38b072e27423f6c3fd244600b407e84310cf7080c00583fd07da19ea3e0c8dd133e080c005897d01b2088c0598dfc8ed723fc01c88da8c4b1894723473583aa052a312ce5105ee38d22cdc719008a001c101820106c60d7c1ac836507fa0fb44a886250e2a1cd44ad859b0c5e1fb41c082ab0ebe253c4b486990d3b38fc4088e5c8b370d8c39a895b0e2a1c643fe862506ca23ec0fa835f12a20d644a98045001a002c3258201067a07342fb88bf0cb2258c3b584d11186053c4af869d0ae21dd40ae86e90f821f144b492591062183430d847d12c224dc439859b0782073a461c96312b623ec4a9800d04060804309861512d2052c49b868d023a3f0c7da831b0ee922fe003820100be1cfa39ac7fd06be0d8c4a8871906b20d9444787348ffb18941af836312a21c64003835906ca160c2c6805f0ff9223e271887d89ca1992439cfdb1f420bdc7df481185ee3a0a3fec8fb001a08040a7869d0e8f383470882f71c3518961b1836511f61894223866512ae13c43a347ed8c5e23ec4a9800d04020fb40a7895f0d3a1dd4374875f12d1189638e835f06c625441b283590e321cd4218871d0e321c541b1836506b20d7c4a8873512b601140e688fb12a6003410183fd07da1854309814b126e25a408e862512ae19644b1868d1fd63f0c18d8fb48c4b00b4101800b086600ec33288d90c4a204239ac045039a19340f7873511f6254c022800d040207340f786190c2225a40a5868512be1f5637487759f8e3ea417b8fee8e930c7418c8e528e8f00ec46c4741807200fc47145778aee15ec4eb448f923e123c4d0473984060ddc72a46f587d20732376c94f040e25aa34ec953024a257a342c685136a04744a34685823e049449f4681821a0424494467b8c2a189615580dc8be7032c89b45ef87da0aaa2efc8fb044623fa2e5c96f012224822d2c96b012224721abc36f0c0e0d5a232c20319cd0d5e1ba8377039e4e543ab4171808a18b42e583f90b96182c30c861102e2169400685ef06ae054c1dd4357801a080c0058337029a11941ab8333079626040cf837506ee41322d2c00d040616947e38153029a0f2c95441718b96184430c862f008a18b40f7860b0962080c08c8029066e177c2f781711eba16941b382ad0d3a262c095897e8bdf0a6c14e8f7e8bbf172c022862d07f1172e21885a10406002c30486150c26035c06e82cf0522172c0b885430b4b0034005819f0b4905c61018119066e00340058319136e24fc4df8b8f06ce1c9c0b8819f2099172e00585a10c2a037430a8609001a002c2e6819f0b9616947f9904d0ab20dd489685a913951736006800b061a0f343e445cb8c2a1824006800b033e0d2c2d28f9906ee15644e585a7207d168610182ad0b41169687a834b2041168621882030b4a3d747bf8563053a16822d2c43104060a6c4c384b721da158c2d0c3bb066e15d618c897e8ad7080c1564543879a0aaa275d395237d12a6326800d0951136622381cc89af0114217855107f112a62c385810a1d11960068203029a4aac0a9440f8c9a003428786090a210fa6326800d0aaa10c430585128777080c1d3cfb90733194c7f5439584fe4722075c29b053a03aa1c7c10f021a23da1beca1313f61ad44d442ef8c9a0804185835d278105b600680070016272c0b6941c85bb13a427542b585a647ea0d5d42b03d501d6006800b03ba03740ca83cd00e70e941bf40458c9601cc2f485eb008a06ac342404580e6178403a82b5008a0d2c00680730bc24fbc325800b1112135a022c00d00e6178403a93ef072a0114100906b05f24242160c9d30d32260215ac00d00e6178403a93ef001617b40ce8395008a08047fb824585f24002113c59907ba157c0f441ab80e617b41d340758c96002c03988890bda1784022800d033a0e6416589ca80e70114326800d000e002c325820100e6) (ReplayFast.packedGroup 6 0x26fa54ecaad039904263688108923f080c9d445a18406430c2d0911e8d0306ec247c681091d0e3e17a908a821300340a7864d0e020e3c08486811201042654e8201024a1dd4084891e871f27cc1c789a2953b265c54cc10d13651a061c7868112152a4e37e83369517161c3334a37856a199250ac20301a60ab2501ca37142a280a51bca37140e1b744da4a7b87aa119252fc20307b2297a45ec2d30cc91b2636488bc80a3080c10082d900a209aa53bc1a707ee47ec33242ab84060b441554a7592fe04ac49d4a5f859a0aaa46bc20314be3c2a059ca75127602cc46b4a75817202c446d4a6b840608047da8fa504923862534c953025624da533c2031f720a6c78c49278016035427380dc8bab17542e8892694cb02bc0db467f8c961384272867e94c30bbc3684a5f853a3c5250dc20300160aac15682cf01ad23e650d868511f1295649d811f11fd294e52a820314a63d0a52ac2030536475a529c29d1eb1293e7e386551f5929367c5831b1f311b6e4ca86db132129264e986db139d291e4d586db134d28de36d86e3137d285650a86e913751fa6217858d0fd128c610192831e8528ae0b88fdc944b10bc2c787e8943b28740a94a2185ea416a3f4c0450fd1287664f881184062872200c203097e0ab2196c2491e9505be196879482db204420086990d2228420b5c16d02de05ac4a44a1f90f63d2250ec3cb0665286e0de853d0d0a04ac4814a198bc618240e6487b9e3e3d0c78581211e8921b643d8a21143202e450d475b8dd221b43ad4a178ab610aa509cbd522d525be4b785bb039928362d491b094170cac19381c893f7156c26189ed84a210ba4f3c6ab0a25095e2d58257199127961f0837b03011f1e033801704021f1c00749e1890a2f824efc06301e231c24eec5bf00da1cdc23b8649098612f42888513117e15fc2f681cc92b3110c4ac49d781ae2d3406c488d911a3f4428e8fe2911b147c2908fcc8917175c245475b8dd21d6a37cc62d0c6a1be2245c4d5081a122a441c2f505fe3f121afc3ab06bd216e1e2888c8213042408589a090af175c2b9885b10ae107243ac88304311ae643a86b88eb70f0c3ad486d90da151231fc0490c7d0d7e1af86c7060d275600d845c8927124c0e649a58c16183c06e42db8e1a4c2433382db04d525462b286ab12a22c7a4cec4bd1a45266e26184bd0a0125ee38086ff07a24f7a4b7c5130a22259e2aa85270399258e1bc85ad12c3118c096c84d10a21f3c8b3812c835306a429d495d89c613bc06b495b897e11e24acc42f0e6210b24abc42f288210b24a8d20702061e3c2e98aff0b6614024a6c61901a62b0a0c4c52b0d5210840c4842492732b3402149358bbe2a0c499c3a3037524c617b8c68828f051c217492f808a10bc9038abd039924b62628d1c925315240e64925854e305a48dc6090b8d24660a5855302cd2456032819e92230cd41f58308810b097c04240bd803e038405e877892130014483c55b11ef144c47ac50f11e710c4903860b0bc21402478c2f521ca1474869453b873e14ea476c60b09c2073246ec58d0e3d1fee308863288df00544138cef08de34a42bf85e90c220b140e646318e1a1a9c9d185eb0d9d11462c48630827329dc5b240c385ca30f49904085847a114400a8cef08de04e402e84ed26ee030c04287fa91b3121469e48d5895611ba154c3eb07ee0aa2467c6ab0a22143c2d9854b039923360cf819707462f32465c2f704fe2f8a463c2cd04d60fb415448c5896e121422f486d90da2332163c0d5058e0372461cc1706520f640a548bf832e0f3c0ce4097812e0672452c55b0aba3f722e1c5c30a2117ce1ee85f2912b04f40f6488f80a60592446c60701721a649cb488186c209aa418c583085d20061f583f7055d1fee16780fa8fdb110c68e8ccd146a184425e8385039a126421047d58c16132a0cdc4b703351f161ed875e848b0bd4122478d8a4e1084214878c8f5b19fc8f086828f1b474c286474788ee000c2134363a306453c1b18cbf19991d062c081cc8e5b0e940e443e78c1a170211ccd030472166a0aec7ad0f1a1f1442d83e702b91c761b181c8873b0e7444047178e2e0732376c6c50e3d19ee0e683f90ac610c2312c3f701fd0f3e1e781ec8be7186c0f445df8f2e03922e5c5e90b4b13a40e6459b89be2292298d37f1e9113461cf83cd03910d968b39185116a0b9c27c86b70e5901be00d823d047e503410d83d300dd07e6574861f03f22ea2163c4e72869093e8e3855d0986143444485008383169c1bb8bcf09f2218c8a088b3045a09d20d3c35f06b20d9438c859b0382093c317862d0c32185c308876b034e13443268705058e1a1447c812b12190b1e10082c70a6200e448089170faa2432298c20111ea23ac3ea88dc858f00b402283fd058d1346016804507fa240c01c88df058f0fe407e41a7849e18b438c83590382185c32686110e0a0034305851306ca1dac30c859b008a001c1b1835f058e016402f84510be6196429881a7120626dc4df89b512fe26e44d986850d1e13d47f041a78c9a1c1410081a70446177c4be899513161a143ea42c78406080416381cb0c4a2a8470742c78402240c4cb86850e8d09462c684e30399093e0e0804506c61c7444781cc83c7430417b909a838319ec9118719008a001c100836306be0d641b2871d0e2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x437c18f89ac9a1333fc1bd90189a0f0114682c3e90b8d340e2d385ad203534061e98a1a99ff080c9704cfd8356053267cc46f282533d66668d1d19e714f42588bb099e315740818088919f1aac46785b90a2133be1e8876099db14ac8ee81fb084133a61bc82e699cf19ac9ec4c7d897e31f2671c2a1053a3d1a0d2c43f0349338614e853093bb13c406c473780da16fc39b8477173e27724b7c1032339149e00c84ff80ce07e223ac005084511069bf8f748857149c4b3896f0dde10aa21fc523088210820d2c1a5133a11d42d984c309fd0696214864923b2148c293842f087e06940e640898112054a578c74f21f917a608180808bc7178c2f4850c93cb068c4f24a858a2614343548ad693f7032402d47478d5627ec89e449389862bc466044298e8e15542a48493097a10a44b384208e8f348c2aa85490926259c2d9874688eb26742d9847487e301ac2d981cd08ee0fc454281050931277626289dc95d701ac57589d699bf18dc31e853519bb10fc21084e11a45336e2b08a36884b001421241898886062224cc9d701fe4a941f7927e892712642494cd7998219ac63f8cd708f12866335806d083e11e224ac66b093e125450c85ae99af12f42d94cd5a1ae1d3c8684cd18cd605cc24d899d0b3a187c23a800308522ea24adc06b12b513fe3c681cc859f039403482b301ae0b3c27f4ccf9a3a28d41fc4ccb8aa2073254ed2071539331e1bd9374998719547bc45b38b7216ca660c49f197b12540e64b95972a32ee1bd8377202d323e1bb8ada98ef007c1ca45a5885a10c42b185a497a34b344014b5985ea31da129c25304aa072255dd14b191d1fd613f87f517a111ae235835911ba10ba01ec27f090a00f43d9407f8b4e0ddc5ac83770b4e492c3738aba807b202c401879f107a45bc03f8413007a083265bccf525a51c76212944508450b4e169871c996741847fd907902423e82657d0ad0b4e4292444c8890b0e0732653cca70caa194c77f4ca7994e3b42655c6551df1329e3288ecc95530c6c554463989f2217c31c8c42904b1aec1db83451049328e010847f22924c640888277081a068449c80df0149327e99d830e993312148fc9260992f00446094c958c2a04fc0f44c938b0a2862396c3cd0e5931361f78c4c991f0e545da9260991712dc150919e990f3e8c7fe92871e713206150931514fa20121f3c599032a067c2f383e698ff471c23d849f039931f626381cc98eb11042a4842e82bf2ffc0af4c718b4e08dc405881d2595313e2db81cc989b0b646384c3d987a2fe60148bf8987b2ff478580231bf12ff6013802517f902565b98094984b11046e84c21965a50a40f34bff86c22ffa60bcc0b21d216b486c4c0b8b5216ac8704be9803e2fa25fec01f1c1d2fe601280211bf92fc600f8bdc97c700945ee4be186ea472a5efc2f5184a0c3a5eac65320a12d9e5b38818978f194c8524bc5a21a19448894bb38ca644025d7c6531f9d2d565aa8dba974b147c98c4b9b8ca23da25c9cc4d23e92c6618c8b1896e71fcc433916096db00943c2877f18d221a43db91ba96cf450498a4b4d801210c497e89d695f32d3457c8f44969b0a6c15090a68b6716cc0e64b4b8c3206aa57bd3dd02a52b06598826304c2072239ec32f02a50b161628d2282bb07d40ae424f8206093a054c34301510e461c8873c9273008449c4a4d95822bda3c7c78f1499277608289dc8eb7180c3ad49118b1a20c2476c353122102b608080ac81c718bc071478f82324d1a358c5150d611be6081878e844f186c113468987921a2231fc6f911d913a6274863e912b0f5444a46ed8b121bb23e5c1010f952d0600c9380967f182ca0449098d562422476c5e311d9172e2c385ca967b1c3435386cd07564e8a59bc7010c261bfa598c3030e8a3642448c101029912ae255828b1122353a02ac4ef00aa34da448c8910036109c95c8c5f0cba1a1a49cc15712712c8e002895896330c748554b178b060732588c2f51e752c260038b059612016a0c0c375030209d24d3c3050da125d6150820304022c124b6c47909d210b247ec37523591ade4b688fd021a25d2358c6b706fa1ac44d34b0f8a224ffa35bc6b706f927f62c08666928b267c34c897c91e338143298dfc871f0be41c746898c0e074a15bc93d056e124417f88f0856f25d44c489451366242c4fc89fd07260adc1e086dd0ed21a2249ec00d029624f44cb89a1120204744464b098406032c15645ef8406080416685ef04d52c1614d90569603184451b4af9853a3d92560ca5305ee2b0257bc20304022b3479d4ac184062b047be4aeb95d610b2577c22f13592bae2c084ef03992ba61cf83a3091d2b964be899f017224f256dc31924752b4e18d831d1f692b3e49f89b1017225fa3d5c10b11fd0ad63d582b4959b0a747984ac1853a3d32520ca411e952ade2708a378a9e07324a1c633095d239e51b8660816702cc4a188e7015e261a436c00d0296002c06a8203040229ac436832d1e7521b6059886d128604744d84941928223840578980865b0cb47024381839a16141c04ab58a3e148486747ab834e19821c0c0fb01f20b641c040e981d2020c3d589db13ee278c429841c946f069c51b4aad8c9a0804366830a954b07342c18666857b0af416488da88a7114c0e64aa38dee199a550c4c108592a7e4d8897f0d32) (ReplayFast.packedGroup 6 0x16ac7b68aa924761e7488c46f3816202e43f4800d00160c340178375000e1864a0e860b139618444d28153062248ec7b985a9282d19160228495839a1614a0f41fd8c1607f21f4c0450016192c31785c5238d0b7617a802e817319340068bac816302e405883e9086218542b188ce817302e4017837505ba02c405c802f06ee3cbc81c84b70de911f632a904c85bb02c405c802f04060b7423e87e906ee1254797447d808a02c42e382dd13d602e4017864d001a080c288851308fa3cbc80a849585360ab44c3447d801a001c00587270e4a27c44f78afd18be1914170899e85bb02e41ba802e830b192c005847d0c1210c2058c64b001611f423c80b1030a324c21841858c96002c4b640b9816202e4005864b08f2061421841fd808a193400685c5286e07320c2c00b0b0a125205cc0b90162246c51240b9801a002c186800703fa50744e280b1008a272c3ad8585030a184c0e6856b130202e43ae86f30eb2116416e89c28eb3080c6718f6e830b0c34006800b000e07f4a0e8203055a0612376c30d139600bc326800d04061d648df87210dae0c6c36e89d127ea273c37685108eb7080c156830d001a193428987e9024b260414e812483fb3084058813f086102c6186800d000e080c00581fd0162243c4d7856b0eb62714a0e8981058226c44e5940b024b0c3414d81249363011430785c68eb707f43ad49af801a2fec0a68afd0295243e05881fd001a06f40a6814b12362bf42b581850eb71bd4017820306ea0ddc81c90151e5e0a7425b89868deb00bc1ba82a986ee411a0c2c30d138a260416080b9024b3ca47b7834b1f0102c60fe830d008a0034003800b024a02c4a1181851a0a272a0f2c75b1359061618689c5001a002c0f28007283a06144c080b90b260aa448789ad023a1bd41a58f10921f003410189d8855327144c080b904063d4414e8f80830b164c18681e5008a080c1548a1f135a061437ac02f001a080c3a9878e830b05ac0c28922816304940f281fd121e25245658a1f001a19342c985130a2215fc017804504060dd41bb90391e5e405418c89b1127e116405889af11be13b437a4a1f8406287a565c9490b260794017800d04060dd41bb8f2f202a0c644ec8ace929300bc1ba802f06ee3e6a487c12503ca07f44878ad10862246c4f589490ad602e44c6491b808a246a487c12503fa0114682890e94ab29544c54a1f841648da487c12503ca0034101890f129204744db89d98ea60cda0f2c64d001a2b2c5968512824b07f44678b2d03ca0f541ec88890fd20c3400680070016508c4e489ad1302049414d88d6919f1fa40e3802f061a0034003800b1112272ca0e88cf134a16b42d58fd7191e3db24d2c9a50b523dec0df8fe6934b3dcc0df8fde919f0c340e389cb0fd200bc4678f9b15b63cba467c8cf1e4e323c7c948cf8b4e3e4456d8f2491131fa4017837506ee0b2c7cd87f71e5d1fa60e3802f061a080c9fa89cb0f570dd49b041fd8016192c0fe8b1b08611ade0178203143e3de47b4853f1e3116e68c5877e83fb192c005847d08f216e418f81fd08590c7e254842c805f00bc52992ed063d18ce00589a4867f1adc148826d0f82089e4e3810d133100be0178633067e089a017c30d005e18cc11380450c1217144c0831f080224a2113c6330fd20c3401789810c660c7c022864d001a10c430584010b8a073425494370f8900be0178431005e089c319831f19fe0114326800d0c162cfc2e2850f0f56265439189931112162436281cd09ca339a444c02f1316089c67f864d0dfa1b6c1bd90208f5718cc18f860b001a193402285c50a1e222420081cd286e16243e2402f8c660c7c67f80450c9a003400386090b8a13f40178cbb0f562cfc0fd8aa108020734a1b85830f8b001c3338b050bdd1eae319833f863e002c3258479067e10b2113c633063e33fc022864d001a001c005864b0c1a17144ec84fd005e32ec6848479044e1f1446786f305b9089e67f864d0c66011430685c5001a001c4ec84fd005e32ec684800b063e192c23c82270eda26241bd8f21016613b41c0809319261eac48e4d09808a18342e284fd167e309c0fd8aa1930a2624206898293b318cc022860d13b12226005864b09c622224ecc5c5001a193447a4633861a33fc18f863313b127d613f8671144d2766325800b08fa011432682030d96130c2178a53055a09444c68981227a1c9c3ae89948c670c7c005864b238e33fc186804504061b2c66d86328b8716ac4e544d98c9a0034005864b0b86144a18fccff061a193400684d91a0e0c7c377864d001a14442bf804504061d4c1fc86338276294c1568995131a1c9c4c0431f89b2341c18f8cff008a080c6818d1703f618cc5508d088c6733fc18f8d0309b2341c0228d1703f6276418689cb1a22343400382030c66336c0e68cbb0afe15444fa8337081a26dc32a823321ce20548104d179a22344e0228a9c9a231364683831f19fe193400682030c22144c68184c91a13294c156898c9a0f011430585c6863f011468483e90b8e0c7a26cc4d9038e341c684c1c7061a40646848c171395341e0228d0d085a10c42c08447039a336c32a817089b3341c26c45cb8b9610b226cc00d0c9a144c288857f008a0fa426c842c9a1b33fc18682030696401a18fc30d0c9a003410190971a12174c3a98fbf066e)) (q (ReplayFast.packedGroup 6 0x60c3f485591f163eec2d68fb083070c3407a861313a6020c055800d0016001c30a941d0d121f9c46887e510ba18440588981143627140c1868d139a0f4c4d683c90c12272c2fb802f06361d5c39089d10cee270c26784590975060e18680b1130203d4308861514360f4c4d683ed0c26274c006800b000e50741e48609139618b432580450b5e17dc04180ab005e080c376940b11a20c643f3868881eb0c340588981010601140c181cd031a13c427780f50bde19920c6c30d031a27140588981150e274c04180ab001a001c00589d701ae23840f08a5f027e0aac4aa9423139a00e43468238831b01140c181cd099a0c340588981150e274c3b2808301560034003800b18fa07ec27384e509c228542e389c111c227344e1941d139607dc16485d10c0e0a4c482829724be06342bc87a9139e49640d386890232051214bc64b040201c43d6429383ee15ec01d86291892166a0c1c30d016226042c285830b021f1418680b113022a1c0c185510c9a160c37f831f27fd060e18680b113020f4c2e48183143502c604180450406002c14880b10b9203740fd829309ae0cda149c0b101060a4400585c901ba249c0228b008307160c02281fb0406060c19883550ccd060e2c1804503f6154c092c4650ccd02c61488083061a011405889050b0a04940fa8615192a07341ee818283eb011400580dd124e18440e64125861a2bba058c30d135a0efc1488083005e0114326800d040205540fa83430162052c3b581e127be274c3b28551039a04940c185c70636088c4e589550bfa07f42af86ff28220a7414991bf11a620d41c4827d05a625c20fec0eb053a44cc2d6904481d70a7488f40b1861a26b40178045001a001c101800b0162047418c831d283a17cc30a89d301d6060c0e6854b03cb1a548614183861a274c1488083008a080c09285c71396502c160868f138a13944e641258016192c4ad84bf09da0362075c0830c961b2c3f440b1877e00bc1018201045e3e2c7ce8fb5052e02c4100820305ba3e72058c34303ea1dec13e8651196d020e186800d000e080c0058083024a060c59681e52846507405889ad023a0ab44c088d705420a6ca0340b183ca0c340928a1f1302080c19b80b1008a060c0fd89c10c2203ac003800b0c962adc23d84231386171427e8af9081a271a0f2c183024a03ac058802f008a080c4a4837503ca05ac18c84bd19b60ab49974183816203ac261818283cb00bc1ba81e4823f0034003800b023e508a0f3c64d0e261c020d5c68511f224320c1c00d010606ac09280eb01620c34022864d000e080c00584bd085e0ab428081cd04a245fc2878de50eba0cdc50186b70306508c4c0868514cd060e10182ad024a020c4a486f505422952092c083016200340fe80eb0162011430884bd199503ae10182ad010602c4022800d01d6060c3f4812503ce07f65a5814c83cf1844665418381620114326800d017224a4377412581d602c49c7830d0162020c0758125030600bc18c81e70c9a0034377888883cf003400382030016508c4d6833703ce184430c811f9392047ca0e41e7808a193466d89ed0df9060e0588d07061a25244c089cb05363c4478385ad1e35049605880eb0c2e132a075c1830162138c00384e1084613942738d07005e0c34326800d040604942e98753066e03ac3c789ad12fe07960f3816a836b194c37a41258fd2060c05884e3000e138421184e509ce341c18680eb06960492075c0b11a0e00bc1868375139a272c07589c28307020c05884e7000e138c02d84e50c5e080c10081eb07da0fbc52c40838162003404186190369020e2b58183010602c401780450c9a00340f2840102d6079c49d81fd286e02e425e81cc83fb00bc1b782cb02d6115c005864b07d207f423d89f5131a25ac2ff867d132616c443887910fee073a200c30d0406260414d82a1201d0796041802f061a080c7978f1f06ee10044c0418381060c34101856b030626040f28f1f08030a7479441e58ad60c340c189810162250414d84e70fd202e432241838c9a02c400680830ad6079432284e309c20d2c377853d09e605ac6838155005e0ddc1b781e71e5e263449d8985004e17440c1831918d90d2e0038423172a05ac017866f06ee079c7978983130a009c3c2840d16510796058816b005e02e430b888903ce046432a81e483cf0ddc14d8f2e83cb00bc49d8357132905ae017820326c1020e186802f06ea020c0588d07139605ac32284e709ca2734271800709c2108c4e181e501d7238410182ad1302250457c8759090a16b40758f5083cb05ac00681b583ce225409f892e810705ac017837501620c34022864d001a001c10181e509e650dc26c81cd167e139427184010846270c4e689c113022be420689c709fa27242b6808317f606d434789d2810700bc1ba830d016201140b5864d001a0794a1b81cd09c6270426c8b3f1386080c00384230802260457c840d138e13f44e4856d09ca273427388e1001650744a086050106122434f41e582d601141f48494836b05ac0178375061a2fec0f3889513a604640f2416b805e0dd4058830d008a080c005864b0c5a18443058619017227244e5816b12460d2c23d82ad1302110427a89c70a6612740da444184063384220434b861a00bc1ba80b10c16272c05c86170c2219343f486f30696) (q (ReplayFast.packedGroup 6 0x260c47f803b11b5060e5268a5305c2250209ec611008a080c19b86f70cc2139451b403f805e003400382030016080401f833704161bdc0b5813d035a0d54135942713f618840c141ad840600fc551833683070fac02fcd31100d00fe01f8611008a13040e6858300be4eb2028c203039601447234083835a072202fc611098200fc02f83eb008a07342c2862104020c1402281cd0afe1614340405f808a184426081cd0b0a001c02f803f04ce15fc0e48ae9008a184426081cd0b0a001c4fd802f001a201c0ae80450c961b2c2e0403f8c2200bc022800d000e002c1fa81d3007e13040e6858513f61884203403f8106069c0c1803f1226240c0e9890507da1844022864d0ebe130448b81cd0dba15fc485866706b6240436882e10d6a43c201fc1a7007e199a041c1a707da193457340518406072c3a48e0e807f074c0d383f507da00fc1488611008a19341ad866100a22efc0e686ff0ad215fc368874b0106079c0e581b502ae0a747e141e7808a0fd40d3864d0da21d2c0e9833d137626b44cb89bf136626f41c586b50e46176445141b5844e06d44cb89ab13520c6418d87231fe506d61708a988107089c04182030e720ddc0ab8fba8107080c9d38fac807f00fc04192ed0c2201142e0815d8a920fe2041c0d3005e00340da8806807f00fc0228203010605744bf818311fe0fe42608cdb0b0604ac4c889950dba3ee40ab8e52830701140c14083808a020c0c1c58507f1020e01f8611000e27ec310892703ea1fec04140b184fe4b02041c57f008a001c101864b0d9615244a185c11542263402eccaf214500fe01f802d016202ac308802f02d2001c04189811306017447f89fb0af607d449d85830afe26444c4835119de26546c487e323de21043858521087101760558611005e05a402280070b0a07340fa84e509c2139c0ed818f02fa263c02e88db06fe263448e85d506c20ce41c486c88107001c065805b2892017201fc4c102ba1844022864b039a16140c186cb0a92020c2e081b5130623fc4bf81cb007e00ec4a788db05b247ec0e9c3ed07ea0dfa0dac0d30b99060e0228611039a160c0ae80b10c9a1bfc613897b1301057610183370dee4efc0ae816b87960dfc1fa942682bb0574101820b066e1bdc09e8afd0c2201140e685690afe152c0b587c504060cdc36b8983132223fc46d835109ba00ec21d416b815600bc0b48045001a002c06580c901fe260c4ca893b1312201c0ca8071012636242e0898515421f8422b84d50bae214c246415d84060cdc37b813d0dae2bf4055802f02d2003400389fb00be016c403887f09ce16744c888ff132a24ec2bb83511b1222b4384413d8c2201142c280f5a76e0732058c367010718440178045001a001c101864b0d960fe4260854919b617042c28337100e034c06489fb130623fc4bf88db0076072a02cc361118100e64a289aa805f00bc0da8038805f00e4017837502d5014600584e513b900e605884310162020c022864d007201443828c270c2e2efc1ee892703ce0732028c30d007226b407a80b11392020c006812b13a61ba402884c70c3202e43f481531455014618680b1139200e44d6812b13a61ba4301876500b2014404180ab008a09444e0856d027a31f40e68d0702ba133427384e509c2272c4c088e1139a270c14b81f70592174492f413d861a26b407a80b1005e0114326800d040616442c4814f0a1e1e3c7f98fe50b8a170a095c6170eb901661da83c3177e274a028c30d0072273c0288905016227244d686e3068a15bc041802f008a003402c815301a603244c088e103ee04ac0ae82bb01da31f409e899882bb02c4186864d001a341c37787e903fa272a09ec58b05dd04ae101820120b60a7484640ed8ed20bdc178870680b30c3405889c9007226b437180f50775014618680b1139226b437180f5001a080c0aa814f074d00e607a830d01622724041802f001a001c101800b0402014406980c907aa060c4c088e1177e04f415d89d328461d941e380ed066611940d3835312aa01644e78a49133200e41a482f11c8503b618680b11392001c005800d00a2060c09e94230ae2020c069898107aa2efc4e983c70c06032447082bb0c3203d405580450c9a1b5c89e82511382137401d80ed0f5205748f6886b0eae151427985970b8a272a028c0f5061a02c44e4808301560114326800d000e002ca0e860500a22efc4e983c90d121f9c468811f0dae44f48df81a7284e05342c88c7d0dde194c3f4411f801a080c654833680a30c3405889c9001a002c003941d0c0a03d404180ab04060ed41f583ed07ae0f4c0e9898101aa49643f388d1023e0cdc0a68051025606362c785910ccd04ae041804507f1047e4e98765139218140f880450c9a080436b913d237e1a3c4e6865b270e2554183874b057226641cb93fa81eb0c340588083005e01143268203023203d418c89ad066e060c08f812b227a16441fc418384060cdc32685f307aa1bf40d383308257002c68080dc81eb03d4976808281eb0c3405889c901060114326800d000e002c3f486ef0a26171c4d88633283a286c09583d3135902c6017830d008a193400680070016192c058898101ea18b430886090c2a16bca0e8a1b07da0f4c4d681830232047418c890528761fa20c1c30d01ea18244e5862d0c96011400585af0406) (ReplayFast.packedGroup 6 0xa3a057c64b008a03d42c8842f0c22073427284e10d0609dc0fe800d005e00ec09f800b03ea067c2c984e7099a069c258807102ce00b405788e311d223bc472857301de05c414884b2815f07dc0578c2701d20b2410940e993ee28444ed894b13c61d943038856815f03a4077894b015e263a0fac04501ea16442178611039a139c27084e5099a00ec09f80070e620464017820304020e8c0c3837f0b9a0ed41f783d10aba1994440802d169206ec03880ef13ee28444ed8a091296263c47785730b9e1d942fe81f114c900fe01f81f50746081a077c2bd0d42224c10b885901de238c474841d11c9081e01d802f001a002c0ec860b032d07f627084e501ea192c33f86c527b107d601d802f001a076401f815307960dfa0b5c6b102d626820b1c355275503d607a803b0aa2058c21741ad8f92067a07ac03b02c6011401781ad03b203d20d6c163008a06b40e981f4835b058c02281ad03eb00fc07a41ad82c601140d6861101e9072e1f783f706fd06d61b883ef06fd06b601d864d001a054c89e881082c700ec01780450c9a00340fd84e302c607bc0e686fd03b2287401f4163807600bc02281fb0b1e22440eb800d157a1934101816306a644f4199418f873e0dfa0b1c04503f6003401d8abd005e163c3e5889103ae063c326816303a64d3c408418f8c9a080c61391370dfa0cca0b1c5870c9a1b4401d802f008a07ec2c7889103ae003455e83110f962efc37e891f07ea1d2c02cc05902c605ae358837d0d6627e20b1c64d0dfa1b440b280b902c61b6c4c54165844e24120b1c20304da058c84e829b1eb5058e1008377185e424205cd0f106ee44d202cc9a3133226844be8a47135626a435883b90bb20e4201dc0450c9a080c01d81fb00b20cdc0b5803f04a244f202cc045007607ec32680590e0a1c0430b825080b300ec02281fb02c60164316858d0eba280a02cc163035a00ec271804503f6002c0f781cd1406182c30c80b9007e069c2e680590a8223e453a816500a603542204059808a00ec27181ef03f6058c5018659039a00fc30c860b0b9a01640d6818f137226fc4bf868f104e29aa0c7c03f0c32182c2e680b904061ba44ca8a0f04463eec7d98fb5098613242d38ce282c706b401d804503f6058c128861907760f8c47c4163808a00ec0fd81630c5a2a720b1c18f00b200ec271804503f6080c0e6861902c606ac1148fb882c7011401d84e3039a00fc0e98162831f06b401d84e3008a002c0c781cb039a182c30c80b9007e07d44db85cd127e074c029897f01aa237c0da80af09ea3de20e5c4550075063e02c81ad0076138c02281fb005e072c48181f5039a161c25489b303fa23e42cc89bf021226b40c789b702fe042c490418f8e4e13d48964109805e19340c7817d12f204220fec20304023ee47d482491c3907d6022803b03f618640f3c1ab0775072e01d84e3008a163c0b281cd03a600fa02cc03b09c601140fd805912a6197c0f38a030776072c0e68619007e06ac0e9805702c9072e022803b03f601644a9865f03ce280c1dd89bf035a26ec316858f0396240c47c81ed0192034c46f897f057619744dc868f09be227a0f3c4e3008a185c0f781cb0ebd016601d804503f6016430c8d1280b306b4022803b03f600bc006800b03ce182c30b803f032e0e8c1bf83ef00b20eec50186e90cbe25a202cc1ab00b229a20f3c1ad0076138c02281fb04a207342c788f90776280c371875f12ca072e101820107da0fbc0f341ad807601140fd864d0396281c30b82510359079e22a826a8397011401d81fb136a080c3a681cb03ce257c0fa8a0304a2196430c803f140217344c582230d1e3ed418e909a83eb011401d81fb03ce257c0e5864d0e9a1c144da84e30406002c0fe81f50b1e073401f861903a617344a3888f131623ac06a8223015e3d3a0fec9ff005e00340058201033a25e414c89a307420e944bb8a05040e1c8484941e78396011401d81fb0e9a079c32f8a0303ea163c02b8b9c83eb27fc326874d0e0a26d410181f513921c9c87a90cb06323fca0fac9ff0bfa19343a68705136a0f0c0178169040605f40d585cd128e3ee40e7898b053a13aa0f3c4e3005e01140068203001608040ce8299032e074c1fb861904d611540e641cb808a00ec0fd874d09c6182c12881cd1406163c2c3890d13e6072c085892a839719343a68705005e061c0bf89c90356251c1ab8fc6836b49ec4d941718916103421e40eb82e2437c0758574835b1c043ae4183840628ac7dc413d84fe4a3a01dc03b085d00fe017800d0016182c30c819e80770114308803b154a21f401dd449027a00fc0038611005e011400682030016080401d81cd09ca1384273805b118e0ad433080a3034e47ac1f783f703da0dfc028cd31033d00ee2bf85830c7a00fc0038611040200ec9d5805b161201441e781ed07d60c14247884701070cfc3e08989021a25f2028c6110a9e160c01d93ab0eba0114003803f0c7a016c1c08267161215fc09e87310c9a0034100805101060fac18286d103062e144238511056d060e2bf848e810700bc00680070016072419c83a3032e029c2a4863e80a300bc006800b032a0f7c041403b8a9e15fc2b4863d027a00fc00387310c220fb41fe913703a60d6c0f6875f04d203f40f38051007615fc2c1864d0da2060c2a4893c8077)))) (q (q (ReplayFast.packedGroup 6 0x512003c03b0406080400381a7007200fc0e58d2904d500fe07a8007030a1964022858d039a00e401d802f001a080c00584310ffa158c30a86090c260cdc2e6819702da03741d1837f07de03f4059886d1e2a24dc4a9811d11f500e6006802f001600fc0cf803b008a00e403a81cc807300e4003403f808a001c0b88609162d00e601d858d0859001e01780450406001c01f83d500720cc41aa805303ba07344fe817080a7080c19b864d1702136c37e4039800e00fc1ea802f03b219340a48dcb008a00bc00381d9039a00fc0a481d5062200e42cc8a7b123e15ac0e983531516016201fc007005e0114006803f03b2332c0a7403f80a6001c01f802f02fe05c42ce848e80a70114003803f0c1e073401c8cc5155900fe0038039005e0114326800d00160804029830b0d9a00fc0e68587010625e40ce4083a71a288a01fc02f03be063c01f4053800e00e4022864d001a1b3c029862d0c3618542898a03007e14d40844053800e020c1ec8045039a014c32680918dfe4f7c38040838c9a001c0228083012207340298451091d0246017864d0c3618540ee8b37140603aa041c007005e05f401f8007005e05f401c864d0d9e00ec022800b039a014c37f845109b603640418201075a024416a40538076014c2184007807200ec01780450c9a00340058007032e067c2e681d307460374511837f0d9e0f441e586ff0296024c07581cd00a6079a049c03b00160374101818314a607d40fe831b15ca25d415081e2800f00e401d802f008a1934005864b040205c4304859d01460734366830b0172123c0c380070aa615342e08479013a020c1e98124810708041858082800f0804326803902e21674366830b000e01140518609039a02e4247803b0406002c32583370416199c2a5887f02c6170406e805b08f2024c07d40b9807205c42ce80450c120734077800d029619343668201061605ac01d802f0016192c247818702ca02e42a585c108f2027454380828173080418580b9023e1954101818c81df080432686cd061605ac10186ff01de059409f90c9031b0ddc84e413f8caa02e208fc20121e63fc409f909081df0804185802f030e123a057c2f5160d028e304874080a700ec326800d0afe2c3a01fc00d005e002c0cf861502e100e601f80390ec2186c30680a2807f00ec022803f02e218549fe81cc807f00e401f804500a60734022800b001a00bc039819507621d2c057858101e903a6796877e815f1abc01d802f02d2193400680070406002c37e811f02a6280c05781ab1fe63f1c7dc8377139e24144e489ad283a271430e8601062e22b40e74053808a002c006802f007201cc0ca83b10e96028c01f864d0c5a18242dd86fd036a047c0a98a0311921b44a238c5324f614cc547805301d244dc07540a3805e00340058197033e0ec41bf4039807e011405180ef031a07340fd803883fb060c518831d11ad06d6017864d0406224437e8337036907ee017800d001618341e8819e80730fbc1f683eb005e19340068203001600e41e5819f0c1222445494039807600bc326800d0406002c100876b166e06d4304819f0e5a0c1406e80eb0306294c0fa831b063a3e747da82f5007107d601d800b01ba08044cb8a9f159e2c420c1c99513221b744bf413f863a0bd44cb40eb827e00ec10182010b42060c01c80eb1442427a0dac64d166e1dac09f81ab1406060a0c6ccc5008a0fac3a583ed007e193410089a681df03bc0b8c03b086103be022802f03be0fac3a583ed007e19341008627134d028e02283eb0e9600fc01780a303be02bc0e640a3808a0fac3a5803f005e003400580a3015e07340778171032a067c9fb85bb11aa14ca0b8c3ed01de49ec02283eb0e9602bc017800d00160f2c0a985590c1214cc0cb88d527ed03be02283eb0e96193453040af8c9a162c53040a387de0fb40228203040209ac051818d0399028e1f6862d02cd00fe02280f50b1a073401d803f00eb1854218403f814603d432f8659034e00ec017800d001600fc1bf81c9032a4fdc50d8287015e0b7a01fc0f501de01142c681cd027e00fc362840f0cb200ec10183ef02e201d407482ad016605b47a586550b4101d60c2804501ea16340e68659007600bc07e80ff015e01d20c2c44f01e905c6017800d00160f441f3413f8076061207ac03b085903be386803e81d300ec017800b03ba035a057c64b0126024434140a3807e00bc022800d00160ec41d28195033a183c38b403f84020d7c0178045001a002c3a583b1074a06540ce860f039a16442c4848e8077011407a803f0146081c077803b0c9613942708682807700fc0578007014603a410380450cf20ebc3a5803b039a139c02d88e6807703d401d800d0406160c387871a81df20c40e640e98cfe028c103803f015e03d40d3803b005e011400681cd0b0622440a78713123d028e051803f015e001c02280e90c2203d42c181cd09ce016c2728a76814700fc0578007008a03a430880f50b060734273805b09c2139400581bb11ce028a074c42f007f03d402281fb007e0942057c0f50b2200ec0178045001a001c005864b085e184409f81cd09ca138427380af0142065433f8683074a06d2057c04501ea16442178611039a1384272864b015e0eb434140af81ea01142c8842f0c22073427084e50c96080434180af117a) (q (ReplayFast.packedGroup 6 0x3c8c645902882fb1e247c785dd261607a45ae82d510a9042607a80b9057604240be42d38a3a0702084c045020e13cc3c4810910760b4c8258f9712e60ddc42a8773004a008475a8f2b039e38ba169c04505a60624225873b0e1a14f42b0927709960734216874308661efc92442d385a6042216ac1270252492a169c5dd26161d840c486a708961cec386853d24ee1bfc0e683110c621d0c17586412491042608390231f1a169c42a8025004204243fa82cf90a24ec20bec0b9057613cc07a80450f12071ca089005286605f478e8c8b1ffd05f68029433061a3fdc68c8d150156177498581e90ec23ffc5ae8c37038236243a8851b0a2e146492c90010f2a1a9c240817c85970a948bc42bb857639fa164c01f10a90b0600f82aa857b0bdc5f442bb81ea0aec810882f20990aee05c80450ca2407403f90468573169c2a080210f690ade81086512039082e242827718010746802940304ca30dc258813b086102e60e880b901ea3ff480d9041057e0bac17b903d0d4e1c34318927719b6379205cc20b01ea074405c8f8f205e156c4139017172a389c15ac0210555082e07a81d10172011415a82b705721aac2ad915f085e209c2588433041600844178e32857320bc7cd42b78d563e342ad915f085e209c25884331c4a008410542b5a00a3e247fb943316f2097c15580211c410ab61bb82ab8d7a4a8c8d640b98abe02e2136c011001d09ae3f9881d1921074613580f51cfe09b482681d12092408414cc2f7057d0a5e12f8a9483a3413435486f91f3240841bb81d106222e3c35e829100422e9c71841d195ba09040e88e3085270c740128c68850f2dc4678426d9cfe03d41368651050e4074823904306ee0bdc5c78bb50eed0a1e5598311047e090412e871f203a0c7437586e70dc23e542ae877d177a316a136c6a90df219448238f95203a0ddc18e86bd171e00841488ba71c5909ae81f82698ca240ea132c84f08c508e60e6844700e903d6022935701ea099411c90150426404422185a704cf310c6dd426581ea40240229357047240541328b0b2021099680a85a704063e2c39d853d069e1ed46218021089e388a11cc0f5201a4d5c07a8ff50d56405437c855b1f16209c711802101fa4044803821786ee1eba07ec55b0e7503d607e9357042e194c07a8ffe8453008c57640f5808a28a423782130452408c7cd8e3301ea412a114c5a71c5a410c1248b54844f09fc234421781fa4d5c32981352075084e2378443012105c614e840481fb03f40b842038e1a1a9c10941499a5233cc41340fd82924d5c8c382170ca6080c2b28827208638b480e824901f9085e35391910e1a084c329901d14ae3e52109ca9b0aca44f2103c79b244105f6a198461109a461489f8f2c82934d5c0a490271ff2405c35586f90ab63e3c4138319267a389a0a4d357230e05f40a486ab0df2156c39d820684171e148d7883f0b264a12103c6530407410c80e880d1f2905f60be86ab0ab61bbc8af4007800e141a100c007059d07f60038c1283f7001c49a41f5800e177a066c0070199079e0038c0883c7001c93441df800e451a0ecc00724c5074e003838c839f001c8ad41b9800e2ac20dac007037106ae0039228834f001c597404f800e013a072c00701c906360038d388313001c41b4187800e4692007c007001d0616003864e830708ac119877682ff45341148c6882fb194c81d41718ca640a20b6c00312b105ae003864f1646110c33686a3087e10ac2104165888614ac0c48d1d167e10820b1c02310a905762378e308213001c08441498266406a04ec55d013904fe01191b880eb01d421741099c4a3c848ad8eb280b715742e9810311e9016682286532025011602c805b04b2016402d806f008903ae175921e808b4094022903500b60164946831101d64062022c059008a016c06cd28d14f20cac06c405b9ff60424022813f206a01640428e2900b633343c4853d1f220bfc8b0851f287a217a09fc10900b2011409cc70d0d4e3334092927714f2158412d811d070a2cf2092cd1d199a1844221914f0cce139438b8385023f129c21041099ff601140849024823b282c0e48b03048104260848243023a40d402d80fd20310476084805b00b21e24386825f0e763e4493b8e2919b600843a191710f0a1454594410980b6016411f83110906406207ec51b05ee2cac51740f585ee020a048c6a70e1a0b6c33383ed06aa0242062c01304ca34a4250925d0cea03146d540ef8a3a4952075d38b00b503665988ac103921a9498340c388962b6205cc6ab02062c7c19789e70e0a183495d40b3967a0c149d1409d8d52040c47a866880eb0574216405ba032016c7fd8075204a024e00d895880eb001c02d8ffb2062024c7c892e3201612e412c928d24a61174714831107a6242419a835306b208643318ab10d5240d417c807481271be4355804480b740c402d855b008b011481b405ba062209c714805b05ee33348128045206e25447c88083201610bc21981388107092418c877680eb1484061405ba06a40cc39d8651206d0166971900a80a71aac48340458ca240ca01fc00724b500ee0038c9680730db402d402f8b16161c02d400d8aba040c2864007800e00ec911400b86ee2c1a003c03b086201140038585039a158c003800d005e01142c281cd0c2a002c304819f03a6) (ReplayFast.packedGroup 6 0x3062ae92070efa3334081822c816b2a14265403d807a115c0608085016a03b40978fab1e120ab4395801f04be3832097c12f1e820ab4395802104be37ea097c37508ae4a1c9a1940e81db3084076812f105e3c6a097c12f052a007c70f8827089e097c56e8ba70ab6199c1ac929e852b0dd48a18fec825f0dd42d682670e56322c12f8e1881db0c34076812e84df04d417e412f905e04bc0108e0b042f113c12f8add174e1994333835903e72004311412f86ea1f0c3c08f85103a487407e8f8681db0dd40128781037e1de447e881d02f61ef4148829f052a48740f9823d04820c449dd82e3025e14f42b882ed085e03b432f8b60816b00f422b80c1010a0dd405a8f3120ba105c7ce40b586ea085c61e88271a52156c258826f1f763c2c7dc85ad0f4e099405a86e7181909be0128f511e9e4d8c579421786ea46ac3e682171f763c2c2d6826f02f1085e3e1821726860f0407e8f4c842f43140988f4a818300f410b8315020a014c22b82fd020a014c1c983a1078603041e8c02525bd0f0e3288fa881831e143c091ab055a214440591c31e8241dc5c89315096e0a84462859306ce030476181bd12290e4e1c98fa5004a3cea1c9c2ad211d0c56798905d1f3a350469f8377004a46b43c091430d7a0a7c14a880b103a0c5418e827305ce0e4c32b8828842f00f410b83c3020a014c1d08bdd07a2194470e801f1e310f4601280211c110f3e38f9227256d0f2e18e80b0878f387c15e8ff0878704140298bdd07860f1a1e4d1751c250f1e1d08f151c32099c7f643c3820a014c012802107770e8470243a5820a0e9210bc03d042e04141dd882711ee30f435583c08777156c1dd83c1004a22aa1e0c3bb07620efe32890ca877719447dc43b186ee450c35e831d1e9d085e01e81050762209c47b8c3d0d52431410b90c08763156c7da90c51e962dd486143afa3e21af4242831d1da10e962da93ee807b00f41b5c55d240e1df4081855d08ae3334116c4cb0faa2a1201ec03d1e663e7c83581311fee04140298d7120d100f622b803d010a0bec1b583a51ebe08b41d6931f074108b61bd85ad0f0a22e48d7822d23590e9625b82a126860dce3d38fc886d73d647e1813121dd0bee7a18fad214204c61bd8416807b04140988053007a0eb41d083ae807b4f5c1d08105007a069c9e582a10ca20e5476f403d983a0bec1a193cb054200f46de42fb8ca24f2c87a8fc721aa12dc1508c3f247a450c8d88c67110e470c1b9836b0e4e328c34d80bf05f61a2a098c10500a604c41d283ac875f3d0c0128fac875b0eb46ff80251c210eb600f80211e1904c609883a5a1360e862d18add24562e9a17ecccd1a3a155464d924d099613946768362826343b472e813105fa04140d34131a1a204c417ed09b05872aec76d41318ef21ef4082839f1f86426c6c78ab323e20584240815719460bf417f82fb21d61aa447b853d0276155463d8131039a0c441e086e70d4630141618ab8873f0194082862b035e16d445f43978982348a1c8ce7b039e3bd21c6d1a301b90e2610093fe87030d0c868437d956a147487243718a3a438a11cc555047107ee0c381f50bda07ea100c1d504010db617a822886bf34a4258835e8687194486a422586861e043f9822486bf438c76c829d090a09fc321435786ea0d563c088fd103a46821a8c7c305ee060a1a5c2f714250d2601192f082ff05fc1a2c23304564cda112c395044a49821a1c23104562f443d9433f837a4caa19ec6550ca643b219dc1931a510ce637c8e1086673f7409a8fca81ef194c7e14011802234a441386750c2203da198c01912b10cae5a98515084e11fc40a431f8ca63dba18dc44318890c1e3298eec859f1e14167417f85ea05fa177c4851bad03d608080f485bf09fc96b42d5964222c2160c6531e510aeea0c837526f907ae1f681ea856b3b7c0c48edc84d3008c0138e00848b194c32a910a83a30bdc114417d8a9214920aec55715ae142a07ac015001d02e62d38dba810b01140e8817d02ba02e407a80850489099e1bb82c0810b021409a8ccd1a3a04e429e84b104d20aec17b8cf51f362e9471942459f1a408c04281351c4a340c16d901a83a303d405c815d02fa3e247fb81351ffa021409c8e21200209145d2417d82ba4acc07a415d817203d4022817d03a2400c810904d1f3205745a182d51c6105768108f99209a0ddc15a904922d6207461f815c83a305f40e8804501ea02e41338085199a33d429e8f9b248e38ca133ccf5204507460be81d10172099c07a42b582ca11bc1344267810a333422189591a3a0064308826704d2059463a836309ca259c08f81cc84d341047c9866f056a38aa133d01b1f1a38947598165187e09fc37d901e83a302e407a8ff7200a50cc7c4808526da38820bec045017205f482681d105be02e20e8ccf5207d05f607a8045017209a40e8826719ea05f482541d184d2011405c81d119ea408c17a8ccd0886049468e8a8f0a7a090c2588eb904fe082465c87f283a309a427981c7061a0114802941128660742134c0b904d20b7e2ae8ccc85bb0bfc98c42d5888a0b5419d42db8042215216accf308590aee5d8904a84cf13cc02280b928224004221826682fb33348d384430a7a32fc6c68094821309fc10840b98172042480b8045057613cc07a81c7282640bc1868b9502fa))) (q (ReplayFast.packedGroup 6 0x2e3c1888241256a0f644b783c284d70c7c02a84f3079611a40048103078e29c417a837904d631ac3358e19000e0ffc09b84930a1211ea234c1e703fa11a42288ead0aba02744138efd057a37d2234cfed208e3c0404e837504fe0d2c89843cb863e01541e5846580121136559866b19ae130c1ff444185ea0de45b382e6878f040c004866b000e0ffc09b842f09861aa466b844d078d0f2e02981e703fa003c1e584410ca211947cc8eb7164e1df4421843308e60f8a232c37905422e3c1888241180a4ad413f83d912de3aba220c6511fa640b4773809d1872443a1e5c6511fe64134782809d04fe206c89a431f80aa0c7c1e58f3b0cd604dc35593b887af014c9dc43cb863e01541eb8f651f020f2c5888a5d0cd620fc0038137085e1aa42198b651ef90f2e02981fd1efe0f2c74e43d780aa0c7c22080090cd604dc1ff8ab30a12130c1eb444180a6079c0fe844108ab1944750845184fe301418892c088833a8c7c38f2f04fe0c745e9431f80aa0c7c5f18c1b088204147ff83790cd62c4c09b86ab211911060298b75211905ee01281bf06f24a1c589817b0b26068c3388ec0887f0bd41bc8b0688730094106c3790f02083218fc025063e04145f1908f200a10761ba9142863f014c0f381fd063e423c849841d20090c7e18f9133208e103e1ba8b12863f00943288abb1e09015601e8055081e04140818085259e4ce418f92e7004a1dfc8b38aa708570de46cb431f863e3d1a207c03d00aa014c9a9420d85ea09aa02ac03d00aa04140818085041a41ec8308fa106ea2edc79b420d80aa05740828085007a4c5c9f140eda42e08f202ac03d00aa014c07691d100a600f421c842f0862481c21987d50a1a145421e8415107e083432888431dd908363fa8ef081db00f4076907b20c23cdc60d9080836b0ddc8a140ed80a600f49f180ed004a10aa076c0530f022074076911f181e4482076c65115763bc202ac0ed020606d4042803d09e601546ba93171f4101560da80ed010a00f421f842f086212c40ae8009081e015498b8f5480ab10cc012843d0f4a1e0496482910fe611fc11e824300aa1fc4106443f807a14f42ad843e81db06d4042803d088203b421cc55d08711106029803d087e14f447b8431240e1aa43ea850d0a2a10ac207843f0a7a10bc219802524861e0441f8415219a307c87d440fa0f6418483f8375081e3cda21fc42b004a4eec3c0831110160904148843f1116438221fc31d223e44941bc9314887b43e421dc65121f910e645286511fb110ae7b784238ca23dc20a2cbff028910761ba840f863a3202206c6511c850dae1b58e6c880f2264694440581f60ff416c927b10550fd617c905885830b0478f43ef8aba209a1b5c6511cd108d6328910c827f06fc1bc85ad181904c6219813e807b101c01e8b1d026208d4355805b007a03dc01e8653026208d401e84f3057629c4029423586d61014098c235007a103432980270f02202c87781312352407408283f4846b00f41f780270f021fe418c8ebd05d608d2206c40d007a194c200c655191e44ca11ac02704690fbe20080fd07dd1006200840d867a00f2200c40107de00f40ac809d007a1fdc1cc43ef87de101e22b815d826a05721f7c36b07de10161cc803c88032c7401e41eb83d6059a1ccc65507310fd63c2883f026a1aac2ad87530a1e164c28a85e1235e12c450b92af0866111c20a81cd0b762e521f7c03d07ea195401483ee87eb0c6419e43ef8ca643b4897893121190fa67a880251f750f9e2c78cfc87bf16b45798379109a459c45a878a85f73ea43ba82be850f424c60f913481831e1441f842f086210cc2588415235e145431d409b903a202c1bb827305ce09dc04d403d88ae00f4060820b818a0a1a060c2fb0416115c0608fac85f7046410583df1e860bec803810521361d4c2c9819a87bf3514105c03d018a115c105828795664a3422e8909073e0a1c3be439fa51a096411e83d30b460aba105c03d04160e7c22b80c101263eba1cfc03d07be03141cf43df84160f7c4a88fbb1e160ddc8a18fb487bf082c3c2883f07be2c9c3be8433096246bc2c983e3968e00321efcfbb1e163ee41bb86bd22862b4a1cfc36b1879082e01e80c517f2082c3bf91ab22ce45041cf8135121242b41bb8a96873f024c8568b190d79082e01e80c517f21e041cf820b12120f7c9bd8f1e87bf1dfc3e7878510a2115c1ef940b26864d848a143df97c22e4480743b1802e06d2062cac701890e7e01e8105018a014c105c119187a0ec418e86bd1ea2046461e86bd1caa082c00b8ed3073e038492b89388763432c1d890c284171af46348e5505d6353c10f820b1da5031600980c5001d0df6205837c859b0b34626424f849e1df2109c13904250f76291896687af19ac63f43c18c12203a0bec6a902f906de0f881b6874b393c3288e5284731aa41d288f70a9208e21d0c2f7063a32c45f78bed102e1b6439086b8873f42847dd8e55248e432a0aec55b0d5605721c9c6511f0d0d8e9e490ee82bb457c90380fd0faa05742654315820a014c55986a9079e49dc14b8105001e0c542aa85bb15090c560e6839f00390bf62ae80ed81da10c2171cc1515e505ae5cd8f6482cb05940b58362853f42ac14ac651214d08b69168e68825f2bcc3d3884d0522459c5c940eda40e08b201ec36b0079) (q (ReplayFast.packedGroup 6 0x5f4081855d000e031451a809d240e2c9c57f85b319fa003492783bd0439016602c805b034a0b0402d805901ee3d2c78a8c4b1eb103de02d80591a96016407b890900b6001c062813718ba23c209bc6531e1503de02c805b1482016402d828280b300f409b805880b7001c0bd839e80b301640c280f703ce1aac02d81a526b23e520f3c0f7030a016401e81e702fa4d5a0f3c1a526d505f62df806d173e093a07bc18500b205f4355805b03ce03dc7d641e78d56016c00382bb1f6a10740628bfc82fb06140be81e7213e43d4013829b0725079e0c2817d0caa4f920bec20d03ce00f400381030aba0274218842f001e4dec219847302f908360c28059149e0e9c5548cf683cf061402c81e70d56016c105cbaf1f5d079e1c081e722262eac85541e795520a520c2c17b007a001c1cf809d08b9016602c86ab016a00f20bdc90908ba001a02cc119034a06140bd8059030a05ec0f381fd9b9e43b20f3c02503ce32d491841e7883a430a0bdc119030a06949ab8025081e195484d817b2141069601e85bf0e6e04140d288790bc6266c28641a5807a01b408287370b7e15242aa88bf0be232f20c2c119073e001a0aec21d17861c54184403d807a001c105815d26a5001e003813704de001a09bc429034a10bc21884c3056102d63358184815f12f4911405595763b5a003c0071212015499f8055000e00f405780b521b602747e140b5816a02bc02a8007121202748bb40af80aa001c484813720ca0cf40028003007a436c87780250232426c057901d06f62aec94392a11db505ee1508392826f001c05a80550ca600140018119121200f409b80af27ad04de4848137004a0f0a09bc00320464c6c2588bdb07fd02d6003803d00aa24249f04055800e00f402a80b51ede04dc04e8f14826f02d402a800712122904003890900aa02d408c8005000600f47b7817b1efe04647c08f2906f2487440e8c3f077502d602a8007121200f405a907b211a04dc04e8fa4826f2dd484740b580aa001c00280b503ce04dc484809d273904de0038055016a000c00281e703fa02747da820d015f16fc39b81370c920ffc8e384c3015d08360028f95041a007c70c803b08a23ab20fec09d1fd9079e01e82fd1fb102d63fb8055016a001c0f38005004a242489990c30872411409b86a9225e1e0460f41e796ea001c0028003016a046402a90c503ce05ec82341e7863a4eec149853d05ee23dc3549130816b001c4848055007a447c5ba912080ab015400380030899015602a8007121200f42114055800e01540f380b50ca2242404e8fa883cf242401281b50a8d02d6484803d273d015632980070006113402a409d800a000c2ae805b240e2c9c3be86490986093c2df83e70b65015604e80071212001401e86511fba229402d92070efa015405a417d907a0f8a04ec0071212009404e8651036a432a057c8bf0be214040e685490a190276003809d183602ba0bdc315026f1cdc2df88f7026e14442aa84670b9502be328802512120a8420e8781072a41341438f050b7e19ac0be846c813b001c01281b5121200f4328912480ab140c21892070fa9001e02a826b000e027484d86550cd60efc876409d800e09ac02a86530cd619441df909e800f09ac02a8007013a423c82b80af1f4a040c0299388815f323c79d409d93d24c94329809d020a040c7fa8f9d078e05ea04ec0532779001e1358055013a079c08180af1e962c4478a80831c0a19ac0038826815f040c08284f303fa02bc01382d1087e29c2168c105196a0bd43358083000e209c71640afa01e02bc7da41fda18a0b447f641e783ce3d2c0298b1c83cf0f2c5d581fd03ce403a0fec1fd193a3b321e5d0c50796411c2df87530caa44ca1e5c053155244ca168c0270efe459c3ff913101fa100204ec26b00aa0274329866b0ca20efc7a7409d813a09ac16886530206041460d84411f150f1e33583bf8d560612057c379004a02ba168c103020a194c1f4841d20290276135809d00a60a0e32988aa813b09ac02a828303ce07f40298c1b0ca6329c328935718723ee404e90c68547134c98a428384d601540f38053050611f480a4283854223f401383be84d70154279826b0506417c799906505463724921866b107e001c09b842f0d5210cc5b290668547014c9af428389e60a0c7ac90d105462dac921883f0cd6001c09b842f0d5210cc5b290ea854743bc7ac805303ce07f480e8edb06f609fc15183e1180a090c4028311047a0a441e98a7d055e3f0c1fe82d1164e027416fc8dd0cc50a0e01e82df050619ac09b86ab27950a0e08183c7050619ac09b86ab22ed0a0e012810505424b5c8a18651072a0e4c13b8a27204219ac96182830ab61d1a1e3c1031f92435c9218bdb107e001c09b842f0d5210cc5b290f285bf014c0f381fd001e4f2c16f834322ee2c9c3be843308e619440068edf0a2a210c20a42df804a0b7c1e1c2a126b60e4e1bd91ac863f0e5476a42df85be3b82135c31f04d60e4c79d8f0902060f5a1c9c26b063e01541c98f15020602740f381fd1efa3ca461c8e9c872709ac18f80550726041408193171e0d0e4e02981fd08aa0e4a135c31f00aa09ac1e190711f4a040c593877d013a079c007843308e6422c7ff800d0a2a105441f881f17d50f0e02a846504d60c7c02a805303ce151c8be83790542) (ReplayFast.packedGroup 6 0x26060855b0d56457c484842f227a002407e809c8013001c060855b085e4c2c8af86ab227a094448481ab278a016402286d702ca209c0048fbf06663f6c70a887317d61484050c0351039002600380c10ab61aac985915f227a10bc48481ab04a24f140b2882700b200249679351008a1e043f9881d01420c649d090811cf204d6124830e814342dc0968ce880130304003915f0ab61aac89e930b085e24240d5805304a24f140b28715104e04d432f8059008a0024050813b21ba4184866817d1cb104ee065837916f1032e840912318723bca050c4ad0195027632f815c80b303042ad842f1212457c355913d01fa1c5432f9365000e03042ad842f22be1aac89e865f104e04d42198909035612c49e28085014201640b8809d034a236409d409d847a0a44395837280b3028400380c10ab64f1448481ab010a209c09a842f22be1aac89e86590cbe03f4559816126162a7425881fd00b228f40148851235e1e04579845f0b26202c23f850b0bd61a1c13b8b7f013907f621784332616177411e81e9052207f43d3809d813a435a0fec30b061a07f456a8b9511b2289a0fec73f004223f2050c0070182156c9e28909035602144138053026a10bc8af86ab227a197c38a80fd26162a742198009096212b406580a1034a07f47e28f9f1f7a0ce429088830ea907f61ef8fab06a23fc20d2cfbb07be3eb2050c0070182457c48481ab00a600242ad86ab227a1c54217865f278a4c2c54e84ad0196021407e830b104e0c3421984b100b200a48d780010b261e0c28585ed0142037c06487dd034a1cfa02cc0c10ab603f4413813500b2425484e904f02fa391a02cc0070182156c9e289090356021441380fd0d56457c25883df1caa417402c90c88197177407b823d0392032c56441a582ae010a0b8cea707be3ac20b2c6ab0e2214a43a1850b0da62cfc8ff86590d0d04ee7098fd51f1e3aa401185ad06f62d6a082c5ad06f6463207bc2a5059a08f202dc25f174e1ec402d40f185ea414a060c0f701e203040fe40f78caa03c406093e481e303c41cc80f701e20c6401486530d7a44ca07bc65501e30694060800701ee3ee485a90cb06ee03c40b28075218e42ac0828e5300420ebc3d783b120b503c60d28fb9216a432c1bb90c3202616b403a90ab01e23b4409d8e53004246b434b91ae8277001c559844f169e073a07bc0c119ee030419b812b01ee04ea03ac075000d04b617a83f481ef0c7407b86511c9e04b486240f782ca209c06280f7061616d432890c1218a0e8482b413b818204ac18e81a5066e1eac1868c07027642c43a790b682771eac90e881d22b230fc32884571c9e502c203412b827604ac21841058356041406680131da228b482d4137a13a3b1462c904e81bb008c0b840c1800e01d40d28ab30182083486d90d1026e0f3c87582971cba03747e18e5d0042069486d91f1090a3b6c1d8817d20c903767e18021000e037480e4137834a436c7e1800702ca04dc80e8e5d0042037691e87cd109643bc1bd85ad07262bcc9d88179052212c476d81bd00c60372106c0c1041a08740b28fe91fda0ddc14c928b1f4908767ca837525163e944178fec841b2acc060820d079e0a5c127831d0439093e1278021055a31a417c9130849f3a1c1bb928b0d3a0afc71f42399cd22d0c886420d834a03040038137041a08767428021055a44ca106c165041a0964945872b0551083604283750e564874121881d102e30fc8b7830f1c7d04de14b8ba715ba1c6415383348183001c0608075872e110c666807507ba047a060c137034a03048bb41a59566001c26286cb278a02bc69486490aaa0fc2060c137018206940b2820d04b24a3418888ed043209dc32892c11fe5083632882fb1fe5079e19a81db033d06967cd808502f70ddc9454137826e05ec5598165079e0d0c0d28259251a494c5a288ed052210cc10c827704e2202c328883d16ca43c20d2c13702f6059455983cf0686194483490f1052e39840bec52105b905ee09b8ab302ca0f3c14b817b04b24a3492988ed0522086413b8651251609c41bb880b187e3a320bdc65102fa05ec15f8b4305ee3a220bdce8d187e0a1a0b2c1050472001a0a2d113168639b209bc0c126b6030400392d9010a12e412c928d24a60a9c19a8d59043209dc9298291251609c41bb880b187e38ca096c0210d7903de2aa8549000e114c03a40c181ee03048bb86511fba3fcc09785ad0d261a5c2fd40f782d2001c26286cb278a19242a4855515d618dc69483f0818305a406080070886333468e816500ea140c253878c8183030432880f721ea0314730925300420a441c940f784b21caa078c12d2761030600380c10012194407b906921be435487a85ad06f61dcc76f80f11cc2008491e8393235e1f3414884b1071903c60b480f1169a315c25889df05221e9a07bc169000e0dd498b909320fe05f40978b7909624af45a640c182d20c34003865101ee41a486f90d521ea16b41bd87731dbe073c730802102ae03041c991af0276051434c8aae81ef03dc0bd817d105e04dc8928e8d00420bd40c2cca323e105f6637909282f7001c0e7817b212641fc760812f0b5a068c34b818082f720bc09bcc9d1e0903de8898b430e56097c736409d9cc63b84010919880b7032c030405980421f0a01ed3b1090a455a003c059007a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c84c8007021e048405b90e6821f0314078c46f009a03c49c1804d01e2043c29b804d01e2043c09790fd104e113c29e85651f960c6499b8c2b048635ec87d412f8caa03c2087c00720f2195488c88270aca4b747eb40f1801201340228007021e04c409780f08263043c004804d008a001c09080f1a146414c09980cd1d9209fc078851d166504be09780b720fd04be97c80b721f9048636b800c821f00240268045000e43dc8579079222a001c09980cd021e014c7b6410f800e3bac13f8cfb100645bc5ec402f805e074a01cc015088a14b401c84ed080903b661488ca809b11bc02640cb853a420a026c0c5021e03b402680cb000e04cc066817f013a29fa087c0c50196001c99480070ca61954893844f07ca0bd475e8fe081db031406580ed0242043c4138d290a7a15942588bb125ba3f52090c00720de209c17a85651d7a3f32087c14920ed03f629e8b6e81db0914065c0c10196013407680070266033404e81491da503b60038133019a3b2c24290bf06ee0314694905509622ee2068c48505a9033e0039378809b002402640cb8182032c00390a5195e42b48538377000e070428a94010d4e3cb4426880908c6339425886991bb1032e060829e819309fc13940c1801a02de4138add0dee0a5a052c0071de902762428d7c80b701a400388210862035c0ee93fe809b0314042402d800e420a004c46f00120134967804d0012016c0b492b31f7e00b404e80531ea9027666390e080b7002402690df001a4d9a02bc51d009f0de412b404d8012013402780570caa016c062800902d2001c1cd8cb280b7031483f4057809a002402b404f809a002402d804f02d2002400384b9013a32ca02dd0a3097241b2026c04d06ea0d5c02cc23304622e3a026c04d00b2016c0038133040a00240528f47039e3b2413f80f10ef502960b4809da5660036029800c80b70164004839b015600349a94059805a04840048fb114de3f7c5908d48809b00240b490a306ea014c7b0800d25663f2c61081bf000e071c67c804c80af0314836404f818a414a016c44f0012001c88a93c70012001c88a842f000e194456e82970dee4462004c46f24f200b4004800721c6014c9ea402da4f20314004804f00a6001c099802d090a47c402b8653045632648414057800e015c82a402d839e00b400383910ca63b2a02bc48504fe47cc4058b7e80a7209c2278d2900b62b72027c00722022df45e34011800e2ecc8524009818a001c0048c17002249e4003909900ae3d5a008c00924f2001c60b81691eae00349598fc10336438a004c009002249e402780530b5a0de402c8a9b07ca12c42198463109221348aa87cf22ce1054040c17700eb043c674405986f2001c02c8f4919423c4a02cc5ad000e105c7d98057804e0cea029c0071ef60aec85f404f800e013c0298cc31e91014e1bc85ad000e34a42588463235e21340139167116a050c85e404f800e42fc32a912c80230024457800702d200447bd941706f200349598f1310ca2582008c00702d20044a08908906f200349598c86809b0c345ae401182d2001c0e38011001a4acc026837902d230841868b5d025e02dc155404d800e36cc7f3401182d2001c2d6800d25663f9c0128b890fe647c422c87a5052203b2006c007104e113c6948c2d15ba097c5d3814100222f92004c007282a002493c8007220e3d8c86790a5004e1954882800d1f9a064c54d400d863204fa004c007282a49e40b48007220e3d8c867837900124acc9438fcc8013001c8839105220212dc96340078012157400393c5009e01340068044809f0164004855d000e1f2c217858f015900360048103001a01640268053013a4d4a006c0090206014c02c804d27c600242ae8103146a001c903867b0bc61df40408169009a014c9a991a7009e00340f08056809f4d4c065804f0ca241fc2288ef0809f3bb483d8c392239013602680090206014c19e8059009e013411080070012040c029807503c6194c32a8ca7164e3a14242813080eb0024081805308ae0164040804d0ca619540ac912f03a23a12006c009020615740a68cf10bd247f4006404f80121574666804d0012040c0298244809b01d402680090206014c052804f1a8902960048103000e078c03a804d0012040c0298ca70efa2c9c2428d62809f002403a804d000e040c029845700b202042ae8a35015a02143be812b061a0dd4678830b025a034c5fb8bf317421b940f2404d8816013404e80070012157451a843109922a7408185e3234e013c00e816719e2230c02bc0d3019208f412d81c903660a34052404f809a00242ae8007146a10c408180fd001d0136004855d085e10c4081800700ae003c027804d047a034c0a640578012157421784310206001c06780d1029a015c11e407580b2002408180750182006c00780090aba001c2188c7501fb033c67840c180ea0164004810300a6027414f40818012040c2ae80070d5219a428783c125760754040409d801215740038431146a494c0698cf080eb016422b80070012040c029855d146a01d43be84b1015a02141c0809d215a429c96390aa813b0024081805300ea28d41c091a708ae001c004855d0efa02b404284b1013a00240818053025e444a04ec0070012157422b8103015a33c40b38085172a06f40a78311181a16b411a405987de) (q (ReplayFast.packedGroup 6 0x1314034908920d641dc82e853f02663eac00780f30039035e106806925b241e4830908120da03041bb81330a3a38ec06b8fa1161a055c83f930b0bba1d8410884f70a7a1c0c18892f7270e41f2108d06110be463c5af810f20f9035e840906106ee0304836878901ca41fc2c98af5236e45ca051d06318ca417a04cc06903aa03944ae85b70145023e083851d00d21bc423b864908fe125c04780991162035c0ce853d03ba33bc37e87130805083e844939920ed0836106892d25c905860b082b2841b24b4830908101822c8c71d837700d2061c15680211f420754570812f25122bda104c62d0c22186404441f58c6a18b42e040b394f202ca072c0e503ea00720fdc74f0b5a07ea0fac1d500c62a0c0fa83a301160dfc1e680d4838b06d456691ac80970cbc0e28b63041250e402588c303aa0aba104c32f16c6012c0a542019c8a37ec0da8e3683fb417c83b81b51e6903ce07281d500da1db4410808b01e6150c0ca41fb86f6099209dc065027507963298f9c83c3194c82d41d386f6095a0b0d2a510410496700802507910136092809702c2048402681d1804605663c281e0809b115c0268cf51d19049632a8097812e04940b08121199a347429e84b11762432a092c16112b2006404b812119ea033c782409783ca05840908ccd1a3a14f425880971762049204bc4570242058418d808503ca333429e809719d60d3a04bc12102c234742588443199a14f40e982f514ba21a444e81d1012d04960908ccd0a7a34742588959003249ac7dd816d1646110c22b831b03a62e340428f510b2607540fd8124812f05844ac8ccd1a3a12c429e8121012e0e5c17a801924d62e342c981590f2e333c54181b1158a0dfa0acceb11fe209fc0ac4125919a108204bc2f5003212c40b68b2308ae01347c28ea3024a097412d926b171a3c6c2c98a3502ce230c0e4874504fe056490a84e509c233741b380970d0d074e00f8785228a21440e941e7872a4a8c63441e58ca2115c0268e4f02c2048417a8a5d03c321a44288443199a347429e84b11731074e22f851508fe10820e8c51f0dbe45820b0c17f02c106fe28e926c8367146c5224161834a06cc0df8161024106fe22b804d074906ce0d2829e83570de457141a98b4e0b220d2c12125f2051622b804d02420694457808517e205ac0d49113028a3f4c17a8a35015a297429e8869069d06a6328807f22190696736807f1cdd03b674b827f01d9066e1bb8164832701a454181e6830b0a8463b4171888e08020b2c5a70e9e1d8c623826482c30bd4019c51d193e4bac3dd80330f09053e97c8e68826317042f38194819b03341f2412f858e08f2090c007024248e40038121025e001c22b804d02422eea097cfa30f122cd2090c12f0242021c22b804d000e04c40a7816103a2089c77b8213195505860038e811be605761bb827f1b5d053e0038ecb04fe115c0268e4d16b2007c0108f491f6601a40ea82f504221fbc8a087b304e60a441b382b301aa34d4260862482630cc4097c121025e04c40a78653044e02920a7c007214a3b2c242827f193247c401b80311a1504c60438121025e0db4098800705ea48541bb90be8263001c85282f502623ecc22b804d029e007c7a48a35015a15949bc414f84fa09e40038d731ade1dfc8a68c6922ce092c173836f217222843288823064504be22b804d000e05fc72641218242053c09741599a3a12c46668611088604941c282430842082423f8792829f0cc466680cf000e3bd43288ef90aca0562097c121010e04bc003814f25f63bd43288ef90f12056677d8b431d55053e0038ee308a2441a09dcb91096e0a8499a9314825f053c17a8bf1057e05640978521006a298a097c0070266019409d8651025e17749858761021e44aa0acc0071ef5053e00391010ca244143c4910716863f32098c0210309033e13f91528197007c05e833f235d021e22b8007010a021c0679055000e115c0268e3d0046032c47e40cf88ae021404380cf02620dd40a7800708862a3c64e8eca82630dd422b804d000e393474082e3109a21448b3878724cd033e22b8085010e04c41ba80cf029f008c1aa40cf800e115c042808706ea04c4067801105ea0b9c40e8c3f006a3ecc0a1c2032801033e00380cf0046195489688fd045e1af2098c457009a001c9094087810e115c0428007009a050a043c13108ae0214395824306ea001c0438c4104fe456422182e3151e3bea0a6cc3f188105260038e808263115c042804d000e04c40a1ce3d210604fe0038c410ca230fc84392b31f4504c622b80851882048461f81310277001c17a82bf225104c610780070ca204bc9598fe71fc6112c15f82eb15b104be003882f2259048622b804d000e20bc740410f889629e400386a70e761c3456c86ff24ee0c141d481a919b62cf42f0819c81a30bac06140c1821e002406092ce801311bc0628008819b358c54d4009801a043c00480cd01a2041c695802921ae169c413853d0f690346087800d000e4c4a066c009021e021400680cd0242209c694853d096204bc0688bb11dc104be69484b120be3b5413f90d70b4e12cc14e90d08243033400390cf06be418a006c46f018a0484087800d020e030484a400d80120214090810f001a033405b812e801b002404280cd0242043c006812fa12a02747624121821e) (ReplayFast.packedGroup 6 0x10b429e84b106c602665d893e280bf110c0c38069085a132402f89570c6a33142e084210276233202fc42d085e0e5c0c3806901820754492805f15c20fdc57b81310c7e16742104039a5b2023c97c804d087a023c17a804d25b200e41bb82e7103a219c221818700d210bc216853d09f613dc2c985150842129c466812f027500e606091251cf200e49358fde80a7131421693c500d6076404c930b01e6131421693c50b0202bc02984030039023e017908f20ca028c060907b1c7e22bc2d3808510aa00847d28039011d028e832908f03b201ac26293c5085a14f421980a31ffe02640798c6520e1028e6a4877110c60c448a08b7681334f14262842d0b0201ac0ec805b2536012404c80dd15f6159c04580c70b7a065a04cc4c5085a4f140518098815702ac17a8c4127b610ac5fa87d110ce1e0440c8d59060a0eac0bb817909f622cc61a839d02521cbc45d92590d11062e98e9114830309fc4f241738b560dec5e441658cba08f20b0c021157501d616f86648097012c03a413f81664f3c9c3413b83b6034c57d4131833e10240cb405f86fe017a097c1d500d22a0c499819681fb19ac23640fb898a01ac2378527093103ce4ce841b26e2336a06ec43101c64ffa040cb23030d01d60ea832f0e7a2b8448c404f8a3e2d7a017c007009e4b44027906b005e3fdc83185ab0102014c799846f276a417c993880a809f020406080f301ba03f407d846f009e3ce45d59054809f04bc099803b0a3a013c03a8e90825f01d479a40fda64a03ee0798b7d0101037606e808081e70204017900501ba3c74a198b7b17563fd206ed35d0181020601780dd0102418c8358e3701e63ccc7fb801f20c216ac3c28869199245cc6dd851520be419c8ca8ebb05021fb47cf408181ba00bc07d9411010a04c407e8085025e27a40408e351c764cb44288b90825f021409d80811c7606ac25b8963025d04ee0428f3710aa06ac1e8813b1e7d03f67228f41141a420207dc0dd005e03ec71e8f3901fa3ff2040c3790b56007c64687810efe21a440e87cf0102332209dd2b31e1104be72192b31c1903ee06e802f025e04ec2d58379027e035c0b2816102ca007c1e88f351e1245cc959886301f63cfa0b2c78510d245cc0fe4161803e008c798413f80ea37ea09dcf1d1c4250cc9d9412f9c8a40147a080fd803e107206ec02f025e03748318e37027641847fb85ab286603f4827885502ca008483492b31f3d04ee8318ff70b5638dc2629433086214f43b187b520d2008454d8f9e81bb04fc06e8131824241e206ec12f005e04fc04283790262058406e813a82c30214a0881c7061a05844578cb320d904fe01781731c7a3ff4329813f20a905ce098812f005e05cc1bc85ab098a01ac9e2853d1a92218c3e6914102f209d40de876e82e713147fc842d037e4f12098c131024224b483c4131805e04bc4969411026105860428379256604ac61b874f115e41fa098c08506f24f6c098413b9c7603f48294131999a0c6c29e907d0ec6084c83f412f9c8a41ac844802f200a0dd407e905d115e42042628d1d041d01d62d593b50542202c404818110ce459c03a84f881fb0a7401191ac81f722cc57a40f58b4e0b6a039c01f031500be01780730013115c00440f3a0c641ac71b93f91e6501ce039802f01e603d4831906b1c6e413c82f85a724ea2e0a07ac121264a03760e080f501ba147471c40f58a3a4142079c073005e4b449928cf5024101ce017807301ea048407980fb05a6078207dcf4120ee391400f84b7054231ac09987850ef2062c40588510f4604ec76140f5a0c641ac71b81a91e6503ce0908cf51e82391400f84b7054231ac3bc818b18ce202c3d18ec308fe33ec05f8019108901ce017807301e6418c8358e3720be169c28e8855179e00842588f9f15364d7a079c073005e048422b80f30336070428a84910166147483a40f3a0ee3914099851d011e3eac935931921260bac17c844b15b24242047c06903aa03948d38a350b260f042e085e715ee02b40ca831101f901ce017807320c633d48354073805e048422b803919ea04847228fab0042056201cc39700d204040c381d5025e0584570829109922bdc188832f171e0d9c0988192805f023c0b980f300e600bc01c9063209e417c799851d265a21a459084f6807300e407d844f01e903ee1bb81c523662eac0128f9c81eb0f949dc8bab277900e6844907720ba14fc32a8fab0736424a017c06d133a005407a84450a4e003c2128475005e00e407d871d05b2162c415407381e64b4406b80f3264a08040f0813300da003c00e8a3508da07941018a9b0aca14e4261838708e22a7404481af03ae067403985f482e7418479b9081018206d400f8e3a81e703cc69482971222107a079c0f302e6418c71b905f18c23cca0b9c0f302e607943c4820184020f449998f08840307840f2844b036a080479c8f0902ae147497587bb26422d7c1758ad91e7907969dc81b5003e10320f0cf3503fa007c71c4173a1123d0483b8c611c8903ce0368cd10c3e23cc0b940d799a23332051c06d0202003c4ce8431085a15442b1841b26e20732047c20d01ae4b942628d29098a023c21693c5086614f4051408f811e04cc5ea408f84221314034800f003a03cc5ea92c506ee13140f2851d161a0784216808f2616112c2238c4e8423))) (q (ReplayFast.packedGroup 6 0x14e024800704423dec02980f11ee6382c04b87891e3600840ac808e80a7001c7bd8053011f4be47b540538a4e033c7514049800e012407880a300a6023c09082671ce1023e02480a300a6099c02480a300a603c497c8c7106ee39944ac801905ea30cc6f84053800e023c97c8007011e037400f8c6b0f0a1fcc40e8869221a110c6668d1d12b214f4258801909ee1454210847f18ce3bcc13f805281bb03c4003808f044239e473780970f1204e40a28e1f023e3a2a051c0a306ee0a8a051c049000e023c97c804901e2046c06e87890145046e08d8959042600640268ef3030a39e2024c0070092018408e840b028204fc5f88e7a827f0ddc09f831104820a448d6801f029d050600392f9225104760a0837700c2047418882410522134c13a414181ae443209fc37705d22074635814e823b0ddc17480b1103a31ac73485271be901260578061023a01241bb9315101222d439491670ca2088417382e9036a0bb41788311004a090411f92b5180a34dc1da8ac507b209e41919271105207c40fb8a3a8093001c97c8e8100920af401f912a8093001c024411d827e0ddc98a880922ce202c03082e705d231ac8b58311048208fca1c880104ba05040a28e6b0e1a1a9c08e414582721cfa0a0c0d706d504fe03080d717e239ba097c8691b7502de00f812e80c3001c05b882704be2b742278c2d028e05040308665007636aa092c1250f1239b209dc4570182395c97d8dec8263001c9f3406ba1a20a84035412f81c23592094c02f1e75047e28f8b6c81db03b408f883b1d3e2aec01086511e2e1e247c140ed81da3d9a08fce011076381a08dc007199a347466f938e821f3d5c0838f528217396c0838e56815b2c8c05640ff9e1e1e240b540fb8cd63b5a07bc007007103d60ea819481e743dc09090ce81cb00bc84640ab805e4192029c2f50ce500e601c80530156039496c80c101e6433c87190d91cb64bec76c865121ce349c7e0802123e20346867817d1946034487240f3824204cc87b40e5a0c604cc837405f805e420a029c0ab0072017c96c8107282602140e38b95061a014c69380c1010a03947de90cd05b6395a072cc41115e399461f8fca80a7041c0958c3700a60374059814515e243e2059ccd521a9017e0558039020e05a408092d9018202b4051805f1a56433407a8e5680bf041c080816900be028c060810706ee31c47e58e6505ea0b9c40e87b92642145428f80b321f5028e06080a321ad017e060810701ba017c86a8d2b219a0ae472b405f828a10ec02f40dda1fe069486b40ad805e41c2055cb2300710266017908e811f446c09090e8811b0ddc0644053811a04ac61b808f115e41a40299064811f41fc3a7907a811b41ac457908081174bec76c4087a0d63b8497d90e080d7417c7de8e5700420c7a02fc2391f9d014e2d6837b0e9e07ec5e484b10d220a44216816518c5012e010815714850126328912c807300e4025804921c6021c02f404980960c3401c8053256601240608085038e057c03590d91fae0534738406b824243a472d8d031f820dec43740498bba4acc98581e90ec2076403584c5278a176c07b842d15d6012427784e901fe03ec23b808b011a04fc2f28a7906160ecc0e4405380724b640c5812127a5012e01c8053024201a4007808f00963f04831822108ae003472d8c3f0fe6177498587610132433c087817d21c902660c381391db23164872408f80a600e409093e680a700e4029805fa5b24452029c069001e00e401780530182446c86c8e7105ea0ddc173881d0f7230cc7758187031643dc98585dd00961d847eb810f114e4c8201cc08f25b200e40e380ab0bba4c2c95981e90182057c186808500be302c2ee930b0ec21b5c0608099015a0dec44b8855186e2aac5ae87d30f0e046c0bb888b10b6042c5e740ad9cc60b6c7e4409981ba061c04c405fa5f20c3404288af00bd02ae01c92d9038e023c18680850156302c09580ad188a225c21987d30f0e0c6c1b1837b111630dc0bb8291047a090c1de865d155630c46b3868f21a102b686d90df21c21d3c1bd8c3681570c3404292f9009a017e17a877b04fe017c87f81871de5017e1ba85ab015500e6034800f0072012c2ee930b0ec24b64060808f00be02b406e80e50b4e215407980211cae2c2c0878e5e81e73ef4585810f1f89039686b8e631f9205f408790f281bb030472c90cd1f7e147406e843318ca105429e883f0e761eec53690dc81bb112c0608e59085e10b429e83f909ee217c8c7932105d60bfc31890dc815b03040c3809919ea398c7708fc904fe00845c3813921e502660608e591dae05847df405fa5b201a400780390096177498587610182023c97c82f500be026405683770b4e462428a851f016639ac5a1888c815b4be4051ce6f1faa00845ee409985ea03047328fcb21fe0ddc173881d0f724c8428f810f21f5017e9858397184a073402f82f506ee0b9c40e8867088610bc29e84f70a2a047a02fc397261630940e6818705ea1774034805f199a34741658a790a7a12c40e48b8d0362164c0ce8367242a0b9c13f881d1bee30fc758405f9cf23bcc7ef802103cd00e696c80c10072017c051836301ba10c498284b1013202b407285a7179e215428e8e5700423ef2072d0df0a823efa056c0e5280a02b206ec4330a7a31941c040a3885e) (q (ReplayFast.packedGroup 6 0x14748c08a451dc101e63298007014a034406e807900b2441a073c0072201037602c8e8081a3001c8714027804e34ba04fc361043101e6242936e80ab01543e392d9013e036c00380d70d5a031496c8653000e034405580791536159426180ff146a33f40f5808881a33d9405ccbab2219027e329800721c63b6c8758f5921de031428f80270fb639743608593021d01e632980fb0a7e0c6489480dd0fd5018e0118b0680ab01543298063012601e4068911d002e027c17c8c03008a063475e8fd8814f2eac7b7409f800e43748668f55020a436203cc09300c6001c329807900b23e04886939b225101e632990d121c643ac58590ee80c7194c02a8017013e018c00381df00f2027487c4079a19a041c86c4063813e194c02a801700c6001c04e91092202039c04e865305f240a475e818d1f9d018e0318653002e001c6a781c305160d6c18483a900f2029c23f81df0216008c8f890d0813f12ac02a409d8156077a03cc063013d015602a80c1000e194c86d8eed0ca6023c0498078811f008c7394079824e01e488b9123021a39d203cc001231e1e0440e880b05f214846c28c55022e08bc03c827080ab002400380b9012603cc02c80f100b202740048007222239bc08f82f9011e008c7b58b0728260a6c02a40f19dd23c0c0788df68173024c0038009026202e472d90e5025e433a079c13300b203cc883413380b23bea05cc131017243cc86b8ab5148902e608980b921a504c676c8ee11dba2c2c76a40db8cd6036a082d32d150103e62d580448173147c2d380b9040e2f3c047886310d212c43e680c5005209a46f780f9020a10b40b88e26825f12140118d8482570dc4877820721b5003e034800e82532c1c548928e823f001c0118781103a047c0938855000e008c3c0881d023e049c2c985a72826444417c80231d7a2c1c1b38a83175d049e87d90ff06ee31e208fd10716ae440a08ec4a70a5e109a08dc66b093607fa089c4850681043e3358f59203a0a6c039806d14e5011e0118785107e001c1bb8047021a32848d68433053a0f947f040ff946a03fa086c0230f0a21a48b9851d09ee17e4000918f022620fc3c088b7103a0ddc8fa80470b2e0b9c9478729062e0c4c21a843705e609ec41940ff9432107c24f85a480ef09dc1758218808f0ddc5838781103a1de43cc837723ea46b49478223008e35940868077082103f601380231c1503ee3298fed17563c5207cd2751c2503de3bf91ab06ee4ac207ac37706c903ce079805986ee01641bb86bd045e46b2079c485018247c40118e8081a3030406840f1a4ea2a02076c03b018101561b3805481cf16a411b937a81bb0a7464140d1804e008c70140cf80d206b2065c6531d0d02ee8ac886708c2116c91040b381460cb2058c10101e90136102804c801b115c00640af81ee00aa055c0070265028e102802a807300e4015408b825200ac045802f805e415a04bc6090b81023e93a812e81174c8c329926e810f001c7d1407d8c1e07b2035c06d03f101862d6918c805700ac055821700c200ac094802f04ce38fa030c02b013101562c9801f000245a43bc87a301c201cc05d8459037a01f40d0819880a70ddc61940498a3a007c61d4041896201ca015c007005601047af8f57009203047aa8877075a1e2499f4049800e3d5c7ac80490a4e019c0878f5304da37fc28e8b290f76014c786865126423d7417580c3157d014e3c493ca80933d6474a865100c23d743c48052808300ac035804100aa001c198804921b2030472d801f23e204c43c480d11f810156015806b00820cc40248c61005601ac0608e631cb221dc1d6878926810126060800721ae395c867801f011d0106035802b000e0104024808b21b101262058049003e021c43b80548093030409d8e58808300ac03580c1000e010486c90e91cb63b640798b2302da3474258801f027a0d9c1bd80cb0cdd010602480970092007c43b877900021e1476b90cd0f3245a4434827f01c20e54666807b052214f46ae80410479025e00f90e11dc2435c591816d1a3a12c48d78b51027a02f42c99331010901260608e630092395a035c02b000e01840358e5b000e025c00f90e321d2450c328837b0cde439c251844b1431025e00390e3030a3b62035c02b00c2025c03580a318c2397428e8b290f0e490c9da8e111c4a28d407e40a388ae028c00f8abb05861e14594865101f6146c15a40a39bda397413f86511cc21e24051406b80c2025c03583311cae0cc4868801f228632ec335846d08960d0a035c061015e03e405880d71daa4344035827f01c20a843c4812b0166296c5288801239d02c606b8e5681474b5c70840979cc6007c06b92db21ad023e43b90cc80a70eb455d4049818233d472c402b800e01240298377011e04847b68f7500560bd45ef8da90ca2090c13b866b09463de411f823d0d0629e40f9402b800e04847b68061015e3a6c07c802a811f0124029808f01e2028c19892f904423d84700809716861e2478740a38442114474c8de9012e2d0c3c48e8e811f0124029808f25f2149c0308e01168603fa047c061015e03e40158e9d01ae03b4328803f1d4100ae1bb822104fe02c4046813d18660c44405880905da0bc41209439256a1e7c45a8801051e0ed456283db07b249443948b39172e292c09386890fc6496401580e71051) (ReplayFast.packedGroup 6 0xe2204ec00700720a2404e80a7047e0954075409f815e00ba046c01f179501961f583d50949010e5f38662807b110c00d8ba880770bdc173882505c900de1b3819d033e06840de811105c2012a012d0c100763944012803700ce0a8400f88fd213900de00390bb006e00cc0748ecf0a4e42a426293c5085a14f4a0092f2806f023482c803b1ca2009400390bb0b52010c7678037063642a201bc03d193200dc1674043800e42ec19890a928024604864403b81fa001c85d808d20b2041c004803300763b3c13f804300ce4b5c3288fb70736431a021c00926ba00ca012c09f2192427401284f3202203e403280ee804b031c7db8007217603e401280d7008600ca012c0250042394400381cf2176041c07ec46f215103e676780e9a192023482c909d025a014a063d011213a43240638067000e01a41bb8101011a03a4077c08d20b242a485d83772802365c0e0881f27e200ca074d059030e3b3c0968c32818f43241bb808d0546416204dce77112d023604f808d00ce43240638033013642a4083811303c63b3a04dc0c70066432404d909c818f023405ad2d900cd027e00390ba811b432404680c51ca1023600f81b52139016644b8032808721dc864403380b2414c01980432145016601980932145010e021880b212e0cc4764808d216d010e2378e4b187e3ec45149352806b007c0334033a12e03047258007215e00cc01a82f92166010c82982eb1a9e3b24083851d165242dc3c3881f0f0a015c1bb82e926a2011413983111f6209dc0ea809e806b001c85780c11c96425c28e9319006a3ec440e82e705ca2ca41ba83110f761e140228115003e05540658066806703047259097000e42bc05a80328087019c00f804325aa42c2021c01f0f0a21a48298093214645cc28e84f70bf214f441f80010f0635b46b4827700b2005c76480e104f64a7405b841100860d341268489090e056c652405980b21dfc3db878126f6087c10d804505d60c0c130932118d204540e48fb1062205540eb815080fb067403e8194816b0bd484b4091818e2b0a012c0250052019a015c02b08ba085c07480f90056000c002801b002e0964946925301b203f418883d31002086402c833506fe0bac3118a352276198c35f8167088e1b1c05a868708fe12bc5e68b8b0c56067467e80910a7a04147af80ef1ed504160c88f611eaa3a6402b804481d31abc07440fd80560a1410a823d245608fa074c02b04b203a411f40eb894a2bda074c02b047a0f4c157828510e902460038f570e563c9a033cf51000e3d247a180911e8a019c7a385a7020a0304075808b009a1a9c1bb91810a2a03a41018c3c8123024407c8067021a3d1a033c0071e923d4406b8f45021603e428d8f4301fa000c03680671e3e3a4c9a58c390115042e58a8f4f01ae042c7a240919e9611bc2218093012222aa086cf430d5e00240828dfd1e8a043417c810f14524c64785410f809a024c045410d800e147c7a4410581f204147a8410b8816001c7a480fd00da080c43d40eb800e3d242d380eb05de3a4a075cf43000e3d242d3917310d2207c0758d4e820b001c5858f4881fb001c7a481071e8619ac59280fd103a062407c851b0fb21eec082808b018a37f417c8b5f18aa4c840aa831117823c2a082d16b06ee3d4207ecb250cd6001c7a480fd031203e207ec867107a146c36140fb800a117207cc0f9005628fa07cc0271e9a275451f8a8d1ece001c7bb802b0f123c5c06292ff1c0d03de12a8d59043103ce0328c2281e3009c7d290710a7e420a04fc14b02a64a641ae809e814f0c9405340cb82021cd205dd095069642a2053c3290705027600384b90071026632a80a6812b19540138095042648c204ac09508de032a04ad3c30132092404e8cd301290276003846f013244ac74082ff0451026e04d85a70175003607880f3001a3ec47da8fbb06ee4b6478593b3018a383a006c0f31f5e3eec00680071f660d042428ea5002e027461e80f681e73e740798fbb1c1e3ed40038fb31f5e0ddc9d98f0b25b20b4c7d840f39f5e3eec0038fb3020e0304076866b1d4a3ed413f837706963edc32881891f7103c6237816d1c1e03c478580f31f62149c7da8ea5030a046c7ce40f381e211bc61e800702b23eca078c0071f6634742628fb119ea3eea072c007024242ba06ed3f31ea10346003865321c60cf406882251db6037486d80670a4e43440728f59265a19ac05a87d926e50396003939921c50376877800721c600242d381631cb903460139322814f009c0724099804e0262052c51d1a5901e6013808480ab169c07c4027804e19ac02a923300f2195432992d922662eac58e407980aa009c33592330679011e7b293eb1f9d009e0238079002e009c255865321f202740539120808f009c06080550caa194c04790db014a034487c911f1ce6011c89040d1800e445400d811d14720b1428a852d0f0a21a427b853d236a07bc9c3911e814b009c18340798ca6009c86d40598602098c10c4027818201e400b84ab1a9e0bac32a8653004e037404e80a500b23af46ed80fd0a3a1b04000877f195a167c2ca918f230a120466c811509ee15c40b740a580b2001c89440278ca601e4255801701820344868810703be009c0688007025501e60608653012601e405280dd0a3a291402c8f0081bb016488640a5a1a2)))) (q (q (ReplayFast.packedGroup 6 0x21a497584f709f23e3c29e85930862253401440118f0e207c138807705c900260038e171f9a3f8c17c80a118a9000600680010022009c00481210816147490692eb103a009417580270ca60264058838e804b1eec013808b08ae048432982e5022a0c4418c823302aa2d4c03c80cb1f4900460bf800c8013002400880c1005a4cec012402d80120044329802720f50046003840b0ca6009c29b808b01e24fac04c4009800e194c01380092252017c0ae83771dea2f7c05692d900d602ca004c00726d10006003800d0caa194c0138001024200b407380d7223203040238a291ce2020c7eb4001801a194c0138009000241c4886834505ea002a000c00d0ca6009c008907b0022003432980c1011e00048b780258ca604d47394011801a025422192ef015a003432a8653002228a406b911e80230034013808b05ea11bc06b802701163c440418e0280130034008804d0012194c012910d1cd20bd42d3824901062d547e782032211009667a80948023009c3299071004e002432981d11c7d003600380530032009400880bb00ba00cc060807f1c9242ac42a8021214e00340a181c0804b001c00c8377004a00d401992d90f8e00bc6cb82f5103a038c9068530806b001c01280a900320ddc9f680eb1c9a005c01e80350251009600380a900320ddc0128e4d1d9642e432893b3217a019c96c8033090a46640668084804b02a400c83770a3a00946f58ecd03824ecc05a8032804b147400c811300ae00cc96c866b00ce013c012803f26ae01b407f8c1124860032054c0a9018a00ba054c00700d600641bb815d1b2e0fcc765408580420032027c2f9241e2db400f920d25d6207444d87bb18aa0b9c35d804f0dc20edc2be80a880a7035c019809301ca03040298025005e01340ac8a29001a0cc466680210a7a37ac6448c8522c2219c05b4053800e00540428053012600ba029c04d05ea014c0198527194d032600380d9007102de40587f324c2042406487b3068e0e2c1dc882c80e708fc1218241052201cc60c80b681c7484413a40df81a2426a051c0a300cd03762ff86070e5d03568a0827080cb019402840cf854a0a9c0e440c38efe459c45491ac817b0c9419481c8817310c490380b90995027660b9022800b001404e4037800a00da05cc0050411022600280f280fb001403e4051800a014203dc005019d01ae00280ec80c700140d64059800a0222021c00503c500f600281de807700140ca4029800a067a011c0050339006e12a80428033001c00ac019002a024c82e401580320054033801b08de395200ac015003200ec85f4019a15a42fc28e80150066008c02c4015802a00a48564015802a00f482e4015925a005400c806b202900ee0408ed3199a14f401d802516e6316201dc2050066084c02690a0805300a40128861007e432a014c00700f6008e00390bf004621848658203004a018c01d905c8047008c01440b1800e030a056cbab01a101961f6806480d301a405840ab804e00ca043c0d1026d01ee85f8ed3036600cc03d8a811f764ebc72a8d29098a0fa43c2407b90c2432c0d9803315361594262882701ba483a01dc1190dae28a41f290ad214210cc28d82f727222cac40e889b007615bc35d401b803e006c0148ed2803706148624019800e0054033846f1caa110c905808708fe00cc2828b411da5005603380030032005400d8ed31caa037482e8005000245a40708d1d096209fc09e80bd00f60d9c0de81a10346065480a4087a17e021c06e8c1516a1021e85f80811da616a40438851182a2212043c1a304fe1e843e9878700f605d43d980df037a0a440b680d4801f001400740858126084a031c005002e031401481df01b901665228ed28053016401490ac80b3006400390bf00b2405427f80e880b300140d34029800e4b6c85f4023800a3eec1f48021039e3952002c00512b2008c0148059020e03f403180c11c920084279805d10aa428a031c02900b2041c07e80ba8053009c03180230632021401482f518d1021602c81070159018e591805909e6001406880ef01c5016600380f500c6016484c802720c5018e07a808500c64262042d31300c702ac0314059815603d402c4063840a00e402cc0f916462eca011c0870206008c59180591766016401180ab0ca62daa02cc105010e040c0118b2301c602ac852404785ea4362011c00512b2041c043805905ae011c01380c10202041c042802320da0d2471c40238202041c01380850206504c0114047820e016432982450172011a011c0c1020e018c11b8855103a008c2158e6e80c7399487f82f506f2018a02cc105020e042c82880870206038c0809009020e03ec02c410b820a021c08180e3020e040480482f506ea0b9c40f8058820b0014043810301dd03ee0028b3a801b00347d64087964604140438107015631ca043c0fd020a041c07d800d004e021c17a81831805041610580fd800a001c07740fb800e3f0207ccb23214903d607d803881df117401c405980b202ee07c905101ea3b1c84a827f052a42ac01f80ef017503d68538007214a0a548559095007e0fec338802500ce164c85680f506ee202498a40f9a12a03148568e49214e0ddc9d980b481df0ddc85640eb800e048484c40e9865600ca071d099020e4252063c1ed0c5606ea053c00700b6038c216843109de) (q (ReplayFast.packedGroup 5 0x86200ac051018e01f2005c00b21ae39bc774801f18d20c44039400b800e002c00f8e6718e2395a005c00710ee002c8674001802a00041904015800e003c0138015001e00cc007851d006a02ac01b8001004e00e40e98ec48073009c01480c5007213dc29e881300ce00046468e4680730314013806710d21e146468c3d01fe388a01bc0350f8e02aa01ad3ed0067001c0138034801f027c003800f01a1007606d92d9055e200435282850d7e086200cc66b25b20ffc020802a801f00e4000400d801a003c033803f0066030401b8e4700324fe406f400f807e00cc01b8019001e0034762808127da4252007c071006e00f400c803f001e00cc060820519ea007201fc66b008a003401e8037040a011c762827f213633ec3288803213e45bc01f8086808f01b406b90950cd601ac1fd8e470092019a01ec007006a00f4029803d0032401c2d5818106623b1201ec019001a425480385ab030200f48cb85b91d8a00cc219806b07f610bc1d685651a89011636580a2807b147431c4037800e00d60069098805f146c2d58b6906f633243608437086a45448f38863003e00843b38733228222cc44580dd078a06da016c23d06220a440044029a5de49b49e2402581c2007c2178431086612c40468bb5017d0026634878105d6202c25a8218800b002496c80048013001c004800100724a3412c823d07a60c4403784b900560abc2d186a5050a28d489d8663043210cc3eb82eb0d0e0b94634847f103a007c41e841306d500160038009000200e422e801700064a3412c823d07a612e400280a70982034c03d81f50c8e00ec1bf818f00230a2410c4005800e000401c8c510022002422e8017251a096411e8291062201bc0128005017a08641b482eb08d60b945a2881d103210cc41e914102f62e3c5448045178a2f5c5134025800e000401c929f01ee09dc0128fdd1fca22bc7cc4025800e19447f08f9501363f62008c0070012000401c928d04b208f4148806f0972046494f80f717ce006c6ac8277168a19e40dc8433252a0dac00386ad0daa145420a80d51071002600380110012000401c928d0622009462a9167000e00e425c817b23363a02012c007019200e425c8e7d168644aa008c00700120004064803904b201bc25c80110a3a147c7358b43222100460038009000200e494683110022315497b8c2b22ce048c3bf4011800e002400080c9007211740018259047a0a44946831100de12e4008886925d613e47358593004223f40618037205500260038001007212e412c806f251a0c443c480c9111a00240038001007211740018259047a0a44946831100de2e3c1b383750022) (ReplayFast.packedGroup 4 0xc45194027a4a60a4401392451b8d009e0028eb2804b001c0028e5b1cc64fb496c8e588037096410c801924a60a9c1c14019a886001c1ac8b4504aa0d4c10c801b24a610cc33c829104ee09c4405883d000a105428a86d506f9004e12c802d2519002e0078001001612e40098e6525b239a47378e57055a1944092401380260064866817b21fd006696c802b003e1f1c25c802700323b9476a81b51dd1006696c802b003e1de43cc91ab2386009429e8d0f0031009e001845c803314f496c802b00e60c4433583ff00322e8c26182a1198215441164013800e0014867400b801e000422e800b002e004c5ca8027006600f40bd825924a6405c7de8b63052243440b990d48067001c86790271dc601843e687cf103220249654027800e441c86b88af205d002e0058ac50016063c013837e8023072c12c9253251a0f3429d801106fd002e22e80130006022422b8033006a0bac005802b007e0b2c9468d59062207241d4803b037a00dc01c817b007a3ef201fc1d5007d00d601a80278512009a01fc00700c600ec0fa85e7012e016201ec87718e2008472b4039800e399c0258fcc806f004c737804b1fa900d6044845d000600cc129805104320a141c180351a6a08fc193823d03ba02444a6805a806b005405e823a80670fac032402784b2))) (q (ReplayFast.packedGroup 3 0x8400f8e591c4a091c6f64021800e16e402a809c803b096492983d30039006e00f80128033003c946800080130004007800b251a001c00d82eb0086006425c92530596033c26883a9060614e40128027001202940028ea71dba3b6499087bb15010026003801b0032494c06783030972010c18882eb08ba000c14882cb09a20ea429c8025004e00240118593000a001c1be9319000e0df47e08fc513c200a47df4009800e0024922837d26323f047e2802f1f910026003800906fa4c647c6400984b205ec00480211f35009e929829104b20c44197806900ea1064013802d000a0ada016c007248a0df40d187df15be) (q (ReplayFast.packedGroup 2 0x12e4008800308ba005c6f980131d35000e00384b900220054015801b003e43a400e90d900061214224901a802b0c4400392531cb60a443f581488027007c0098ed88023004401540038112000a008c021011212e400e800388ba494c008800307a6200400a8051170202e2010c4b90a3a001400e82590386) (ReplayFast.packedGroup 1 0x280d1000600340004003815e0814000c0010126003a000c00700020064004800f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39470 : (runProg 6 (evenMask 217) (s39470,get4 s39470 0) p39470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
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
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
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
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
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
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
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
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6423 := (m.poolC false [18, 40] [63] 0 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6521 := (m.poolC false [24, 57] [15] 0 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6699 := (m.poolC false [54, 60] [63] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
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
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h2 h5 h9 h10 h21 h50 h51 h57 h67 h74 h85 h89 h99 h116 h118 h119 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u114 := (R u118 (R u116 (R u113 Z2549 113) 116) 118)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s39470 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),Z3515,Z7408,(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4678,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1654 96),Z5652,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2406 48),Z6738,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3764,(R Z7545 u125 125),(R (R Z272 u2 2) u5 5)⟩,⟨(R u21 Z1103 21),Z4897,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1925,Z5970,Z1925,Z1925⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z6868 u125 125),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨(R u65 Z443 65),Z4070,(R Z7750 u119 119),(R u65 Z443 65)⟩,⟨Z1348,Z5133,Z1348,Z1348⟩,⟨Z2116,Z6266,Z2116,Z2116⟩,⟨(R Z3049 u115 115),(R (R Z7033 u119 119) u125 125),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z650,Z4378,Z650,Z650⟩,⟨(R (R Z1515 u89 89) u125 125),Z5309,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨(R u112 Z2273 112),(R Z6448 u125 125),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3325,(R (R Z7169 u119 119) u125 125),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3572,(R Z7442 u89 89),(R u1 Z90 1)⟩,⟨Z936,Z4743,Z936,Z936⟩,⟨(R (R Z1759 u97 97) u114 114),Z5718,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2461 48),Z6779,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z295,Z3858,(R (R Z7587 u89 89) u125 125),Z295⟩,⟨(R u21 Z1164 21),Z4979,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1959,Z6022,Z1959,Z1959⟩,⟨(R (R Z2866 u52 52) u54 54),Z6899,(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z520,Z4142,(R (R Z7814 u119 119) u125 125),Z520⟩,⟨Z1381,Z5173,Z1381,Z1381⟩,⟨(R u10 Z2156 10),(R Z6307 u89 89),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3108,(R Z7071 u89 89),Z3108,Z3108⟩⟩,⟨⟨Z671,Z4442,Z671,Z671⟩,⟨(R u96 Z1547 96),Z5510,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2307,(R (R Z6532 u89 89) u125 125),Z2307,Z2307⟩,⟨Z3380,Z7312,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3654,(R Z7473 u125 125),(R Z162 u2 2)⟩,⟨(R (R Z988 u67 67) u115 115),Z4781,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u99 Z1846 99),Z5788,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u112 Z2483 112),Z6803,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z326 u5 5),Z3876,(R Z7627 u119 119),(R Z326 u5 5)⟩,⟨(R u32 Z1215 32),Z5058,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u99 Z2010 99),Z6074,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨Z2979,Z6957,Z2979,Z2979⟩⟩,⟨⟨Z548,Z4210,Z548,Z548⟩,⟨(R u32 Z1418 32),Z5231,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2205,Z6351,Z2205,Z2205⟩,⟨(R Z3184 u54 54),(R Z7094 u125 125),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z736,Z4514,Z736,Z736⟩,⟨(R u32 Z1578 32),Z5540,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2342 u125 125),Z6624,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3432,(R Z7346 u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3699,(R Z7514 u89 89),(R Z192 u67 67)⟩,⟨(R u116 Z1028 116),Z4833,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5864,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z6837 u89 89),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨Z354,Z4006,(R (R Z7711 u89 89) u125 125),Z354⟩,⟨Z1255,Z5083,Z1255,Z1255⟩,⟨(R u112 Z2058 112),Z6142,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u51 Z3008 51),(R (R Z6991 u89 89) u125 125),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R Z613 u74 74),Z4294,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1456 96),Z5265,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u99 Z2232 99),(R Z6407 u89 89),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R (R Z3261 u119 119) u125 125),Z7129,(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨Z767,Z4602,Z767,Z767⟩,⟨(R u32 Z1629 32),Z5582,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2375 112),(R Z6706 u125 125),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3462,(R Z7379 u119 119),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3522,Z7413,(R u65 Z28 65)⟩,⟨(R (R Z904 u2 2) u17 17),Z4694,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R u96 Z1658 96),Z5671,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2428 112),Z6746,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z283,Z3826,(R Z7551 u125 125),Z283⟩,⟨(R u118 Z1139 118),Z4904,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1942,Z5979,Z1942,Z1942⟩,⟨(R u51 Z2792 51),Z6881,(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨(R u10 Z471 10),Z4090,(R Z7763 u119 119),(R u10 Z471 10)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5141,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2128,Z6282,Z2128,Z2128⟩,⟨(R Z3077 u52 52),Z7054,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z657,Z4394,Z657,Z657⟩,⟨Z1519,Z5372,Z1519,Z1519⟩,⟨(R u112 Z2280 112),(R Z6504 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3331,Z7293,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3614,(R Z7449 u119 119),(R u1 Z102 1)⟩,⟨(R u51 Z945 51),Z4751,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u99 Z1796 99),Z5728,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u48 Z2471 48),Z6785,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z299,Z3862,Z7594,Z299⟩,⟨(R Z1195 u85 85),Z5001,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1968,Z6032,Z1968,Z1968⟩,⟨(R u113 Z2927 113),Z6922,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z530,Z4162,(R (R Z7829 u119 119) u125 125),Z530⟩,⟨Z1403,Z5184,Z1403,Z1403⟩,⟨Z2168,Z6320,Z2168,Z2168⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7078 u119 119),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z680,Z4462,Z680,Z680⟩,⟨(R u96 Z1557 96),Z5524,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2313,(R Z6556 u119 119),Z2313,Z2313⟩,⟨Z3392,Z7318,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z180,Z3661,Z7486,Z180⟩,⟨Z992,Z4799,Z992,Z992⟩,⟨(R u99 Z1851 99),Z5815,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u113 Z2515 113),Z6808,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z335,Z3880,(R Z7631 u125 125),Z335⟩,⟨(R u32 Z1221 32),Z5063,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u99 Z2021 99),Z6092,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨Z2988,Z6963,Z2988,Z2988⟩⟩,⟨⟨Z557,Z4234,Z557,Z557⟩,⟨(R u32 Z1425 32),Z5236,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u99 Z2217 99),Z6372,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u118 Z3204 118),Z7100,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z740,Z4530,Z740,Z740⟩,⟨(R u32 Z1582 32),Z5562,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R Z2346 u125 125),(R Z6640 u119 119),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3437,(R (R Z7352 u89 89) u125 125),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3706,(R Z7520 u89 89),(R u65 Z231 65)⟩,⟨(R u116 Z1035 116),Z4853,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1901,Z5870,Z1901,Z1901⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z6844 u119 119),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z375,Z4022,(R (R Z7717 u89 89) u125 125),Z375⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5104,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2067 112),(R Z6166 u125 125),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3018,(R Z7000 u125 125),Z3018,Z3018⟩⟩,⟨⟨Z618,Z4310,Z618,Z618⟩,⟨(R u21 Z1474 21),Z5280,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2242,Z6417,Z2242,Z2242⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7135,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z773,Z4618,Z773,Z773⟩,⟨(R u32 Z1642 32),Z5586,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2385 112),Z6713,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3467,(R Z7392 u119 119),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3528,Z7420,(R u65 Z62 65)⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4718,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1734 u2 2) u33 33),Z5688,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2432 112),(R Z6768 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z287,Z3830,(R Z7565 u125 125),Z287⟩,⟨Z1148,Z4923,Z1148,Z1148⟩,⟨(R Z1950 u54 54),Z5992,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2797,Z6887,Z2797,Z2797⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4106,(R Z7767 u125 125),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨Z1360,Z5146,Z1360,Z1360⟩,⟨(R Z2134 u97 97),(R Z6290 u125 125),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3082,Z7060,Z3082,Z3082⟩⟩,⟨⟨Z663,Z4410,Z663,Z663⟩,⟨(R u32 Z1523 32),Z5453,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2287 112),(R (R Z6520 u89 89) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3339,Z7299,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z147,Z3618,Z7461,Z147⟩,⟨(R u51 Z955 51),Z4760,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z5743,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2475 112),Z6791,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z309,Z3868,(R Z7608 u119 119),Z309⟩,⟨(R Z1199 u119 119),Z5022,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1977,Z6044,Z1977,Z1977⟩,⟨Z2958,(R Z6931 u125 125),Z2958,Z2958⟩⟩,⟨⟨(R Z534 u9 9),Z4178,(R (R Z7850 u119 119) u125 125),(R Z534 u9 9)⟩,⟨(R Z1407 u89 89),Z5191,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2183,(R Z6336 u119 119),Z2183,Z2183⟩,⟨Z3158,Z7082,Z3158,Z3158⟩⟩,⟨⟨Z707,Z4482,Z707,Z707⟩,⟨(R u96 Z1561 96),Z5530,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2319,Z6562,Z2319,Z2319⟩,⟨Z3397,Z7324,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z184,Z3670,Z7491,Z184⟩,⟨(R Z1015 u52 52),Z4812,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1860 116),Z5849,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u51 (R u49 Z2586 49) 51),Z6815,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z342,Z3885,(R (R Z7693 u89 89) u119 119),Z342⟩,⟨(R u96 Z1236 96),Z5067,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2038 48),Z6110,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2996 u114 114),Z6969,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z563 u67 67),Z4262,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1432 32),Z5247,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u99 Z2224 99),Z6389,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3225,(R Z7106 u125 125),Z3225,Z3225⟩⟩,⟨⟨Z748,Z4546,Z748,Z748⟩,⟨(R u96 Z1602 96),Z5571,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2350 48),Z6648,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3447,Z7359,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z247,Z3741,(R Z7527 u119 119),Z247⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z4863,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1911,Z5879,Z1911,Z1911⟩,⟨(R u118 Z2768 118),Z6856,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z380,Z4038,(R Z7730 u89 89),Z380⟩,⟨Z1312,Z5110,Z1312,Z1312⟩,⟨(R u112 Z2076 112),Z6238,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3029,Z7014,Z3029,Z3029⟩⟩,⟨⟨Z634,Z4326,Z634,Z634⟩,⟨(R u21 Z1480 21),Z5290,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2249 48),Z6422,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7150,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4646,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1646 96),Z5601,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2389 112),Z6723,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3493,(R Z7396 u125 125),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3557,(R Z7436 u89 89),(R u65 Z68 65)⟩,⟨(R Z931 u114 114),Z4734,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1749,Z5704,Z1749,Z1749⟩,⟨(R u112 Z2436 112),(R Z6775 u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z291,Z3847,(R Z7581 u89 89),Z291⟩,⟨(R u21 Z1159 21),Z4932,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1955,(R Z6014 u119 119),Z1955,Z1955⟩,⟨Z2807,Z6893,Z2807,Z2807⟩⟩,⟨⟨Z512,Z4126,Z7801,Z512⟩,⟨Z1374,Z5160,Z1374,Z1374⟩,⟨Z2141,Z6295,Z2141,Z2141⟩,⟨(R u116 Z3093 116),Z7066,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z667,Z4426,Z667,Z667⟩,⟨(R u32 Z1533 32),Z5502,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2303,(R Z6526 u89 89),Z2303,Z2303⟩,⟨Z3352,Z7305,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z158,Z3635,(R Z7467 u125 125),Z158⟩,⟨(R Z983 u67 67),Z4769,(R Z983 u67 67),(R Z983 u67 67)⟩,⟨(R (R Z1842 u35 35) u52 52),Z5749,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R u112 Z2479 112),Z6796,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z320,Z3872,(R Z7614 u119 119),Z320⟩,⟨(R u32 Z1206 32),Z5053,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1997,Z6052,Z1997,Z1997⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6945 u125 125),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z541,Z4194,Z541,Z541⟩,⟨Z1411,Z5211,Z1411,Z1411⟩,⟨(R Z2187 u74 74),Z6344,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R Z3179 u54 54),Z7088,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z721,Z4498,Z721,Z721⟩,⟨(R u32 Z1574 32),Z5536,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2332,Z6602,Z2332,Z2332⟩,⟨Z3418,Z7330,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3677,Z7498,(R Z188 u67 67)⟩,⟨(R u116 Z1019 116),Z4823,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1873,Z5859,Z1873,Z1873⟩,⟨(R u116 Z2671 116),(R Z6831 u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R Z349 u67 67),Z3986,(R Z7705 u89 89),(R Z349 u67 67)⟩,⟨(R u96 Z1244 96),Z5071,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2045 48),Z6120,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u51 Z3004 51),(R Z6985 u89 89),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R u10 Z568 10),Z4278,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u96 Z1446 96),Z5261,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2228,Z6396,Z2228,Z2228⟩,⟨Z3235,(R (R Z7124 u89 89) u119 119),Z3235,Z3235⟩⟩,⟨⟨Z763,Z4570,Z763,Z763⟩,⟨(R u96 Z1606 96),Z5578,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2360 48),(R Z6696 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3454,(R Z7373 u119 119),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z267,Z3760,Z7539,Z267⟩,⟨(R u21 Z1096 21),Z4882,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R Z1920 u97 97),(R Z5951 u125 125),(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u118 Z2775 118),(R Z6862 u125 125),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z401,Z4054,(R Z7744 u119 119),Z401⟩,⟨(R u10 Z1317 10),Z5120,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6250 u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3041,Z7020,Z3041,Z3041⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4350,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1485,Z5303,Z1485,Z1485⟩,⟨(R u48 Z2259 48),(R Z6436 u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3319,Z7156,Z3319,Z3319⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4662,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1650 96),Z5618,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2402 48),Z6732,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3505,Z7401,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3517,Z7409,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4682,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1655 96),Z5658,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2407 48),Z6740,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z276,Z3784,(R Z7548 u119 119),Z276⟩,⟨(R Z1121 u54 54),Z4900,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1929,Z5974,Z1929,Z1929⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z6878 u119 119),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨(R u65 Z447 65),Z4074,Z7751,(R u65 Z447 65)⟩,⟨Z1351,Z5137,Z1351,Z1351⟩,⟨Z2121,Z6268,Z2121,Z2121⟩,⟨(R Z3050 u115 115),(R Z7035 u125 125),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z651,Z4382,Z651,Z651⟩,⟨(R (R Z1516 u85 85) u125 125),Z5312,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨(R u112 Z2274 112),(R Z6494 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3326,Z7170,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,(R (R Z7443 u89 89) u125 125),(R u1 Z91 1)⟩,⟨Z941,Z4744,Z941,Z941⟩,⟨(R (R Z1761 u97 97) u114 114),Z5720,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u48 Z2462 48),Z6780,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z296,Z3859,Z7589,Z296⟩,⟨Z1167,Z4980,Z1167,Z1167⟩,⟨(R u118 Z1960 118),(R Z6026 u125 125),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 (R u116 Z2878 116) 118),(R Z6900 u125 125),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z521,Z4146,(R Z7816 u125 125),Z521⟩,⟨Z1385,Z5178,Z1385,Z1385⟩,⟨Z2164,(R Z6308 u89 89),Z2164,Z2164⟩,⟨Z3109,Z7072,Z3109,Z3109⟩⟩,⟨⟨(R u10 Z676 10),Z4446,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u96 Z1548 96),Z5514,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2308,Z6538,Z2308,Z2308⟩,⟨Z3384,Z7313,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3656,(R Z7483 u119 119),(R Z163 u2 2)⟩,⟨Z989,Z4782,Z989,Z989⟩,⟨(R u116 (R u99 Z1847 99) 116),Z5795,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u112 Z2484 112),Z6804,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z329,Z3877,(R Z7628 u119 119),Z329⟩,⟨(R u32 Z1216 32),Z5059,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u99 Z2014 99),Z6076,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨Z2982,(R Z6958 u125 125),Z2982,Z2982⟩⟩,⟨⟨Z550,Z4222,Z550,Z550⟩,⟨(R u32 Z1419 32),Z5232,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2211 u35 35),Z6362,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨(R u118 Z3201 118),(R Z7096 u89 89),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z737,Z4518,Z737,Z737⟩,⟨(R u32 Z1579 32),Z5541,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2343,(R Z6626 u125 125),Z2343,Z2343⟩,⟨Z3433,(R (R Z7349 u89 89) u119 119),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3701,(R Z7515 u89 89),(R u65 Z221 65)⟩,⟨(R u116 Z1030 116),Z4848,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5865,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z6838 u89 89) u125 125),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨Z356,Z4010,(R (R Z7714 u89 89) u119 119),Z356⟩,⟨(R (R Z1275 u9 9) u17 17),Z5091,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2061 112),(R Z6154 u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3009,Z6994,Z3009,Z3009⟩⟩,⟨⟨(R Z614 u74 74),Z4298,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1457 96),Z5266,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u99 Z2233 99),(R Z6408 u89 89),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3264,Z7130,Z3264,Z3264⟩⟩,⟨⟨Z768,Z4606,Z768,Z768⟩,⟨(R u32 Z1633 32),Z5583,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2376 112),(R Z6708 u125 125),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3463,Z7380,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3524,Z7415,(R u65 Z29 65)⟩,⟨(R (R Z905 u17 17) u50 50),Z4698,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1712,Z5678,Z1712,Z1712⟩,⟨(R u112 Z2429 112),(R Z6747 u125 125),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z284,Z3827,(R Z7561 u119 119),Z284⟩,⟨(R u118 Z1140 118),Z4910,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z1945 u54 54),(R Z5986 u89 89),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u51 Z2794 51),(R Z6882 u125 125),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨(R u10 Z472 10),Z4094,(R Z7764 u119 119),(R u10 Z472 10)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5143,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2130 u97 97),Z6284,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z3078 u52 52),Z7055,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z658,Z4398,Z658,Z658⟩,⟨(R u32 Z1520 32),Z5411,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2281 112),(R Z6506 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3333,Z7294,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3615,Z7450,(R Z113 u35 35)⟩,⟨(R u51 Z946 51),Z4754,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5731,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u112 Z2472 112),Z6786,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z300,Z3863,Z7595,Z300⟩,⟨(R (R Z1196 u85 85) u119 119),Z5007,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u118 Z1969 118),Z6038,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u113 Z2933 113),Z6925,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z531,Z4166,(R Z7831 u125 125),Z531⟩,⟨Z1404,Z5185,Z1404,Z1404⟩,⟨Z2170,Z6322,Z2170,Z2170⟩,⟨(R Z3128 u57 57),Z7079,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z695,Z4466,Z695,Z695⟩,⟨(R u96 Z1558 96),Z5526,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2314,Z6557,Z2314,Z2314⟩,⟨Z3393,(R Z7319 u125 125),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z181,Z3665,(R Z7487 u125 125),Z181⟩,⟨Z1003,Z4802,Z1003,Z1003⟩,⟨(R u116 (R u99 Z1852 99) 116),Z5816,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u113 Z2517 113),Z6810,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z336,Z3881,(R Z7632 u125 125),Z336⟩,⟨(R u96 Z1229 96),Z5064,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2027 u119 119),(R Z6098 u125 125),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2991,Z6964,Z2991,Z2991⟩⟩,⟨⟨(R Z559 u67 67),Z4238,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1426 32),Z5240,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2218,Z6374,Z2218,Z2218⟩,⟨(R Z3207 u125 125),(R Z7103 u119 119),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨Z745,Z4534,Z745,Z745⟩,⟨(R u96 Z1599 96),Z5563,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R Z2347 u125 125),Z6641,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3441,Z7354,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3716,(R (R Z7521 u89 89) u125 125),(R u65 Z233 65)⟩,⟨Z1036,Z4854,Z1036,Z1036⟩,⟨Z1905,Z5871,Z1905,Z1905⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6845,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z377,Z4026,(R (R Z7727 u89 89) u119 119),Z377⟩,⟨Z1307,Z5106,Z1307,Z1307⟩,⟨(R u112 Z2070 112),(R Z6168 u125 125),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u51 Z3019 51),Z7009,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z621,Z4314,Z621,Z621⟩,⟨(R u21 Z1475 21),Z5287,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u48 Z2243 48),Z6418,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7136 u125 125),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z774,Z4630,Z774,Z774⟩,⟨(R u96 Z1643 96),Z5592,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2386 112),Z6718,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3488,(R Z7393 u119 119),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3531,Z7421,(R u65 Z64 65)⟩,⟨Z920,Z4722,Z920,Z920⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5692,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2433 112),Z6769,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z288,Z3831,(R Z7566 u125 125),Z288⟩,⟨(R u21 Z1149 21),Z4924,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1951,Z5998,Z1951,Z1951⟩,⟨(R u51 Z2804 51),Z6888,(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4110,(R Z7768 u125 125),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨Z1362,Z5147,Z1362,Z1362⟩,⟨(R Z2135 u97 97),(R Z6292 u125 125),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u116 Z3086 116),Z7061,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z664,Z4414,Z664,Z664⟩,⟨(R u32 Z1530 32),Z5455,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2295,(R Z6521 u89 89),Z2295,Z2295⟩,⟨Z3341,Z7300,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z149,Z3619,(R Z7464 u119 119),Z149⟩,⟨(R u51 Z956 51),Z4761,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1818,Z5744,Z1818,Z1818⟩,⟨(R u112 Z2476 112),(R Z6792 u125 125),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z310,Z3869,Z7609,Z310⟩,⟨(R (R Z1200 u85 85) u119 119),Z5028,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1981,Z6046,Z1981,Z1981⟩,⟨Z2959,(R Z6935 u89 89),Z2959,Z2959⟩⟩,⟨⟨(R Z536 u9 9),Z4182,(R (R Z7851 u119 119) u125 125),(R Z536 u9 9)⟩,⟨(R Z1408 u89 89),Z5192,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R Z2184 u74 74),Z6338,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3164,(R Z7084 u89 89),Z3164,Z3164⟩⟩,⟨⟨Z717,Z4486,Z717,Z717⟩,⟨Z1570,Z5531,Z1570,Z1570⟩,⟨Z2326,Z6564,Z2326,Z2326⟩,⟨Z3399,Z7325,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z185,Z3672,Z7493,Z185⟩,⟨Z1016,Z4814,Z1016,Z1016⟩,⟨(R u116 Z1863 116),Z5851,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u51 (R u49 Z2588 49) 51),Z6816,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z346,Z3886,(R Z7694 u89 89),Z346⟩,⟨(R u96 Z1238 96),Z5068,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2039 48),Z6112,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2997 u114 114),(R Z6970 u125 125),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R Z564 u67 67),Z4266,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1440 96),Z5253,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2225,Z6390,Z2225,Z2225⟩,⟨Z3226,(R Z7118 u89 89),Z3226,Z3226⟩⟩,⟨⟨Z749,Z4550,Z749,Z749⟩,⟨(R u96 Z1603 96),Z5574,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2351 48),(R Z6650 u125 125),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3449,Z7360,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z261,Z3756,Z7528,Z261⟩,⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4867,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1912,Z5895,Z1912,Z1912⟩,⟨(R u118 Z2769 118),(R Z6859 u119 119),(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z382,Z4042,(R (R Z7731 u89 89) u125 125),Z382⟩,⟨(R u10 Z1313 10),Z5112,(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨Z2083,Z6242,Z2083,Z2083⟩,⟨Z3031,(R Z7015 u125 125),Z3031,Z3031⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4334,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u21 Z1481 21),Z5291,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2253 48),Z6423,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7151 u125 125),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4650,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1647 96),Z5602,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2390 112),Z6724,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3495,(R Z7397 u125 125),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3559,(R Z7437 u89 89),(R u65 Z71 65)⟩,⟨(R Z932 u114 114),Z4737,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨Z1751,Z5706,Z1751,Z1751⟩,⟨(R u112 Z2437 112),Z6776,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z292,Z3848,(R (R Z7584 u89 89) u119 119),Z292⟩,⟨(R u21 Z1160 21),Z4965,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u118 Z1956 118),(R Z6016 u119 119),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R Z2811 u53 53),Z6894,(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z517,Z4130,(R Z7802 u125 125),Z517⟩,⟨Z1375,Z5164,Z1375,Z1375⟩,⟨Z2144,Z6298,Z2144,Z2144⟩,⟨Z3094,(R Z7067 u125 125),Z3094,Z3094⟩⟩,⟨⟨Z668,Z4430,Z668,Z668⟩,⟨(R u32 Z1534 32),Z5505,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2304,(R Z6528 u89 89),Z2304,Z2304⟩,⟨Z3372,(R Z7306 u125 125),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z159,Z3637,(R Z7470 u119 119),Z159⟩,⟨(R Z984 u115 115),Z4773,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R (R Z1843 u35 35) u52 52),Z5751,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u112 Z2480 112),Z6798,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R Z321 u5 5),Z3873,Z7615,(R Z321 u5 5)⟩,⟨(R u32 Z1209 32),Z5055,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z1999 u35 35),(R Z6058 u89 89),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6948 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z542,Z4198,Z542,Z542⟩,⟨(R Z1412 u89 89),Z5217,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R Z2188 u74 74),(R Z6346 u125 125),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R Z3180 u54 54),(R Z7091 u119 119),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨(R Z723 u74 74),Z4502,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1575 32),Z5537,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2334,Z6604,Z2334,Z2334⟩,⟨Z3420,(R Z7331 u125 125),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3680,Z7499,(R Z189 u67 67)⟩,⟨(R u116 Z1022 116),Z4825,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5861,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 Z2672 116),(R Z6832 u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R Z351 u67 67),Z3994,(R (R Z7708 u89 89) u119 119),(R Z351 u67 67)⟩,⟨(R u96 Z1245 96),Z5072,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2047 48),(R Z6126 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3005,(R (R Z6988 u89 89) u119 119),Z3005,Z3005⟩⟩,⟨⟨(R u10 Z580 10),Z4282,(R u10 Z580 10),(R u10 Z580 10)⟩,⟨(R u96 Z1450 96),Z5262,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u99 Z2229 99),(R Z6398 u125 125),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3236,(R Z7125 u89 89),Z3236,Z3236⟩⟩,⟨⟨Z764,Z4574,Z764,Z764⟩,⟨(R u96 Z1607 96),Z5579,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2362 48),(R (R Z6699 u119 119) u125 125),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3455,Z7374,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3761,(R Z7542 u119 119),(R (R Z268 u2 2) u5 5)⟩,⟨(R u21 Z1098 21),Z4884,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R Z1922 u97 97),Z5956,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u118 Z2776 118),(R Z6865 u119 119),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z403,Z4058,Z7745,Z403⟩,⟨(R u10 Z1321 10),Z5122,(R u10 Z1321 10),(R u10 Z1321 10)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6252 u89 89),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3044,(R Z7021 u125 125),Z3044,Z3044⟩⟩,⟨⟨Z645,Z4362,Z645,Z645⟩,⟨(R u21 Z1486 21),Z5304,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2260 48),Z6440,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3321,(R Z7157 u125 125),Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4666,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1651 96),Z5624,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2403 48),Z6734,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3510,Z7403,Z3510,Z3510⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R Z7410 u125 125),(R u65 Z21 65)⟩,⟨Z883,Z4686,Z883,Z883⟩,⟨(R u96 Z1656 96),Z5661,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2408 48),(R Z6744 u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z277,Z3823,Z7549,Z277⟩,⟨(R u118 Z1134 118),Z4902,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1931,Z5977,Z1931,Z1931⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z6879 u119 119),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨(R u65 Z450 65),Z4078,Z7752,(R u65 Z450 65)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5138,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2122,(R Z6278 u119 119),Z2122,Z2122⟩,⟨(R Z3051 u115 115),(R Z7036 u125 125),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z652,Z4386,Z652,Z652⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z5362,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨(R u112 Z2275 112),(R Z6496 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3327,(R Z7171 u125 125),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3579,Z7445,(R u1 Z99 1)⟩,⟨(R u51 Z943 51),Z4746,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R (R Z1762 u97 97) u114 114),Z5724,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u48 Z2465 48),(R Z6782 u89 89),(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z297,Z3860,Z7590,Z297⟩,⟨Z1180,Z4984,Z1180,Z1180⟩,⟨(R u118 Z1966 118),(R Z6028 u125 125),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 (R u116 Z2879 116) 118),Z6919,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z522,Z4150,(R Z7817 u125 125),Z522⟩,⟨Z1394,Z5182,Z1394,Z1394⟩,⟨Z2165,Z6310,Z2165,Z2165⟩,⟨Z3115,Z7074,Z3115,Z3115⟩⟩,⟨⟨(R u10 Z678 10),Z4450,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u96 Z1549 96),Z5520,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2310,Z6541,Z2310,Z2310⟩,⟨Z3385,(R Z7316 u119 119),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3658,(R Z7484 u119 119),(R Z164 u2 2)⟩,⟨Z990,Z4783,Z990,Z990⟩,⟨(R u99 Z1848 99),Z5810,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u112 Z2485 112),(R Z6805 u125 125),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z330,Z3878,(R (R Z7629 u119 119) u125 125),Z330⟩,⟨(R u32 Z1218 32),Z5060,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u99 Z2016 99),(R Z6088 u119 119),(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨Z2984,(R Z6960 u89 89),Z2984,Z2984⟩⟩,⟨⟨Z551,Z4226,Z551,Z551⟩,⟨(R u32 Z1420 32),Z5233,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2212,Z6364,Z2212,Z2212⟩,⟨(R u118 Z3202 118),Z7097,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z738,Z4522,Z738,Z738⟩,⟨(R u32 Z1580 32),Z5558,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R Z2344 u125 125),(R Z6628 u125 125),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3434,(R Z7350 u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3703,(R (R Z7518 u89 89) u119 119),(R u65 Z225 65)⟩,⟨(R u116 Z1031 116),Z4850,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1899,Z5867,Z1899,Z1899⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),Z6840,(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z359,Z4014,(R Z7715 u89 89),Z359⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5097,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),(R Z6156 u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u51 Z3016 51),(R Z6997 u119 119),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z616,Z4302,Z616,Z616⟩,⟨(R u96 Z1458 96),Z5267,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u99 Z2235 99),Z6410,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7133 u119 119),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z771,Z4610,Z771,Z771⟩,⟨(R u32 Z1636 32),Z5584,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2377 112),(R Z6710 u125 125),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3464,Z7381,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3525,Z7416,(R u65 Z31 65)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4702,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1723,Z5679,Z1723,Z1723⟩,⟨(R u112 Z2430 112),Z6765,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z285,Z3828,(R Z7562 u119 119),Z285⟩,⟨(R u118 Z1141 118),Z4916,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1946,(R Z5988 u89 89),Z1946,Z1946⟩,⟨Z2795,(R Z6883 u125 125),Z2795,Z2795⟩⟩,⟨⟨(R u10 Z475 10),Z4098,(R (R Z7765 u119 119) u125 125),(R u10 Z475 10)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5144,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2131 u97 97),Z6286,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u116 Z3080 116),(R Z7057 u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z659,Z4402,Z659,Z659⟩,⟨(R u32 Z1521 32),Z5414,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2285 112),(R Z6508 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3335,(R Z7296 u89 89),Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z141,Z3616,Z7451,Z141⟩,⟨Z953,Z4755,Z953,Z953⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z5733,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2473 112),(R Z6789 u119 119),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z305,Z3864,(R Z7596 u125 125),Z305⟩,⟨(R (R Z1197 u85 85) u119 119),Z5010,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u118 Z1970 118),Z6040,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R Z2942 u89 89) u125 125),(R Z6928 u119 119),(R (R Z2942 u89 89) u125 125),(R (R Z2942 u89 89) u125 125)⟩⟩,⟨⟨Z532,Z4170,(R Z7832 u125 125),Z532⟩,⟨Z1405,Z5186,Z1405,Z1405⟩,⟨Z2176,Z6324,Z2176,Z2176⟩,⟨(R (R Z3130 u53 53) u57 57),Z7080,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z705,Z4470,Z705,Z705⟩,⟨(R u96 Z1559 96),Z5528,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2315,Z6558,Z2315,Z2315⟩,⟨Z3394,(R Z7321 u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z182,Z3666,(R Z7488 u125 125),Z182⟩,⟨(R Z1011 u52 52),Z4805,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u99 Z1853 99),Z5834,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u113 Z2519 113),Z6811,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z340,Z3883,(R Z7689 u89 89),Z340⟩,⟨(R u96 Z1232 96),Z5065,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2030,(R Z6100 u125 125),Z2030,Z2030⟩,⟨(R Z2993 u114 114),(R Z6967 u119 119),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R Z560 u67 67),Z4246,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1430 32),Z5241,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2219,(R Z6386 u119 119),Z2219,Z2219⟩,⟨Z3211,Z7104,Z3211,Z3211⟩⟩,⟨⟨Z746,Z4538,Z746,Z746⟩,⟨(R u96 Z1600 96),Z5564,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2348,Z6642,Z2348,Z2348⟩,⟨Z3445,Z7355,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3719,Z7523,(R u65 Z238 65)⟩,⟨(R u21 Z1044 21),Z4857,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1906,Z5872,Z1906,Z1906⟩,⟨(R u118 Z2763 118),Z6846,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z378,Z4030,(R (R Z7728 u89 89) u119 119),Z378⟩,⟨Z1309,Z5107,Z1309,Z1309⟩,⟨(R u112 Z2071 112),Z6234,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3026,(R Z7012 u119 119),Z3026,Z3026⟩⟩,⟨⟨Z622,Z4318,Z622,Z622⟩,⟨Z1476,Z5288,Z1476,Z1476⟩,⟨(R u48 Z2247 48),Z6419,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7145,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z775,Z4634,Z775,Z775⟩,⟨(R u96 Z1644 96),Z5593,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2387 112),(R Z6720 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3489,(R (R Z7394 u119 119) u125 125),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3533,(R Z7422 u125 125),(R u65 Z65 65)⟩,⟨Z921,Z4726,Z921,Z921⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5699,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2434 112),Z6771,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z289,Z3832,(R Z7578 u89 89),Z289⟩,⟨(R u21 Z1151 21),Z4926,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u118 Z1953 118),Z6002,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u51 Z2805 51),(R Z6890 u89 89),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4114,(R Z7799 u119 119),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨Z1363,Z5152,Z1363,Z1363⟩,⟨Z2136,Z6293,Z2136,Z2136⟩,⟨(R u116 Z3087 116),(R Z7064 u119 119),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z665,Z4418,Z665,Z665⟩,⟨(R u32 Z1531 32),Z5459,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2300,(R Z6522 u89 89),Z2300,Z2300⟩,⟨Z3343,(R Z7303 u119 119),Z3343,Z3343⟩⟩⟩,⟨⟨⟨Z150,Z3620,Z7465,Z150⟩,⟨(R Z957 u17 17),Z4763,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1831,Z5745,Z1831,Z1831⟩,⟨(R u112 Z2477 112),Z6793,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z317,Z3870,Z7610,Z317⟩,⟨Z1201,Z5037,Z1201,Z1201⟩,⟨Z1992,Z6048,Z1992,Z1992⟩,⟨Z2962,Z6943,Z2962,Z2962⟩⟩,⟨⟨(R Z538 u9 9),Z4186,(R Z7852 u125 125),(R Z538 u9 9)⟩,⟨(R Z1409 u89 89),Z5197,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R Z2185 u74 74),Z6340,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3165,Z7085,Z3165,Z3165⟩⟩,⟨⟨(R Z719 u74 74),Z4490,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1572,Z5534,Z1572,Z1572⟩,⟨Z2328,(R Z6566 u125 125),Z2328,Z2328⟩,⟨Z3412,(R Z7328 u119 119),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z186,Z3674,Z7494,Z186⟩,⟨Z1017,Z4817,Z1017,Z1017⟩,⟨(R u116 Z1864 116),Z5852,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6817 u125 125),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R Z347 u67 67),Z3974,(R Z7695 u89 89),(R Z347 u67 67)⟩,⟨(R u96 Z1241 96),Z5069,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2041 48),Z6114,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2998 u114 114),(R Z6982 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z565,Z4270,Z565,Z565⟩,⟨(R u96 Z1444 96),Z5258,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u99 Z2226 99),Z6391,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3228,(R Z7120 u89 89),Z3228,Z3228⟩⟩,⟨⟨Z761,Z4554,Z761,Z761⟩,⟨(R u96 Z1604 96),Z5576,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2352 48),(R Z6652 u125 125),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3451,(R Z7361 u125 125),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z262,Z3758,Z7529,Z262⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4875,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1918 u97 97),(R Z5938 u119 119),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u118 Z2770 118),Z6860,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z386,Z4046,(R (R Z7732 u89 89) u125 125),Z386⟩,⟨(R u10 Z1315 10),Z5114,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨Z2084,Z6243,Z2084,Z2084⟩,⟨Z3032,(R Z7018 u119 119),Z3032,Z3032⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4342,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u21 Z1483 21),Z5293,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2254 48),Z6424,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3317,(R Z7154 u119 119),Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4654,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1648 96),Z5603,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2399,(R Z6727 u119 119),Z2399,Z2399⟩,⟨Z3496,Z7398,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3560,(R (R Z7440 u89 89) u119 119),(R Z87 u74 74)⟩,⟨(R Z933 u114 114),Z4738,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1753,Z5707,Z1753,Z1753⟩,⟨(R u48 Z2456 48),Z6777,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z293,Z3849,(R Z7585 u89 89),Z293⟩,⟨(R u21 Z1161 21),Z4970,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1957,Z6018,Z1957,Z1957⟩,⟨(R Z2864 u54 54),(R Z6897 u119 119),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z518,Z4134,(R Z7812 u119 119),Z518⟩,⟨Z1376,Z5167,Z1376,Z1376⟩,⟨(R u10 Z2145 10),Z6300,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R u116 Z3098 116),Z7068,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z669,Z4434,Z669,Z669⟩,⟨(R u32 Z1535 32),Z5507,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2305,(R (R Z6529 u89 89) u125 125),Z2305,Z2305⟩,⟨Z3375,Z7307,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z160,Z3639,Z7471,Z160⟩,⟨(R (R Z985 u67 67) u115 115),Z4779,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R Z1844 u52 52),Z5752,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2481 112),Z6799,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z322 u5 5),Z3874,Z7616,(R Z322 u5 5)⟩,⟨(R u32 Z1210 32),Z5056,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u99 Z2004 99),Z6062,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6955 u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z544,Z4202,Z544,Z544⟩,⟨Z1413,Z5221,Z1413,Z1413⟩,⟨Z2189,(R Z6348 u125 125),Z2189,Z2189⟩,⟨Z3181,Z7092,Z3181,Z3181⟩⟩,⟨⟨Z724,Z4506,Z724,Z724⟩,⟨(R u32 Z1576 32),Z5538,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2336,(R Z6616 u119 119),Z2336,Z2336⟩,⟨Z3424,(R Z7343 u89 89),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3684,(R Z7500 u125 125),(R Z190 u67 67)⟩,⟨(R u116 Z1024 116),Z4827,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5862,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u116 Z2673 116),(R (R Z6835 u89 89) u119 119),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R Z352 u67 67),Z3998,(R Z7709 u89 89),(R Z352 u67 67)⟩,⟨(R u96 Z1247 96),Z5077,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2048 48),Z6130,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3006,(R Z6989 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z590,Z4286,Z590,Z590⟩,⟨(R u96 Z1451 96),Z5263,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u99 Z2230 99),(R Z6400 u125 125),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R (R Z3258 u119 119) u125 125),(R Z7126 u89 89),(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨Z765,Z4578,Z765,Z765⟩,⟨(R u96 Z1608 96),Z5580,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2363 48),(R (R Z6700 u119 119) u125 125),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3456,Z7375,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3762,Z7543,(R (R Z269 u2 2) u5 5)⟩,⟨(R u21 Z1100 21),Z4895,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z1923 u97 97),Z5958,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u118 Z2780 118),Z6866,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z404,Z4062,Z7746,Z404⟩,⟨(R u10 Z1324 10),Z5126,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2110,Z6254,Z2110,Z2110⟩,⟨(R Z3046 u115 115),(R Z7031 u119 119),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z647,Z4370,Z647,Z647⟩,⟨(R (R Z1513 u85 85) u89 89),Z5305,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u48 Z2261 48),Z6444,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3322,(R Z7167 u119 119),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4670,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1652 96),Z5635,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2404 48),Z6735,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3512,Z7404,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R Z7412 u89 89),(R u65 Z22 65)⟩,⟨Z894,Z4690,Z894,Z894⟩,⟨(R u96 Z1657 96),Z5662,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2411 48),Z6745,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z282,Z3824,Z7550,Z282⟩,⟨(R u118 Z1137 118),Z4903,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1937,Z5978,Z1937,Z1937⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z6880 u119 119) u125 125),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4082,(R Z7753 u125 125),(R (R Z455 u74 74) u89 89)⟩,⟨(R Z1355 u89 89),Z5139,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2125,(R Z6280 u119 119),Z2125,Z2125⟩,⟨Z3075,Z7053,Z3075,Z3075⟩⟩,⟨⟨Z654,Z4390,Z654,Z654⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z5368,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨(R u112 Z2279 112),(R Z6502 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3328,(R Z7172 u125 125),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,Z7446,(R u1 Z100 1)⟩,⟨Z944,Z4750,Z944,Z944⟩,⟨(R (R Z1763 u97 97) u114 114),Z5727,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u48 Z2468 48),Z6783,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z298,Z3861,(R Z7593 u119 119),Z298⟩,⟨Z1191,Z4985,Z1191,Z1191⟩,⟨(R u118 Z1967 118),Z6030,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u113 Z2921 113),(R Z6921 u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z529,Z4154,(R Z7828 u119 119),Z529⟩,⟨Z1395,Z5183,Z1395,Z1395⟩,⟨Z2167,Z6318,Z2167,Z2167⟩,⟨Z3121,Z7075,Z3121,Z3121⟩⟩,⟨⟨Z679,Z4458,Z679,Z679⟩,⟨(R u96 Z1556 96),Z5521,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2312,Z6542,Z2312,Z2312⟩,⟨Z3388,Z7317,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3660,(R (R Z7485 u119 119) u125 125),(R Z165 u2 2)⟩,⟨Z991,Z4798,Z991,Z991⟩,⟨(R u116 (R u99 Z1850 99) 116),Z5813,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u112 Z2487 112),(R Z6807 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z334,Z3879,Z7630,Z334⟩,⟨(R u32 Z1219 32),Z5062,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2018,Z6090,Z2018,Z2018⟩,⟨Z2985,Z6961,Z2985,Z2985⟩⟩,⟨⟨Z554,Z4230,Z554,Z554⟩,⟨(R u32 Z1424 32),Z5235,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2214 u35 35),Z6370,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3203,Z7099,Z3203,Z3203⟩⟩,⟨⟨Z739,Z4526,Z739,Z739⟩,⟨(R u32 Z1581 32),Z5561,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R Z2345 u125 125),(R Z6638 u119 119),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3436,(R Z7351 u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3704,(R Z7519 u89 89),(R u65 Z227 65)⟩,⟨(R u116 Z1034 116),Z4852,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1900,Z5868,Z1900,Z1900⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z6841,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z365,Z4018,(R Z7716 u89 89),Z365⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5100,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2065 112),Z6160,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u51 Z3017 51),Z6999,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R Z617 u74 74),Z4306,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1466,Z5272,Z1466,Z1466⟩,⟨Z2238,Z6412,Z2238,Z2238⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7134,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z772,Z4614,Z772,Z772⟩,⟨(R u32 Z1638 32),Z5585,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2378 112),(R Z6712 u125 125),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3465,(R Z7382 u125 125),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z3527,(R Z7419 u119 119),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4706,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5680,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),Z6766,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z286,Z3829,(R (R Z7563 u119 119) u125 125),Z286⟩,⟨(R Z1142 u85 85),Z4920,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z1948 u54 54),Z5990,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2796,Z6885,Z2796,Z2796⟩⟩,⟨⟨(R u10 Z478 10),Z4102,Z7766,(R u10 Z478 10)⟩,⟨(R Z1359 u74 74),Z5145,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2133 u97 97),Z6288,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3081,Z7058,Z3081,Z3081⟩⟩,⟨⟨Z660,Z4406,Z660,Z660⟩,⟨(R u32 Z1522 32),Z5417,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2286 112),(R (R Z6517 u89 89) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3337,Z7297,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z146,Z3617,(R Z7452 u125 125),Z146⟩,⟨(R u51 Z954 51),Z4757,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z5742,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2474 112),Z6790,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z308,Z3866,Z7605,Z308⟩,⟨(R (R Z1198 u85 85) u119 119),Z5011,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1972,Z6042,Z1972,Z1972⟩,⟨Z2946,Z6930,Z2946,Z2946⟩⟩,⟨⟨(R Z533 u9 9),Z4174,(R Z7849 u119 119),(R Z533 u9 9)⟩,⟨Z1406,Z5189,Z1406,Z1406⟩,⟨Z2179,(R Z6334 u119 119),Z2179,Z2179⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7081 u125 125),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z706,Z4478,Z706,Z706⟩,⟨(R u96 Z1560 96),Z5529,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2318,Z6560,Z2318,Z2318⟩,⟨Z3395,Z7322,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z183,Z3668,(R Z7490 u89 89),Z183⟩,⟨(R Z1014 u52 52),Z4808,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z5837,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R Z6814 u119 119),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115)⟩⟩,⟨⟨Z341,Z3884,(R Z7690 u89 89),Z341⟩,⟨(R u96 Z1235 96),Z5066,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2032 48),Z6106,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2994 u114 114),Z6968,(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z562 u67 67),Z4258,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1431 32),Z5242,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u99 Z2223 99),(R Z6388 u119 119),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3222,Z7105,Z3222,Z3222⟩⟩,⟨⟨Z747,Z4542,Z747,Z747⟩,⟨(R u96 Z1601 96),Z5565,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2349 48),Z6646,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3446,(R Z7358 u119 119),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3733,Z7524,(R Z244 u85 85)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z4858,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1907,Z5875,Z1907,Z1907⟩,⟨(R u118 Z2764 118),(R Z6847 u125 125),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z379,Z4034,(R (R (R Z7729 u89 89) u119 119) u125 125),Z379⟩,⟨(R u10 Z1310 10),Z5108,(R u10 Z1310 10),(R u10 Z1310 10)⟩,⟨(R u112 Z2074 112),Z6236,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3028,Z7013,Z3028,Z3028⟩⟩,⟨⟨Z628,Z4322,Z628,Z628⟩,⟨(R u21 Z1477 21),Z5289,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u48 Z2248 48),Z6421,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7148 u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z777,Z4642,Z777,Z777⟩,⟨(R u96 Z1645 96),Z5597,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2388 112),Z6721,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3491,Z7395,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3553,(R Z7434 u89 89),(R u65 Z67 65)⟩,⟨Z926,Z4730,Z926,Z926⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5700,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2435 112),Z6772,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z290,Z3842,(R Z7580 u89 89),Z290⟩,⟨(R u21 Z1152 21),Z4929,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1954,Z6004,Z1954,Z1954⟩,⟨(R u51 Z2806 51),Z6891,(R u51 Z2806 51),(R u51 Z2806 51)⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4118,Z7800,(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨Z1371,Z5158,Z1371,Z1371⟩,⟨Z2138,Z6294,Z2138,Z2138⟩,⟨(R u116 Z3092 116),Z7065,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z666,Z4422,Z666,Z666⟩,⟨(R u32 Z1532 32),Z5463,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2301,(R Z6524 u89 89),Z2301,Z2301⟩,⟨Z3351,Z7304,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z151,Z3632,Z7466,Z151⟩,⟨Z967,Z4767,Z967,Z967⟩,⟨Z1833,Z5746,Z1833,Z1833⟩,⟨(R u112 Z2478 112),(R Z6795 u89 89),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z318,Z3871,(R Z7611 u125 125),Z318⟩,⟨(R u32 Z1203 32),Z5046,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1993,Z6050,Z1993,Z1993⟩,⟨Z2965,Z6944,Z2965,Z2965⟩⟩,⟨⟨Z539,Z4190,Z539,Z539⟩,⟨(R Z1410 u89 89),Z5203,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R Z2186 u74 74),Z6342,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3168,Z7087,Z3168,Z3168⟩⟩,⟨⟨(R Z720 u74 74),Z4494,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1573 32),Z5535,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2330,(R Z6568 u125 125),Z2330,Z2330⟩,⟨Z3417,Z7329,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z187,Z3675,(R Z7497 u119 119),Z187⟩,⟨Z1018,Z4822,Z1018,Z1018⟩,⟨Z1871,Z5855,Z1871,Z1871⟩,⟨(R (R u51 (R Z2600 u35 35) 51) u52 52),(R Z6829 u89 89),(R (R u51 (R Z2600 u35 35) 51) u52 52),(R (R u51 (R Z2600 u35 35) 51) u52 52)⟩⟩,⟨⟨(R Z348 u67 67),Z3982,(R (R Z7696 u89 89) u125 125),(R Z348 u67 67)⟩,⟨(R u96 Z1242 96),Z5070,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2044 48),Z6118,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2999,(R Z6984 u89 89),Z2999,Z2999⟩⟩,⟨⟨(R u10 Z567 10),Z4274,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u96 Z1445 96),Z5259,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2227,Z6392,Z2227,Z2227⟩,⟨Z3234,(R Z7121 u89 89),Z3234,Z3234⟩⟩,⟨⟨Z762,Z4562,Z762,Z762⟩,⟨(R u96 Z1605 96),Z5577,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2359 48),(R Z6692 u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3452,Z7370,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z263,Z3759,(R Z7530 u125 125),Z263⟩,⟨Z1095,Z4880,Z1095,Z1095⟩,⟨(R Z1919 u97 97),Z5943,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u118 Z2774 118),Z6861,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z392,Z4050,Z7741,Z392⟩,⟨Z1316,Z5116,Z1316,Z1316⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6244,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3035,Z7019,Z3035,Z3035⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4346,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u21 Z1484 21),Z5298,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2255 48),(R Z6434 u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3318,Z7155,Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4658,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1649 96),Z5607,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2401,(R Z6730 u125 125),Z2401,Z2401⟩,⟨Z3500,(R Z7400 u89 89),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3561,(R Z7441 u89 89),(R u1 Z89 1)⟩,⟨(R Z934 u114 114),Z4740,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1756,Z5712,Z1756,Z1756⟩,⟨(R u48 Z2457 48),(R Z6778 u125 125),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z294,Z3854,(R Z7586 u89 89),Z294⟩,⟨(R u21 Z1162 21),Z4971,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u118 Z1958 118),Z6020,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R Z2865 u52 52),Z6898,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z519,Z4138,(R Z7813 u119 119),Z519⟩,⟨Z1380,Z5171,Z1380,Z1380⟩,⟨(R u10 Z2146 10),(R Z6306 u89 89),(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3101,Z7069,Z3101,Z3101⟩⟩,⟨⟨Z670,Z4438,Z670,Z670⟩,⟨(R u96 Z1546 96),Z5508,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2306,(R (R Z6530 u89 89) u125 125),Z2306,Z2306⟩,⟨Z3378,(R Z7309 u89 89),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z161,Z3641,Z7472,Z161⟩,⟨(R (R Z986 u67 67) u115 115),Z4780,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R u99 Z1845 99),Z5785,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u112 Z2482 112),(R Z6802 u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R Z323 u5 5),Z3875,(R Z7617 u125 125),(R Z323 u5 5)⟩,⟨(R u32 Z1212 32),Z5057,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2007,Z6072,Z2007,Z2007⟩,⟨Z2976,Z6956,Z2976,Z2976⟩⟩,⟨⟨Z545,Z4206,Z545,Z545⟩,⟨(R u32 Z1414 32),Z5227,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2202,Z6349,Z2202,Z2202⟩,⟨(R Z3182 u54 54),Z7093,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z735,Z4510,Z735,Z735⟩,⟨(R u32 Z1577 32),Z5539,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2339,Z6622,Z2339,Z2339⟩,⟨Z3427,(R Z7345 u89 89),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3697,(R Z7512 u89 89),(R Z191 u67 67)⟩,⟨(R u116 Z1025 116),Z4831,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5863,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2674 116),(R Z6836 u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z353,Z4002,(R Z7710 u89 89),Z353⟩,⟨Z1250,Z5081,Z1250,Z1250⟩,⟨(R u48 Z2050 48),Z6138,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u51 Z3007 51),(R Z6990 u89 89),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R Z612 u74 74),Z4290,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1452 96),Z5264,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2231,(R Z6405 u89 89),Z2231,Z2231⟩,⟨(R Z3260 u125 125),(R (R Z7127 u89 89) u125 125),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z766,Z4594,Z766,Z766⟩,⟨Z1624,Z5581,Z1624,Z1624⟩,⟨(R u48 Z2364 48),Z6704,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3460,(R Z7376 u125 125),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3763,Z7544,(R (R Z270 u2 2) u5 5)⟩,⟨(R u21 Z1101 21),Z4896,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1924,Z5966,Z1924,Z1924⟩,⟨(R u118 (R Z2781 u114 114) 118),Z6867,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z405,Z4066,(R Z7747 u125 125),Z405⟩,⟨(R u10 Z1327 10),Z5127,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨Z2113,Z6262,Z2113,Z2113⟩,⟨(R Z3047 u115 115),(R Z7032 u119 119),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z648,Z4374,Z648,Z648⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z5306,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨(R u112 Z2269 112),(R Z6446 u125 125),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3323,(R Z7168 u119 119),Z3323,Z3323⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4674,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1653 96),Z5649,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2405 48),(R Z6737 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3514,(R Z7407 u119 119),Z3514,Z3514⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39470 ok39470)
