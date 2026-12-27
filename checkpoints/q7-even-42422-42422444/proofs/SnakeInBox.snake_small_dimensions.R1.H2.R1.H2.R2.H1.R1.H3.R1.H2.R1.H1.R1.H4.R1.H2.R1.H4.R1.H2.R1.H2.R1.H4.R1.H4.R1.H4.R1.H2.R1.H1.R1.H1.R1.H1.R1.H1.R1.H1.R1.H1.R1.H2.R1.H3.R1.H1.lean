import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s14491 : Store4 := (node (node (node (node (node (lf 17314627594) (lf 8254890043) (lf 1585318752055656528) (lf 1143997876692082712)) (node (lf 113811198697611) (lf 12101460473106039095304) (lf 1675405039931916340) (lf 6420151563962208682000)) (node (lf 1286173) (lf 14027432081) (lf 1148555360443547838) (lf 130851414065166)) (node (lf 131403519221927) (lf 14564384921) (lf 3260747) (lf 2048122))) (node (node (lf 1188972293469110281) (lf 12685058205) (lf 1621361844068098088) (lf 963877533244899358)) (node (lf 10403111059) (lf 120410416455883) (lf 140204444672215) (lf 9298113862040845713436)) (node (lf 122606218043535) (lf 8929206032956583854226) (lf 3293449) (lf 111060741341206)) (node (lf 11879686313) (lf 121510733373595) (lf 3539297) (lf 137454523727976))) (node (node (lf 1812045835) (lf 17114325175) (lf 16913400012) (lf 900827140340645946)) (node (lf 1252047979033116695) (lf 14832738445) (lf 2056315) (lf 127552476479496)) (node (lf 100617059377319) (lf 65426781003799) (lf 3244315) (lf 108861986488346)) (node (lf 3825655831) (lf 8389369941) (lf 3277175) (lf 130857453863016))) (node (node (lf 112710479093893) (lf 1630403) (lf 16175194345) (lf 1144024264971190339)) (node (lf 1269787) (lf 131405532684431) (lf 16980599029) (lf 135249326424076)) (node (lf 15637815465) (lf 135804116066455) (lf 3277107) (lf 115459861659686)) (node (lf 1107989974287310998) (lf 6376054863) (lf 3383707) (lf 1107989974287310998)))) (node (node (node (lf 1204363) (lf 104466222637210) (lf 1810649) (lf 900827138327379996)) (node (lf 927837190414786698) (lf 119310502125705) (lf 1135043461982863540) (lf 6420178589958019465240)) (node (lf 103364630364300) (lf 1728595) (lf 3195139) (lf 84672461881366)) (node (lf 131404458745999) (lf 16711885001) (lf 3195219) (lf 135253218738246))) (node (node (lf 84122371432581) (lf 9298010295745849426076) (lf 132506789159081) (lf 900827139132686376)) (node (lf 5704491033) (lf 981897982156300482) (lf 1144050661371822294) (lf 6863008546213539004462)) (node (lf 999903581552427150) (lf 7852433491) (lf 3522833) (lf 134150485868566)) (node (lf 16174686353) (lf 122610245001371) (lf 3260771) (lf 137455329034356))) (node (node (lf 5033385995) (lf 1441185969646010416) (lf 138554572898476) (lf 954865381221621818)) (node (lf 819742003801809042) (lf 61028197523471) (lf 140204713140467) (lf 78074720927756)) (node (lf 1384489) (lf 119311441748167) (lf 3359007) (lf 135250265948186)) (node (lf 7986405415) (lf 8389369885) (lf 3187075) (lf 135255903092846))) (node (node (lf 7527046286980775231620) (lf 1468216364308684866) (lf 16175145169) (lf 963883583041880142)) (node (lf 10404369013426366930954) (lf 5436465229) (lf 1139548161054572732) (lf 91268994875406)) (node (lf 8560118009301034123400) (lf 9076770979996205891734) (lf 3350935) (lf 135251071254566)) (node (lf 3825639465) (lf 6375989279) (lf 878287698908119056) (lf 3825639465)))) (node (node (node (lf 9463472261) (lf 4094124085) (lf 876611) (lf 963877533110681628)) (node (lf 9346855575561) (lf 1044949476249747592) (lf 69827109511255) (lf 7600842268271616311320)) (node (lf 1302559) (lf 120410953392339) (lf 3260675) (lf 111060741341206)) (node (lf 1071961176664227982) (lf 67626341195803) (lf 3342675) (lf 130855440597066))) (node (node (lf 110511187435657) (lf 8523341871) (lf 136355079848104) (lf 954870335063883822)) (node (lf 151738242203676) (lf 981897982089117834) (lf 66528440393833) (lf 9372062984415078187066)) (node (lf 11544100996) (lf 134155184283858) (lf 3293461) (lf 91269800181786)) (node (lf 20535787574) (lf 138003407855771) (lf 3309929) (lf 134153707094086))) (node (node (lf 10403045515) (lf 1548473) (lf 140203907735759) (lf 1080966172667043898)) (node (lf 963870386419851410) (lf 114912858267791) (lf 1144052860663513306) (lf 111060070252556)) (node (lf 10920940896786848227336) (lf 135804250415255) (lf 3309863) (lf 111061815083046)) (node (lf 101717107859607) (lf 14832853149) (lf 3309947) (lf 8560235117180634153034))) (node (node (lf 43432789811215) (lf 963883583378350274) (lf 16846332147) (lf 1144030862041055299)) (node (lf 120407194820755) (lf 7583965261) (lf 14093884494345342271550) (lf 115458251046926)) (node (lf 1548461) (lf 5973401673) (lf 3162439) (lf 9224443984833743274022)) (node (lf 12416639129) (lf 17114587355) (lf 963877532305375248) (lf 12416639129)))) (node (node (node (lf 22541666230281) (lf 12685107381) (lf 1908841) (lf 878294296917508126)) (node (lf 936828446616682632) (lf 58829979639883) (lf 1684415537923153974) (lf 8855392002071987912728)) (node (lf 87421577519247) (lf 133605361344659) (lf 3350935) (lf 134150485868566)) (node (lf 11879702701) (lf 67626072629275) (lf 3408225) (lf 130855977467986))) (node (node (lf 900812294115631236) (lf 12819325087) (lf 16980517069) (lf 954870335600754742)) (node (lf 47832447000599) (lf 14832738507) (lf 1121531563521933528) (lf 84671522357256)) (node (lf 30239724216359) (lf 48934106488855) (lf 3293463) (lf 127553684439066)) (node (lf 16443220149) (lf 9224371956933029675162) (lf 3178869) (lf 130855977467986))) (node (node (lf 42333143965709) (lf 1597507) (lf 139654084812974) (lf 1144016568389754938)) (node (lf 101715094462601) (lf 131406606491851) (lf 2072701) (lf 135249326424076)) (node (lf 15637749927) (lf 118211661586583) (lf 3506479) (lf 134151559610406)) (node (lf 135802505322647) (lf 16980353229) (lf 3416479) (lf 135802505322647))) (node (node (lf 9961593097067841052682) (lf 1646665) (lf 16846315731) (lf 1144034160575987779)) (node (lf 6862900449933387776138) (lf 14027448521) (lf 140204578824415) (lf 137448483930126)) (node (lf 61026049777679) (lf 5973286937) (lf 3424585) (lf 1900648)) (node (lf 16711622837) (lf 14967038111) (lf 900827138058944536) (lf 16711622837))))) (node (node (node (node (lf 1138821) (lf 8254873627) (lf 1827037) (lf 711654507528044572)) (node (lf 113811198828687) (lf 128107132035271) (lf 1675407238955171892) (lf 7600743184681767469072)) (node (lf 1946378253) (lf 16174948553) (lf 1148555359906676926) (lf 134149948997646)) (node (lf 105015105872015) (lf 14564368585) (lf 3293515) (lf 111063962566726))) (node (node (lf 1188989885655154697) (lf 16980091061) (lf 1621361843598065704) (lf 1116979577060089886)) (node (lf 14161207443) (lf 113813212455051) (lf 140204444672183) (lf 7379517371482252951582)) (node (lf 999886538786652302) (lf 8929206034056095482002) (lf 3326217) (lf 115458787917846)) (node (lf 16174686381) (lf 138003542139035) (lf 3162467) (lf 135255903092846))) (node (node (lf 5033271307) (lf 12819226783) (lf 16913399980) (lf 918836583665786938)) (node (lf 118207768879251) (lf 990906280989769868) (lf 69827377979483) (lf 130851011411976)) (node (lf 11678318759) (lf 52232641372183) (lf 3277083) (lf 115459056353306)) (node (lf 4228309031) (lf 6241820701) (lf 3309943) (lf 135255500439656))) (node (node (lf 6346382602072256233604) (lf 1663171) (lf 16175194321) (lf 963882483530252364)) (node (lf 32437673631771) (lf 8781650092566125297862) (lf 139105067245789) (lf 137448349712396)) (node (lf 12416524425) (lf 9076798002144061571270) (lf 3309875) (lf 127554489745446)) (node (lf 1107986675685179542) (lf 8523604055) (lf 3539327) (lf 1107986675685179542)))) (node (node (node (lf 1597579) (lf 137451705696443) (lf 1810641) (lf 918841536836894748)) (node (lf 927837191354318991) (lf 128106595147913) (lf 1135041812513849524) (lf 7379409281792660979736)) (node (lf 120956816408716) (lf 1522263958689046594) (lf 3219847) (lf 91269531746326)) (node (lf 855780697969049742) (lf 14564270233) (lf 3227987) (lf 137452242026566))) (node (node (lf 92918464454789) (lf 1564735) (lf 136355549880520) (lf 954870334661230632)) (node (lf 5704687641) (lf 8043708269824413548682) (lf 1144050661371822262) (lf 9371783759039157452854)) (node (lf 12148121769) (lf 134705007206611) (lf 3178773) (lf 135249997512726)) (node (lf 3959873589) (lf 138003676356763) (lf 3309923) (lf 137455463252086))) (node (node (lf 9597722763) (lf 1564861) (lf 1957999) (lf 963872580610580538)) (node (lf 963857191877664914) (lf 114912858300615) (lf 139105067229403) (lf 84671790792716)) (node (lf 26940786663433) (lf 119311441748119) (lf 3490079) (lf 137449289236506)) (node (lf 7986405399) (lf 14832853205) (lf 3219847) (lf 135256305746036))) (node (node (lf 7527046286980976582788) (lf 1468220762355195970) (lf 16175145137) (lf 1144027563506122819)) (node (lf 10404369013426501148682) (lf 5436465225) (lf 2089087) (lf 1163278)) (node (lf 11879686285) (lf 9076798002144061472918) (lf 3473729) (lf 137450094542886)) (node (lf 3825541145) (lf 8523603999) (lf 878294295977984016) (lf 3825541145)))) (node (node (node (lf 1122437) (lf 4094124061) (lf 23757406274) (lf 1135014318951071772)) (node (lf 10035389090457605734408) (lf 1044953874296258696) (lf 66528440148023) (lf 7379517368183718068248)) (node (lf 17044242358287) (lf 133605092925651) (lf 3293443) (lf 115458787917846)) (node (lf 3288719401) (lf 67626072694859) (lf 3424599) (lf 134153975529546))) (node (node (lf 110512261177481) (lf 8523341855) (lf 8255299691) (lf 963877534318641198)) (node (lf 1237015) (lf 1495245659191222346) (lf 66528440393817) (lf 9298113888429124780108)) (node (lf 12080971908) (lf 134155184308437) (lf 3326229) (lf 1261594)) (node (lf 1482805) (lf 138003407790235) (lf 3342697) (lf 135253218738246))) (node (node (lf 13624270987) (lf 1548465) (lf 140203907735727) (lf 1116994970222878778)) (node (lf 1253401) (lf 122609439695047) (lf 1144052860663513274) (lf 115458116829196)) (node (lf 11879653543) (lf 122609976631495) (lf 3326247) (lf 115459861659686)) (node (lf 135802102669479) (lf 14832804045) (lf 3342715) (lf 9076743951245441122378))) (node (node (lf 43433863553039) (lf 113263121064130) (lf 16443662547) (lf 1144030866671910996)) (node (lf 102815008776331) (lf 5436448785) (lf 140204578889967) (lf 130851414065166)) (node (lf 1417357) (lf 5973401625) (lf 3211591) (lf 1622086)) (node (lf 16711622839) (lf 14967070879) (lf 1143993478645571600) (lf 16711622839)))) (node (node (node (lf 40133852274697) (lf 12685107373) (lf 66528037642313) (lf 837756396606275614)) (node (lf 936845489248256140) (lf 58829174300683) (lf 1684412239320891446) (lf 6715326497336932417564)) (node (lf 105014032031895) (lf 8929206034056162730178) (lf 3547567) (lf 135249997512726)) (node (lf 11879702697) (lf 121510733439179) (lf 3440993) (lf 134154512400466))) (node (node (lf 900812294652502148) (lf 17114325179) (lf 16980517037) (lf 963877534855512118)) (node (lf 47832447049751) (lf 121509793849485) (lf 1121531563521802424) (lf 8559982879317617229832)) (node (lf 161631296618535) (lf 52232641470535) (lf 3326231) (lf 130852219371546)) (node (lf 134153036562613) (lf 9224371956933029609626) (lf 3342709) (lf 134154512400466))) (node (node (lf 95117487743115) (lf 581699) (lf 131957436039342) (lf 954873085252239432)) (node (lf 118759605084310) (lf 131405532717199) (lf 1711436586065756252) (lf 137448349712396)) (node (lf 128104984289447) (lf 135804116164759) (lf 3522863) (lf 135251071254566)) (node (lf 135801968320663) (lf 14832738461) (lf 3441021) (lf 135801968320663))) (node (node (lf 9961593105863934074890) (lf 57729796874311) (lf 1126035163149394130) (lf 1144050653250650179)) (node (lf 8043492070650799079562) (lf 16174948559) (lf 140204578824383) (lf 108861181181966)) (node (lf 11142328850567662002190) (lf 14564384981) (lf 3457353) (lf 1949806)) (node (lf 12416524441) (lf 17114587343) (lf 963877532842246168) (lf 12416524441))))) (node (node (node (node (lf 1204357) (lf 138001394393243) (lf 1827033) (lf 878288799225069596)) (node (lf 783713206245908618) (lf 114912455614601) (lf 136905641074869) (lf 5829873772398985314328)) (node (lf 10478164998020038606860) (lf 14027399313) (lf 1148553160883421374) (lf 135249460641806)) (node (lf 131404458746023) (lf 16711885013) (lf 3342667) (lf 115462009143366))) (node (node (lf 1188989886728896521) (lf 16980091053) (lf 136905372803273) (lf 1144001175226966046)) (node (lf 14161240211) (lf 120410282221707) (lf 140204310421719) (lf 7600878300367170224158)) (node (lf 999903581552459926) (lf 1744981) (lf 3211535) (lf 127553416003606)) (node (lf 11879653521) (lf 122610245066955) (lf 3195235) (lf 137454926381166))) (node (node (lf 1812062219) (lf 17114325167) (lf 16107798700) (lf 918841538850160698)) (node (lf 100615985488019) (lf 1695823) (lf 13946297033705294348346) (lf 134149546344456)) (node (lf 12215189671) (lf 65426780905495) (lf 3391773) (lf 130852219371546)) (node (lf 4228309015) (lf 8389369933) (lf 3342711) (lf 137454523727976))) (node (node (lf 7527046280383705464964) (lf 1728707) (lf 16175194289) (lf 1135019269370642508)) (node (lf 32437539397643) (lf 8781650092566125297806) (lf 16980598973) (lf 82472901722126)) (node (lf 15637881001) (lf 8191327264458147414166) (lf 3326259) (lf 130853024677926)) (node (lf 1107989974220062870) (lf 6376054815) (lf 684626312694005776) (lf 1107989974220062870)))) (node (node (node (lf 1597587) (lf 137451571470490) (lf 1777873) (lf 927848736091652124)) (node (lf 927837191354310794) (lf 1044953874766045382) (lf 1135043461982617780) (lf 7600770210677578252312)) (node (lf 120958896808090) (lf 1522266157712302146) (lf 3227907) (lf 1228822)) (node (lf 1071953480082833550) (lf 16711884953) (lf 3277139) (lf 115462277578826))) (node (node (lf 110511187370117) (lf 4228341791) (lf 136355549880488) (lf 1135014319756378152)) (node (lf 151736094523416) (lf 927853687049044106) (lf 1117028513516011702) (lf 9150512902146787754038)) (node (lf 11611218053) (lf 120960776315090) (lf 3195157) (lf 137449020801046)) (node (lf 20535754804) (lf 138003407855819) (lf 3342691) (lf 111063962566726))) (node (node (lf 10403029131) (lf 1564857) (lf 69826572574827) (lf 963877535123947578)) (node (lf 963870386017198226) (lf 131405666967755) (lf 139105067229371) (lf 1146892)) (node (lf 57727112241161) (lf 135804250415303) (lf 3211559) (lf 9076843004048964386842)) (node (lf 65424633159703) (lf 14832853197) (lf 3244411) (lf 137455329034356))) (node (node (lf 1171471) (lf 1468220762757849154) (lf 1085498367650955440) (lf 963886881576763476)) (node (lf 120407194837147) (lf 5436465169) (lf 69827243729007) (lf 108861181181966)) (node (lf 1450157) (lf 9076798001593970114710) (lf 3522881) (lf 8781559997477323096102)) (node (lf 12416639157) (lf 14967070935) (lf 837748700024881168) (lf 12416639157)))) (node (node (node (lf 1155205) (lf 8389107771) (lf 1990851) (lf 1144000075715338268)) (node (lf 79724190736521) (lf 1044953874766045320) (lf 69826975031351) (lf 7600878297068635340824)) (node (lf 10551960982613777399822) (lf 133605361377491) (lf 3318163) (lf 127553416003606)) (node (lf 3288719377) (lf 50033349713947) (lf 3318163) (lf 135253487173706))) (node (node (lf 110512261243017) (lf 12819325111) (lf 7449960523) (lf 1135014320159031342)) (node (lf 30238650343447) (lf 14027432139) (lf 136905775554793) (lf 78074452492296)) (node (lf 12081004676) (lf 1761367) (lf 3211543) (lf 108861986488346)) (node (lf 958517) (lf 9224371956933029675210) (lf 3285391) (lf 127556905664586))) (node (node (lf 13624369291) (lf 1515697) (lf 132507191861423) (lf 1135009369000796218)) (node (lf 1677910025) (lf 131405532717255) (lf 1144052860663316666) (lf 130851279847436)) (node (lf 12416524455) (lf 122609976631447) (lf 3457321) (lf 127554489745446)) (node (lf 105015642742935) (lf 16980353237) (lf 3375485) (lf 9224471026222716846154))) (node (node (lf 43433863667727) (lf 117661167575234) (lf 16846348531) (lf 1135024766928781398)) (node (lf 120407194820747) (lf 5436416017) (lf 140204578889951) (lf 134149948997646)) (node (lf 1433647) (lf 5973385289) (lf 3293511) (lf 1654858)) (node (lf 12416622761) (lf 14967038159) (lf 837753098071392280) (lf 12416622761)))) (node (node (node (lf 40134926016521) (lf 12685107357) (lf 66527500509225) (lf 927848736225869854)) (node (lf 936845489248256136) (lf 58829979607051) (lf 1684415537855774774) (lf 7822338307344378200092)) (node (lf 122606218076311) (lf 8043744303020015894674) (lf 3178761) (lf 137449020801046)) (node (lf 11879702673) (lf 121510733439131) (lf 3473761) (lf 135254024044626))) (node (node (lf 1138699) (lf 12819292335) (lf 16174915757) (lf 1135014320695902262)) (node (lf 1252030385236410391) (lf 13758980237) (lf 1121531562716496056) (lf 1114120)) (node (lf 161631833489447) (lf 65426781003847) (lf 3375385) (lf 135250265948186)) (node (lf 1499191) (lf 1810525) (lf 3211639) (lf 135254024044626))) (node (node (lf 86321394720901) (lf 614467) (lf 139654017433774) (lf 963880284506996808)) (node (lf 972878684850667656) (lf 131406606491847) (lf 14020088513050675216444) (lf 111060070252556)) (node (lf 128105521160359) (lf 135804653068487) (lf 3162419) (lf 137450094542886)) (node (lf 855785096552431766) (lf 16980353181) (lf 3506557) (lf 855785096552431766))) (node (node (lf 113809185431691) (lf 57729259986953) (lf 2007157) (lf 1144052856904466556)) (node (lf 8043618171440365453450) (lf 14027432137) (lf 140204578693311) (lf 111060204470286)) (node (lf 91277957943850287122137102) (lf 14564384969) (lf 3195211) (lf 1998964)) (node (lf 16711622809) (lf 14966972575) (lf 1116976278525206552) (lf 16711622809))))) (node (node (node (node (lf 1597573) (lf 138001528610971) (lf 1827025) (lf 878304192388087836)) (node (lf 927828394321764490) (lf 128107668906183) (lf 1135043461982863572) (lf 6715317487938654404632)) (node (lf 121508719730843) (lf 16174948497) (lf 3162371) (lf 137448483930126)) (node (lf 131403384938639) (lf 14564368537) (lf 3457357) (lf 134153707094086))) (node (node (lf 1188989886728962057) (lf 16980091037) (lf 136905372803241) (lf 878297596123529256)) (node (lf 115459056910483) (lf 120410416439435) (lf 140204310421687) (lf 9297978755151535980574)) (node (lf 999903581552459918) (lf 6241820755) (lf 3244303) (lf 130851950936086)) (node (lf 16174686377) (lf 138003676356811) (lf 3228003) (lf 135256305746036))) (node (node (lf 5033287691) (lf 17114325151) (lf 16913105068) (lf 927848738104918074)) (node (lf 118209782210711) (lf 43435743043599) (lf 13946306040904549089338) (lf 135249057988616)) (node (lf 12215238823) (lf 103367511432038939215151126) (lf 3490077) (lf 134150754304026)) (node (lf 3691307031) (lf 6241755165) (lf 3449251) (lf 134156391448686))) (node (node (lf 7527046286980976582794) (lf 47834058006599) (lf 132507192074417) (lf 1144026463994478659)) (node (lf 50031738724379) (lf 8781650092566125265038) (lf 16980549821) (lf 84671925010446)) (node (lf 15637749897) (lf 9076798002144061571222) (lf 3359031) (lf 134151559610406)) (node (lf 3825655849) (lf 8523604047) (lf 878285499884830736) (lf 3825655849)))) (node (node (node (lf 106662426919044) (lf 137451705688218) (lf 122060556402896) (lf 954870333855924252)) (node (lf 1187857) (lf 972891882211819656) (lf 2023543) (lf 9297870665461944008728)) (node (lf 120958896808076) (lf 1522266157846519874) (lf 3252619) (lf 108861718052886)) (node (lf 1071961176731410574) (lf 1794139) (lf 3293523) (lf 127556905664586))) (node (node (lf 110512261111941) (lf 4228243487) (lf 131957033337000) (lf 837765192699297838)) (node (lf 151738242203672) (lf 981896882577490058) (lf 1144050111280234678) (lf 9371909862027747311674)) (node (lf 12081004712) (lf 134154915848402) (lf 3277077) (lf 91269800181786)) (node (lf 20535787572) (lf 120410684874907) (lf 3211625) (lf 115462009143366))) (node (node (lf 13624254603) (lf 1564849) (lf 69826572574767) (lf 981886979388497978)) (node (lf 963870386419859607) (lf 131405666967751) (lf 140204578857179) (lf 108861046964236)) (node (lf 57727649128457) (lf 119311441649815) (lf 3260711) (lf 1359910)) (node (lf 93696104730989123407757334) (lf 16980353243) (lf 3277179) (lf 137455463252086))) (node (node (lf 25840603766799) (lf 118211393167559) (lf 16577896691) (lf 1135023667417153620)) (node (lf 120407060603027) (lf 5436448841) (lf 14093884496544902398014) (lf 111060204470286)) (node (lf 12684992653) (lf 1777753) (lf 3547567) (lf 9224281855247157641254)) (node (lf 12416639145) (lf 14967070927) (lf 954870333050617872) (lf 12416639145)))) (node (node (node (lf 1122313) (lf 8389107741) (lf 1982658) (lf 1144021518205829148)) (node (lf 97316511015053) (lf 1663051) (lf 1684415537923154006) (lf 9297978751853001097240)) (node (lf 10551960982613777367054) (lf 133605092909203) (lf 3326211) (lf 130851950936086)) (node (lf 3288670225) (lf 67626072694811) (lf 3375457) (lf 137452510462026))) (node (node (lf 756688309946753156) (lf 12819325103) (lf 8255266891) (lf 1144013269854871604)) (node (lf 47830836387863) (lf 114912724082829) (lf 136905641238745) (lf 82472499068936)) (node (lf 1368103) (lf 48934106587207) (lf 3277079) (lf 111061009776666)) (node (lf 16443187381) (lf 8191345281055680184474) (lf 3482023) (lf 127557442535506))) (node (node (lf 1155085) (lf 104466222612656) (lf 139654084813006) (lf 1135014320964337722)) (node (lf 10330573028832560988168) (lf 113813078204559) (lf 1135045111048782010) (lf 134149814779916)) (node (lf 11342766217) (lf 135804116164807) (lf 3457327) (lf 130853024677926)) (node (lf 135802505322663) (lf 14832803997) (lf 3391869) (lf 135802505322663))) (node (node (lf 9961448981879765196810) (lf 117661570228418) (lf 16577880275) (lf 1144031966183538774)) (node (lf 120409073901723) (lf 14027448525) (lf 140204578889919) (lf 135249460641806)) (node (lf 26941189316623) (lf 8120901705) (lf 3342663) (lf 1720402)) (node (lf 12416622745) (lf 17114587351) (lf 878304192119652376) (lf 12416622745)))) (node (node (node (lf 40134926082057) (lf 12685058221) (lf 1621361844068098120) (lf 954870333990141982)) (node (lf 936845489248239752) (lf 99740291233317385788735498) (lf 140204444672243) (lf 9298077833243826683932)) (node (lf 105014032031887) (lf 8929188018558074372242) (lf 3211529) (lf 108861718052886)) (node (lf 16174686383) (lf 138003542139083) (lf 3514795) (lf 137453047332946))) (node (node (lf 1006739467) (lf 12819292319) (lf 16980222125) (lf 900822184887869498)) (node (lf 1252047979033067543) (lf 14027432077) (lf 1121530463204868280) (lf 108860778528776)) (node (lf 161631833538599) (lf 47834326425623) (lf 3424537) (lf 137449289236506)) (node (lf 3825655847) (lf 6241820749) (lf 3252619) (lf 137453047332946))) (node (node (lf 112709673787525) (lf 680003) (lf 1974385) (lf 1135017070347386952)) (node (lf 118759605084296) (lf 122609439662223) (lf 1711436586065559612) (lf 115458116829196)) (node (lf 11879653513) (lf 122609976533143) (lf 3195187) (lf 111061815083046)) (node (lf 1107989974287311014) (lf 1826911) (lf 3359103) (lf 1107989974287311014))) (node (node (lf 113810124955787) (lf 12101532535098593321030) (lf 68727329169461) (lf 5829855753602429288464)) (node (lf 8043618172539877081226) (lf 16174948557) (lf 1148555360443678942) (lf 115458251046926)) (node (lf 97318524477583) (lf 16711885015) (lf 3244363) (lf 2015350)) (node (lf 1531963) (lf 17114587295) (lf 1135014318682636312) (lf 1531963))))))
set_option maxRecDepth 524288 in
private def p14491 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x834125820e8927124c35848c5807e144a277c565035d08ce1f5823309dd1a6e29b80bc8d0f1a6c05b8686918702941d880fa8847052421145dd802a1772460c14d027520ce0288832917f0d64191407b8a4a01ea032c01100c922f6024829e91771f9c2b081ac9173014c04648b78a9a1fca45ac25b0a2922ce02a83af055d16be0e585ae8a8b085c02cc0590a8922c60098157007522be0098157026122b613288ab88ee105a454c265082d21ae0a4886a892f12c424b48a78aa61562452c263082d228e2cf84c6818b031409248a184c2105a44fc5d70a2d017602880f900ba021244ec393061d17062e087e69103097c440489b838e1f9244cc7dd0279225e2918576912b055c0a14893809e0af4156489183e612f2447c003013602640d2803a87770f2c1dd488d8486049a445c03503f6037a444c47907620294190442189621082443c19d013d221614a840706cd220e19e826c91030d04423487f81a2032443ec38101bd21ee1c7810101f921e60e4813c90ef0ec4052885890eb094c12a81ba90e7072c0d845dd84ca17722efc2650bbd21c6092808c90df087c0cc825690db07240d6486b836604ca434c1c910cf04f40a488550265219619e826a90c70bec139486182b2050a2e3c1f502d116562e3859490bf06a4044485d82ca06dc0994831802a1f8a035c167051610ba033c06b0006019a126c4d709a6090441841e5802200ea0f1c1e5049a078a42dc14d027915ee2bd859890b311e41914097812e018a0aec15d10af07440a24855836606b2429c29f0afe0c32428c3290615213e40580c0909b0e3c187441d8936107409e484b84fa09aa424c4b10901211e06a8845817e14dc3fe48438a26158c0d648418232021241fc1ef03c11a461028690902306b4055830a8feb06d40d647f186020272348c20704ad17861ee8227021d173e27c8456830306040a981428b970b1c3f045c9853e171e19a82c504ed16e60c381428b6f0ca40da85b586161fd40d644e388e2138c26b45af8ae616f424d45ab84c2204a2abc5570491168613085a088ff11fc0d74535835a14d405f45a1802a17822cac395061d15be132881080e701cc348456980aa173a140c2ef050109ae12d826a853f097414f455b8ade156a000c569000115962b485648a7715a429d45338ad214ca291c5690a4514e62ca85388a63165429845218b2a14822c3c5b70b0d155e2db85568b27171c2c945798b8e15e22a1c5b50a8514be2da852e8b3b172c2d7451f8b96147a2cdc5c90b71104e2d584128803168420045998b3a10022b5c59b0801145e2cc8400849315ac12440018a2e0002185c25f06150c3e12f830e84db096c13642ad84c60ab218fc265063d0c76132831c8637099418d427584c209d2139c26104e50c8613283208647099419142a984c60aa2158c26305610aae13182aa855f098c15740ef87a203ba2b6c24908021fc42b648338232021a40cc2e104ed0196025809500c917460508119103106460288832831b063412781908b07131c2e88582907b00442f042698fbe09a241dc34504d920e6258849a8b9f0ebc15845c18b6a17022cfc5b50b9d156612d82688a9705ec2a5859f0ab120de050811901a11f8612d87e0906b153409e4833823202322d6c5ad082520c61f88504905f0fdc1b14293860e06a404e429185221034149482d85fa20ae1e6840e90530c1404d44df842e137a410c2f9081d0a061ba82808bbb013441045478bba167c2a3482788de105a412c26105ae0ac23ecc261014611cc3ec481d80a220722aac5b70aa91786050804d001d14fe2e3853e8acf17842b345458a8a0412411c053001d15262f085488b7b172c2de405b80b6003a294c08f0049146e28d85288b47168c2094821814a003a2bdc5b70af5207e00a800e903b028400745d980aa003a2ebc5d90bad206e2398416805f00bc007481980a203fa2c6c30f0a2300042c685b50a21205e08c80fa8a3b172428e481586b209da2efc0a500a2003a13bc26104ed165e110810c89df100427785df0b2d03be11080ef02191a2611a825680e701cc0388688902711c420b46918d1a01bc3484811863a0c7c23c83ba901f098400747f18a36168229ac7f10a69151620085450bb216622efc5e10bbd203615083b69017172c29a45bf871212f22a0c5bf0a81202623a8416900f0e0c17e8294900b08d410447f98ff214d22c5c38b01b915fe2bf858a8ba316542e8480384c61b72293c5bf0a4d173627984ae84e3098413845a58b7e17322bac00b04ed15ce2d284128a6f16d429b45538b2a15d228cc5190aa5142e285825b0ae609b23fdc25f0ff514962e5852490030d6406847ff8aea16542a847fd8a2200023fdc26d061e15cc3fcc5cb0b1115fe2df857e8a0f141c000430d84be0c32295c5c90a5503a6020810301d1163e2ca858e8b53104c18685a90fef16d42c6454d882615342e585a48feb163c2ca85628fe705e409f47f18b96157a3f7c1c90fcb104c3f281b08fdb040c05847eb835a157c285854d02791fa60e481b08fcf16a420947e58b5215862da85608a1f143c14f450d8a1a0002287c50f0afd1f763ee854c8a2b104c2d585138a2a144c00047e38096003a3f0c26d0fbf15cc3eec50b0a13142400047db8b9615ca287c50f0b4f169c20947d986b20c8a3ebc5cb0a99) (q (ReplayFast.packedGroup 6 0xce1708819030e00cc139837d059e0a524dfc4350e2d26f621b871c8ba7118421744c78ba6131a244c4e1091126ee49b82310fd706cc0a487ea8f3310d43cc49b1848e1412244c48b091225544d849a988c226a24d7c4e1135e25024dcc28904e1259e270848a8997132c22347f383921fca218c7dd0fe50cc606a80be818710c419881670186259a4dbc58f113926d63ae84330ead26ce3cb84330f210e8616582d3081e0ae41d082ae93630e141964999808a044c29b87fc9323011408989990ff9245e4c884a88a6f14dc06048f9861e0e3c15548af896a12a2218c1670516259c06d8430912b23e444a8157115e05140998199047a245c12b491190c2056409989110261269e48b886e91e312b425488f104ed15362a689a6935f13444d6c23b0a0926ae02386f093530b840c3845a934f071c45d886b0279269626c81b3091515762ae859b1091268e0e38842934306d445d499f886a16b2057c0d5015d267616f82d1081d266e1d982ae818f154409e403390320b840c388f70b72031c01982729333150c075499788b208f40c54995838e1fca4c9c2030f15264625688f1848223c24c7c1cb09390d361a682748b97248c16b82730b9609da2ccc27d01aa053401345878b0e16624c6c71901461e6a4c5c70d01461dda4c4c2c50119039607281ae8fbf096c3ef896e930b034c4c2498780821cca4c2c279007520a629887ec8a4b14ac2ae4037806e20a401d40e7808a039a03cc52500f1260e2b181ae93030ecc158497f808a1452427c84f0abd25f604a806292f7055c2dc4879829221e24bcc5770b2221324bbc0d3015d25d613e877892e7076c0a24971836a02ba2e9c5650ba5039e00080e70b220c32171c40308160b8a136c33f04d9142e19f850b1231090e121812492df0cfc135496d86f60cb24b5c3ef077525a61ac82748fe30ac415683ed079a0ee215bc2d3056d01a603187f100d1259e002828b00750cce1bd833292cb0ab41f783b881df03bc03442bb8aee09aa15bc2b7057524a61698928907f051c41f81428b5f12c42d74963851209d2493c40b124e23fa4b0c6ef086a1bca4afc2b11286235a4aec4f309a10b3e167846308b5256e1a48959850e09d24abc287069e09d24aac3cb07a60aba4a9c0490001254616a8276920f0b541588907055924c60698026909b09b4162884d056123a61d688d5041e0ac2198c28b04e90cbe1988409065d0aee15d840e8b9723a415841e7808e172a0e7c1e7039d24b612d8000917f07bc4984411807e104241dc25b107513761e484dc87cf0f841f345cd814622fa2d4c4750b99137e1e484de86db0fec1b64567848e24b206dc1fd01b515561c78335064514f6230842c89d306e409744a5865216a224ac34504d510060ed814686e70f3c2744231802a05cc0984141833608f40a0818a839f08c41b980b9092a04e406b81cf0ace14f2049c01b05ea024c2004249894a105a0cbc479082d054622a82e48033065c00c81eb049215540a8494f88c21162468c2db05611276276849c8b27013c15e82ae8ad7059c098451b896a10b2049c51b0206024a1a3c56b0b260d1a2c1c4350092080c1cc88d109da160a4a6c92b081d138e1e684e292972514485436587da0d924a4c1f703cb0e1c06f409d8136079404e4947808a00024a2c27505f209da4a1c2af05ee0ac24a0c47109c2135a46cc2fb08d9039e3fe852f0ac202c407381ae902f001400188168ad3098c2b4420f85ee11e4107847910b22364190493f86ae09da3f1c0110fc516a612f85a88a17142c2c4493d89e6115a2dbc33f038e16da3ffc7ff0ab124ee25a848889bb085c26e491783ea245a49cc21f0446111a49bc01502e604d249ac0510232174405083d181f20f440874933851609ca498c1ed02650db6130826308a20bec171436986da10141b443e787d20f9c31082470ced045e037822f022d24be17983bf0ad524b61ff812892570e0c1bd827492530d4c13b49278806102c172492582e205b412b416b82d605bc12b492380a60b5c156486391f6218c2364921833e238447d8272923f23ec23683070071247616d82ac923714740124919867e0c2a48bc1ed028924360098157115e22540c08133030a2434437491583aa051a489c1570026218409988af1223051411e81ed10dd2436009890d121f07c40a2490d806e20a4458490b852a09d2281c2410a0507ce0ac81f3028924261208500920f09cc13b88e987da23a2429c39310a524161c9830c92070f6c0874901826a07d409841638026058c09948fd84e609dc17e88fc91ff09cc13b88fd86fa0a5247dc30308d923e6009815711e923de0c3814691eb04c410f813286c30d8406648f382b2051225fc4ab095e0dfc25f48f187f6140a477c27d11db0354013457f872615fa445c38b111523ae1d6885891d30df4416457f853e15fc18748e787fa0ffc22e48e58732131a471c33f0ff5238617d8455033e11b246fc2ff08d91046208850891bb0fe409148db8a7615da46cc37b11af0fd420748d5875a0aba469c23907e603dc09248d1886e0e6414f450f84ba143a44cc1c71131233e1bf84bc919b028c1ad8477063d031e045808907f2031c11f80510249232e1c681fd01bd036e1c680da91930d8413b48c7875a11e4157800906411ac6230845a841f0f341e98320841b) (ReplayFast.packedGroup 6 0x110c17f8471090e13d40eb859f08c212dc41589ae83af204c2708471090e259c0fc81d71026001c09841d784ca271c270844305fe11c40d381b908da095c27d84d30ac21a440eb428d87120a3227ac9c709c2110c17f8471090e259c0fc84f9080a13d425784bc89f3204c00384e1088611c42438427026101ce03986830cfe01d434044f5880a13e20ebc2ff04120eac0eb823708b90eae1e683ef101902ee1c680db01a20fcc20740b9875602ec05c868d0d161a1427a868e87571a1c34e83e5016e1a4c34a83ab0d2d1a7635286a30d4e13d61f083ab85d6137a14ec3ab03af0a74236415b89c211c40ad83ab07e2134c10c880482b707e420285611282090427a81ed1122077c235815b085d074e0eb81d304ad131e26388728c4f0eb4154461986ae0b4c41082748a2f014c48343c988ee0c8a077c04f002a03bc00743c784fa229c2ad426984b609a2121c0870486022217ac2f50a2d0f161e283c707820f0c34f43c7878a1a741e486b2878b0efc1e283c70d4117ae10284d2803b007400f85e689f313d427c84bd04aa11b2037c6190bd601bc31341fd871a07f425e44dd90ea04ba082c4dd0209259e23889669093232c066456188e227622adc25b082513662ad884881d3010407442bf82e60afc4e3447f89b21fdc2b0847509e62574269838f03fe11fc18645d193da0c8a10ec8170ba2087408748558ac22152296c51f0a59290e06688cb0959171621b82c70afd14ee29d85c4934f05140998143134e04c248ac183122912560e58494812f012c04b4a4186a2037a03cc03f012201e4284482580a6209251fc005147b0d5c51dc323129b0c7c13b894507de0f2c4a64a398866104a179c40d08120b0a0f6c21903d9016617980588a8b0ba42a2473984fa1ce225dc389097528de4e78416946b001448848678aa2158c43345118a220c2a519c395061a012412f85108abb06d42ae886c8a4b06b429280ae8317092c129818a87fb0ff42b44a3181fe03ec10e8902945f072442d4a27927204d2267c39f099e103c1818456912f225c01347a981f6289c07e445b88b6140422b459b886e1ea2240c4810ab7166c2d144f1875a0c82092c247024907be0d381ef04ad04a60948127042f02842ec417d89e2156c0be41058792085c0824a2d881a0dfc13a82e69457092c129818e8a0309142804a038092010436848fb9406241a26fc3c9113e137a214c1a7085223ea514c4250b7d24be25b840e8af30fcc0934281925e15e41404a27847204a2092c3ff0249205e40b881c944b0bf42074a23871a07f425d4a2186a6028c3ec83f30195287e10c823704ad269e11e89a690cb118422b454184b615044324a1d92860d6448382d705a60c744aa89f29147228c3f348218712208250bc1190191231646281268a8f151c3be496b8f0222de10187328a8f0ca43bb44dd8a8e137241cc45109a120461f782768b63032c0688387142d162608c80ca841703ec10e820a87bb10cc45b42278abe1624408410d87ba089c086405b863e25ac191401184c200442b581670186016c145c28b007115fe1c9850e889b011c163857e8847002404444218b8616c42588423089a108420f814904f2051413a81bd066a20e2211c4b10b8616c424b8499066a06f413a814504f2108a1eac2d305aa103c1ea8441088e068c47d48d180a6234250dc119106e28660658a1783e2037a045c23d0115284e12d8a12942b144c2b18872942700044bc4a1191d60eb400482b0941f11e418d4a0d81aa1ff429780ac8ad7004c2b5409386f2024a48ec0531239282e1a0858c9413044c27686248aff10dc2bf47dd84b61f7409d458d84be16322a0c7db0ae503a607485410a190aee12d80010575281e1a287e0940b170441c4a038016105a500c265032d27fe003841693fb0b1c2ac495d88ea25720d0c1a102d127ee13a827307ea0d9a46dc8db04d527e61c08387063d27de0d2809e891704ac24549f586f60f5420748c5847e033409145d984c61762183c04f001d07760a181dc81370c1c04d40c7918a031a344c221021d0cae19589f0822b08bc08a41ed83da1a2220ec5bd0fae1f6c19e81c9083a21920c2c185122927ce4a682e693db25544f647618ec20ca43b345e383ee03222adc55b0bc5026e0d4809a93e311cc1904495835a157c3ed849493df08f40cf82568b9f0e2425c42dd85ba173a4f6c37b12bd09a613e826893d70f2c188896c93d30fb420749e7825610ba4f2c3030881278e3bd81790e9d26461cb8990886300fc21849e185ae26024cfc25d133d0e8602a83a093bf096c289495384ba254a02ec00500b927761318196933701544cd498180aa26023f5c1350fd604c24edc405076d086e10d820893b3138426849d784c6209a4ddc1c713752756131881293a7098440449d182ce004c09949cf800e24424e6c2631011272e2ba82b09047098c41149c985ae09da2e5c0530b9524ee237893a938f1384223442b88c210aa077c005001203ba244c4710911271606980ce91c71464434429d849e082214cc33f05320a6c14e88e285331f8414c858c90cf071c43349c380861b3a4d2c049072a16322cfc46f096a121a262c5610b3e06bc4d284c49383059c118478b8f1610dc3c148bd80861b2a077c593057a05cc07789368b2b0fdc27f42cf872a16442c285951179))) (q (q (ReplayFast.packedGroup 6 0xbf612d877285eb097c1a48776850f0cc43fc8850809f251414382748073145c04980390f020bd43998397120e013c17e89508607282c3bf42fd866a1bac366803f0b190bd602a890685d70c3c3fc833085ab129c48441e1874a0782049c77700720b54139895106fa0d5c1a982dd05520e6c049840e85bb0ae415a840e81270c0c22d4039812600e204bc5bd0b3a12c424b841f09d6117c22b403985aa09cc4a8837d1302145c47d82eb05520bf415c840f052a0b7404b83f708721354076803885d70b54139895106fa0e9c267424984e609dc1af8a2481270b54358886508c2024c124850111f6132422082b5057209cc143c287081d092616a886504c609244a8409385aa024c1f889ca85d3054c0aa8256859f25541c1840e853b0ccc1eb80fc851b0cd441b4281867a0ca405a427f80aa0294474424d867a25e2123c33f01810916028808c84730c0404c423784c60c1a119c4b10b821262115c943055e0ae42074227931e170c2de8539044e02fa073c32904be039a10fc2d9081d086e0fd890e842b0b3c10184ee84130e5425241fd92a60b3a0f7c7fd0a5e02ba0f5c9e30dd507861cd840e83bb0c940038546839f119c216416581ae05940b082568353002406640c5847e03120d1c6cb04061b6a0cac0a31439062e1c48a2c82fb0ca42ae415b8142286a095c25f1321049621b8852822f25ec48640ef84c603ba084c46f115d041623c84f081ef02842c440ed80262252071c2e104e5036e23b8a3e81af06e4273893a817724840a140b984fa053444b884a816b097c288409d877e15ec13f409787ea0fdc22e409387ea0fdc22b407389e612fa037c37d060a103a02cc375050100e611b818b041100761fb89ac803308dc43740079026259c04b821f08e2138424381f904c6098413280ed0032007401c8007066a0164127821a80b307e4238825703da08ec2b084af097a10244ed403989ae134c1f883b70812102c1e684bd088213cc0d1846c803b0a3417e89e4800f025c07680070472086a003c01908e213844b3848703f2025c0768007043e13040b9812b003a042422083c50346095c0f68a1f045608ec2b0838f00b2232c0fe891f0072123c225845d01360b14036806f0ce618e430f86310c560fac09c819302f901be03786050c12185c305837505de08ca037c26504c201bc081826504b2200c4d286de80df1d0c3fd874080b3003423884e1090e03241b2866d0c2202a42fd401d83f205cc1328263003a158411d8924803b0f341db8407058500664b38097043e11c4270848703f204140d18257045610942138461087a12dc2cf8419001603b4132800d04c211f426082310212007426b84d3049a0fc41b680f7105e26c404680d10136036c037809d003217dc32b86470c82181c322837905d2137a00cc0190bde179c05485e880330f1400c85d709b6197c31a86130cca17fc1b881950426024c02c4019803201cc10a865e813b0f9c1f2861c803301cc31480190bf101ce1b882f480df0f1431086630cea19b433485f10cba193430883e901c60dd42a2401d812e041421e84e101da259c10f8471090e109c1188109078a07e40d18257084a11a423084b70b3e0994006826308fa130411d823903da08dc2b080b5076e0f7c1f683ef01a202ec043809d003a136c2ea85db0a9214fc03786210c6618ec2f880730bf502d6132800d04c2098c0fc840305c60d8c04380d10136036c00e84db0baa176c2a4853f00de1884319863b0be219dc2fd83eb00e702d408b406f80de196c30480a90bf101be1b880b90dca01cc037801f03d6035a00ec65f0cfa18d4316863d0cea17fc00e81ce820b11c42708967090e07e404b82630882122c4928231085e0bf416183cd09c608ec2b040ed92ce025c09580ec81ef091443740ed88e21384243896703f2025c10f80ed088203dc082800d0016249411889030476091c07c410584c6138423884d30ac2081c1e6816b058503de2708471090e259c0fc8097043e03b407b84d3040e249207bc44105fa10340fc892503f213dc4f384bc81db138423881a30d22095c26b84d309f613f427b83a301da103423484bc81db24bc236409788e21384243847d0982271c22182ff1026098c130826506d2056c07b836d07fe025c26b84e30586103c1db805706de0e341c480e101da0494082866f015217fa092c60f0c261844304860d0782136c1f082eb113d025e0ad89c71026098c13280f7048e0ffc2708443012e11c424382ff04c20da4006800712ce07e410c825708d611940d381a9051a26c401c84a3109103de270847109a615841e683f301ee0eda04bc15b09c211c404b84d311a6158204bc15b1026002c270844308e2121c4b381f906da04942b380970d22067c42f409792ce056c123847109c2121c0fc8567138e110c17f881304c6138c1618007024a135c0768097033b06e412b415b88e2138424389c708860bfc409826104ca0da4006896703f2056c0ce81dd09a6090425181e083bb086411a89ef03de07720adc2ff09c211c406880cb071a056c2698561043207b41e6846b08ca0a74207415b83f209042518a291122056c230850486d30dfc0eb8561094220ba0ebc3cd13d1067623884e1090e204c1b281d6810f002c0468087033a287a1b2c26504c20da41bf8365094215820ebc9c709c2) (ReplayFast.packedGroup 6 0x6c00042cb80361f9215bc01b0fdd0ace02189de8557006c289427386b209ca12cc25904e90a2e1ac85cd014625320ebc0cd029224c205cc1d70939026e19f81c70b6901f619f80b880d7006c0e488430a2606cc2a8887902650046009816712660044035828b00fa026a06bc0d702ca095c235851a854f006c41a42a1803622ea05cc0d501710a1600d848084e711cc051894d0fb1096612c827284bf11dc51e425d86b2028c18e420b841603fa12dc3d101fd09661a4899c84870fec27f412384061b9a05bc8c50195026623b832113da0f22049c27d0ffe2302038c01b0a2901be142840e8037097400d8774809f0d6405181048037097c3bb804f05fa01bc04980710036090a049c9c905ae014c18882aa80e3013c459809300e225ac1b6409385fa006c13b801b00de097c17e8093009e0b2c169818d04ea24ac16783d500062442037c04f05fa01bc156801b0ae901be02788b3118e25ac02788c704b20e9412f82fd01260e6c16581e10692048c27f88b300de0d241b78071009e097c10686490c5e190c3258659077e22341f1861b12b6062c13a88e10ca60e2c04c84910bea0bc405b834684b3013c157800900360c7210fc2cd043d08962228441044a0dca038c25b0ee60d94038844b009e096449181ea84b30964038844b02ea050c00d842904e909661b28071009e0964227830513ba22cc04c4259854e0bf41b28071089605d4027892304b207ac18282d3028e11e445982d512d60a82153c36500e2112c0ba82a703d60bf412c814705a6006c1828a3b13ba02944b5820d0a061962153c365009e096c49187728543083432c407184ba01c43ba426f8146200212cc01b04ed01be16b89c9102a01ba038c0710ef5090e46a800911d508ae15682af059a0782082ca1901a1017e23b8320809f0974027877480570694180805f0056027a027c04f003609dc17e40a989da131a04cc96b041a1942027c2fd05420a8c18281950036041426082d304be024c04c80a90812048c02789590e49048e23b8619122d013e204804f098213fc4b187c10d821f0c27682750716035430040a985420a8c182810509820b4c12f809305ee006c20783d3063a0c6c052847709fe08aa04cc2f700361064091890b02460a841518305032a0414169825f01260bdc00d824301320964393841909820c6c23b847304ea13fc39585cf0e5213b405440998832097c04980990d86096418d847708e609d43e485cf0f8e03541c584b10bf909661c182748133102426082d705a6097c049827513e60e2c18d847709fe164c04c40a9896219ea04cc0990152096427686e084b302a427686c701220d7a054c0a90c01090e16b86ea8247006c169896305b9041616b82d304be024c15182a100360414182819513ba256c0c5892b0f8a0c7418d80a508ee11cc3a581230565041615b801b05420a8c16982f7081e0f6c1e9830505ae0b4c18e8195141e029439687070dc61d2c09181048473264c39a4237802a08da037c053048601bc139422b855e0f644b5820d0cb21954261864e820b044c08241d78b8614e419841058206180a038c25b00721dca00ec243013e221c127887080370d9400d801d00e2001c2b083ad073e25b200ec01b05fa0d9401c82f507ee0b7418283570c4e11e41d688c7003a0b2c4fa84d680e30bd417e836504be01c416e83530eed01c603883650666006c17e832f0c4e11e41d682cb13ea1342038c3650036097c463877680370bd41b282fd060a0d4c16e801b05520c5412c841680370bd417e836500e20c141a9810500120d6416e892311ba00e41ab859500361064165826f054e103c1de832b0972075c159822b0f921c9c38082390f8d0ace3e787cd0e5a1c1c11cc4b10226188a115c22b09da1dfa115c25d0cce198433c867b05de0e441bb82b283af1d243a5874506d21d1a082c2dd04560c1c156407180aa01c404ec05507420ab2038c2b9056a075c4af401b860a006c17e805988e6228200dc2fd06ca00e411c848f00e2165404e83171142034c1b2859305fa0bd41a982dd12460aa4137822b0596223c00483591166237412d831312d60834082863f0c92196432185ed07d6006c02c431785fa027418a88a0860f0b2c0f0409d84720bf4247809c84730bf412f823906ae1dda11cc36505fa0bd411c82dd1246097c3de870506b222cc39588dd11421d2418b83130226041211cc2fd04be0d741a987bc80e30bf42478071013b11ec450407180e20bf41b28039091e165417a835906a61cb4394872705ba13b449188b306e2237445084b3013901c617e83650072123c2ca82f5066a02cc038835305ba248c45988dd04720d9c0e5830686e31804511867a86cf02cc03884b306e108e63a387c70f9a2824381407185fa0d9401c848f0b2a0bd412f87b90f7e1edc1b384ed05a60fe419986250b96224c499866b04721bfc03885f286e302cc17e83650072123c2ca82f506a60b7449188b311ba228404ec36505ea0bf41a982dd1166096c18b8313062a0aa4137810512d6083431f86490cb2190c17783eb01390db6106862e8567161c159436989da106425884b90cf50d9612e877486bf03542f2433387da0fd41544105820a08344b5861a861f249451382e8815319c405580a90c6e1a2430a4307817e14ec24d42f585ea0bf2182c25f0eed)) (q (ReplayFast.packedGroup 6 0x1e443cb873709da01ba071ca01088207241538071029208c421240e190ee22240ca833505060f5c0ff88c310e6044442740c181521d3a04bc20d00df080c35540598b2a090c13b401d81b6007440c8335007202a40f183e900b203040bc81c701c6173c01c806f0f4e1eac3ca8437066501be1708819066a038c13c8039089601b40378123007203840e384b1012e1ab42af8311035a0a6c24541798e221c6438d8715137a07241be412387ce1e3a070c59b0f2503063a887590e161d543ad80c306fd01be0e382b7054e0bbc15082cf0a721f5c060813f045a064c0bd401d82f21c5c0bc871b003a05e4091806f01c10656052887707620a7444440e183921c641f480e1066501be06d85df00de1c54388899f0a3228bc00986b6824705e4054870a803b05e438483e9003a048a0bcc1790ef5038607080da803b036c16b8053055a209444982b5074a078400e8349137101be19580a508e6036c1d788b300de096440389f0831b13b447240e181c20b5c2b440a981b606344d480a90ef5063605480db00661dea054c70d015203ac0bc818b0bba23cc0de87750efa1b340da83be8317029420980da82f32804054877f01b6177c2ee80eb039603843c087750ef21b342768043046607a4239877c80df01bc51d40a981521cca037c3530692036c0378258815303ac1f480a902470384388871b0e3a080c276839906e103ae2e580da81531dfc1f480a881c3112c21a89b2815303844b5878101521dd206dc39b02f2036c0c686e7073600e40bc86f301b603ac1cd818d01460d640088957081e25144b4892903c202dc12e8949111604ca075c39b02f2036c051835911d608dc1e086f90866080c16582f7037a150c137811101d60e3c40a819504ba0a8c49582f912d1036e1cd817900721bcc0bc818b07b6036c372839b139a1be409186e88317062c0bc83db0dcd062e0bc818b073600e437940db82f20f6c3738179073600e41f480db0de6062e0bc846b0dca080c2198179076e1bda0bcc18b02f2068c23b828b06e9068e0bc8295031612441ba839b031a00e4397873f0e7a0dbc39d418d875e01540ca4179831612440bc847705160e6c01c834682f30e6c0228491007205e43d183150f5505e60bc839b014608dc24880e1041a011414a8039031a0e7c1cd80390eae1d7427689b501460d6413b827305a6090c05b86af1446124c165418d81c2080c0d1875d06ca1e920bcc49101c208341cd8039052a062c0f1818d0e161c6c38b871d039205e410186a8852b062c1cd835706ea0d64051829486eb0f6c384429588fa103c4a2881512d203b4459829486af12440c5839b00720d5c051834686af0384248818b073600e41ab83478e2e0d1c38e435786b2103c4a2881512d203b414ac911052a0b4c214418b884e0dd206dc0db08ee0d5c1cd8039122224fc13a88f1128a03b40c5829486eb1dfc05983db09220dd224bc03f0d950f6e1cd8039014a01541ed437592d61ccc022837481bb086c06e449193ba0e6a243c9b3090d122e0da8792890f0bf42b2848687370e6c3ba44878fea1e4a240c3330fa911f60518277081e0a8c407446b87d21be21cfc39f0fd10f6e1d788b30ad2250c16983da881f00140018359128a25a440a82d3032a0ebc21481e087b71ea41ed89f3081e0d2418e436f83920dba1b3c04504060dd2091c43302460d9a234c4bb08590d1e219834688bb0a9c43582a088b707243f5439b8dd60fa41cd41a18266068409a4211862e052409981b306d107a6002801314761af419a831282f708440f4817a889f10dc3c04441886a10dc3d2443d8086011c3644431808e1baa214c38b016d0d760e5835c884f11dc450439b87361e021f3c4370f41030e21b875c8023030c13080130022003a17dc03f07cd06560ca881482a30bec0a8418b880a062a1f6c3ed1021109602488bc87ab099440d42f985f20f52209c473065628ec141c34905050e760da836c86ef10dc21a8770815310dc1cc80a8865702941ce832a862b0aac1bb40b58716056a055c341038e0da418a80ab0169102e1ad88cd019a0c944bb44078a3a0c1a0bdc55702f5100e21a877a85070d4c14143f787ee14f21ffc33d067e1caa1fdc0470ee90fe601f86dc87ef121400343f3867a0aea1c2c38509510fae0ee8a3287d311e445043e7812209f40a683e392360c1a1aaca110c4e0d2c1aa82dc80c32074030881687c30cd407b4289851220b21efc55b0b1e154c19e884c87bb028c47443d990121dfa1e8c111019d0f360e4836c878b05d404443c180820114364436583920d921dfc04306d90e6e21b839a877b0b1c13443b783960b2a1cfc2ab0ac50e6e02380708507103c1418258872b0aac4c1439188de22821c6c0470b890e0e15585508037006c26c4233803608ca0f7c01b03dd0dfe00d85ae86fb006c50240e9803603a21bcc01b14190dde00d8a3880f3006c03c4375803628521b8c01b11450dbe00d83dc86db006c42140c78036031a14cc01b05310da600d89a286cf006c44d4365803610c21afc01b0a990d7600d8998868f006c4bf43338036268218dc01b128d0c5e00d8898862b006c42243138036211a188c01b0a110c1e00d8506860b006c286430180361ff217ec01b0b590bde00d87e685eb006c2d142f18036169a177c01b08250b3e00d85728003) (ReplayFast.packedGroup 6 0x172c127407d80721dec2e586eb0fe6275c3bf40358eea097c01a406f838e05f2013c06f0d9a001c19284710ee6009c01e80430082093c3ba87331152098c4aa848907661ddc0d9821d01361c32013c773060e0aac28e855101261de411a814d04d2018c13e885b1182166401282c5066a009c0de817500fa1c32049c2ab08e201fc035886710ba1dfc38684b501ae13dc0ec84aa811f257427983cb13d60e14196407f88e227fa037c06f0d9901f604780d3049101be03787730f021de411a807d07aa1dda03ec27d029a01f4040870d0e66014408c80c100861dd403f82c50ab2024c2b881750a3a14a404240c1829a09a406087dc8493108c066406f87aa1dcc3c0877701021ccc124803d0086093c3ba89d70efe0f7c0f882db00dd0926000807104be275c02a824d0efd082e001800511d102ae1d680aa813b255c04e83a10572092203fc05500fe0ab2037c05500de0ac203fc2b500fd01be1d4806e825301541d7820b07fa04a212fc44f0ee908562d082150e6509762e984bb0a79096635e86eb00f61b32127c6cd007e1baa121c16b026101ce23a8072846f1dfc3bb841d0ef108d63bc86eb0d9a0bec35e423389f613244928442834f069c0b4422d9406109439b4227887a0fe437740a984a202a20efc01d13f5011602281de818b028406240618142018204cc0550131011602284968273028c20541218652048203bc335037a0c1c28e83050a4e02441138267004a008c09c80d307a201da113c1bd007e0c1c28e809100f601e409c8111138a008204fc2c7008e027a074c43701d1080e00e877283e31dec21987808113022439d41ef937a1c42073c1b501cd07a636884350da9056e51589ef02b5078e25d842e83bf0f0437341db867e284a074c2c701d1075e13e87b4839b1b6c21986d4834b09a43bc41a3875e11cc2e889f0832b0ff43d44193807e02441f140f986820d72062c11901f100ae062802a81530e8c34880a88323100c3ba418789ca17aa062c18711ee234416d88b901e2239c062402b8056208a075c2e301d506363ba83930f01062e06a869b060105f619f82ea82f70694420417991b60cc20adc469085d00ae02982db030e00ac48e408988661cfa015c0890056050a055c0a30155025e0518096817702ec0d38862824306d40f740f7865225c2075c3ef076901fe03f819081d3011c0f385550a1d026605283af013102561a2809481c3000412640cb8396089a03dc03f00f5018603080ca81b70ebc190832306f60dac1fa85688197014c1d78119146222ca030c265075e018445940c780aa266c1d98a308173076c0eb8972816b0d1407040ab86b60f2204fc4770a1e15543f0409788ee076c1ad8a4280f7024403d83108103080c0404095839602e2045c2c91105020e020830081030e5c074407f910e20ca032c2c5011e0f12031c27d0575016e2c8889c80b3072c440404f90261df2008c0110ee9006e194801a8023016400881790026113c027802901c6016c02e88c9058a15fc3c0405d84221c3202dc05b0f01013e130804e80b70e4c3bf802d0b2216142e4889c80b300440bc802904c22024130804f01c6004c3bf8059001e0284055870c80b31dfc0e48261009e038c366801300a200c4375404f907a26ec386401180221cca01ac0e300e1006e0da801a8063031c435836c802300443ba402f8012004c04a8173126e019403182c10b2d0046076802900220984404844f03fa00a2008c74f03fa00442d5844e802300443bf877902fa1df2016c56511c500a63bb801d803a0d6406d89c9005200bc0168736805300a400e835901b603dc05a8274805b036c00e80a304be0d6440c802f0052013c1f4817b006a00bc3af4029805e036c00e80a304be0d64130802d005203ac39b80db003a028c12f83e9006200b40178359103203ac3a8803593661e540e48059056d00c6075826101b600741ac80a304be00b40148030805f025c09b8035005e036c00e80a304be0d64130811900a2207407b883703e2077c127823d046a0234042805d05a2027a018c3e908e61f6418f805b077609c40908a2104de0364018808b03bd00d613080db003a0d64051825f012e04dc01780298232014440e80f7106e036401481df047a0212017c0db003a0d6440c80a304be025c1f4844112d60adc3bf402d803a0d6413a82770146036c1308035001e00bc01681430106032a01ac01d06b209d413b80a301b601fc04080cb006a050a04bc179052e0fa406d801d0146097c1ac8819009e025c3b587650ed205ec3b3818b0ec6255c40a82c502b6160c398418b89da0bc411985a5037a20dc3988203031905ee1f4801d01460d6406d84730fb20c7c1f683bb023216c2027c01d06b2036c13b817b12ae2184041804e82f70074051835901b609dc13a894b05be1024495838b01ee15ba0bcc0ed0e9d0076213801c820f14dc18040e380861b32070c1cd017103060ba89888153041c07e409786ee1db4219876e80b3080c240401d81b6016440c8353003a0b84500806f8d62140443240598efe01bc06081c9003a03ac05481e30e2e1c4421a8a0100b21c74276809703160ccc38c40978e3a025c384406f8182072400e80eb0152078c037818b01c2121c070818b088201c402185dd06661b5a070c18b01b60144070406f8392280402c820d01c6)))) (q (q (ReplayFast.packedGroup 6 0x5cc047845b0efd00be5008024805b13841188173057e110c0af846c804b1dcc0088025005e012c4e087810eee00540168393086e00643bc86eb08621dfc163844d08de049414f833b066e08c40b98325064e15f42c081490fd61f6c3eb84c5038606fc4fe813b040209ec0bb856c809700bc00880150f021bac21b801908e60c2402e80e8805f0044012802f0f02005421b8777116a0124041843705ee11743fb81bd113a1c341468732804b01940128781086e012c1c686ea809726ac038402584be1e040328011004a1af400a801910ba1ddc1c988b500921ccc037870d103a028420a802d0efe12d4118816503b2012c256402d867a00b402d404b9482285a012c09300221af40258015026e0a440448779029a09f401280490e66207431489370b8e066c0bd402586221f5c012409388621af43bc83bd0dd5022635e87790e1a16642908866805f099400a85df005d004e348801280cb0f5400c40258622147c13e814d04d223040328024810f07ec0974083867e26dc4334019803201ce077801080bb0d7c4c540198eea004449b823103ea06ec11181730032110c00a840304be11843f5845b037a01cc3bf40198022017449b8231137607d40dd822104321ddc386877d094a00641c7804d014203f202ec05d00d7280412f405d802208c40a489370366017400e830900d61bd43c38047058e079c28783cd062e0cd41c787a7131a0f22035c01100ba26ec035407788ee1dfa035c33303920074184877f0ee6262c04f86ea80bb004400a8137126e08c40b9887503ea06ec110822300ba171c035845b086a110c45684610f4501ae49b81b302e600544dd87eb08b606f417e85330efe04e4386405d809625f2017c02f0fc5010612a8875034100de36780410e6900c600a8242804f05840e7846703c500663be82090e65004e08d825a80231b3400c80270022017401b80810022004c03b8013139a01ac01881c90efd01ae03586f680ef004400e882305ae209449180a7074e0a2416e834f04e100de00989e1006e093c108405d8032009c008803903e2009c00c8011012601c201bc013042e1c3200cc05d0032009c0418773006e2804131801300ee0114411808711a20c6420b4087811201040e6407780260aac2a8856310d201da01bc0270026020449682ab060216442a885630a5e21a401b86cd0e661ddc3bf81dd061a1fb41c781b3036a04d40b1877d124a13dc2b0408380321dcc45a8081930e1b3202ec019045a009c00982ab0aa2158c43480770032017412f877500fb1ddc1f5873280bb006411688b50ee500de36687770e6602043c04019804e004c00c821700aa020c01b827f014a0ebc45985df02520ae4518824b021e065201bc013042e1dcc01b824f00b900de009821710461c340e388670fd6163c0b8816d006e07c416d88d101e209140ba8189027e095c2a7885502c500de0ee89190eed006601380130032089c15585510ac621a401b8077915a1dfa01bc019044e020c3b98311006e01f412f8475046d00de01380130106006411382ab0ac61544434886702ce15ac4e8807711ea05b40d980a1006e0e5406c81ff124a06ec08d825b0016209c3bf4019804e004c2ef80830ee6006404380c100b9021e40e8415018201f64968301062216ec12f81910eee08dc04381dd0efa06d403e408784be064411b84e1011e001a00cc027010627440d9801900ee03041b440778e2207bc03b89be803315ac0b6801302ce23d44e885df0142046449a801903da178c0dd4083804e020c009821706be1c32041c773018222d200cc0510026003c0b3856b13a2217447a8925023e096c10380190476021c4a780eb05c61a2407d407d88fe120a03bc02702ce27441fb807680f701540d140778026059c4e888f5037607e429e4027804e1af202fc341019500fe1278070804f009c01f80390d9a172c127838300f5009e01f8027003a1dd43be80c10a8e1ddc0da830714660da41b683cd0a561ccc38681bd0efe25c405080d306c100fe013803f00be098c03b824f0556158c3be87f503920f6203bc77d0ee61b340da80770e660104081808306d20f34297870d0efe02c4055854680ef1df40da827f0a8e1ddc04d870d0142052a02fc05f049e0aac2b187750efa1dcc36686eb036a1fd40f3836900ee1c3202fc7750efa1dcc36680c1056606d4183856306d20db41e6852b0e1a06f43bf81390a8e1ddc51987330142045201fc02700fa035c0be82630efa1dcc3c086cd049e00fc02081b50e66207438681c70b6e02f42928777016a0c941d780a500bd05f6002877d0ee61e04366824f007e01040da873302961c340e385b7017a14943bb80b5064a0ebc02fc05f0efd052e3be81b500c2151c3bb81150ac614c42c789710616034c1f04115823206b40d7886d037a07fc3bf8837019224d41a8825101bd035e060807c817b071c3fa80d50abe202c3eb8331017a04fc09e83e5045e052c2a581148183038c3ba407d804e01f41558563060e14ac00085910efa1e043fa81b5038e07241ca870d0efe07fc45b88ad00aa02842a38777016221ec186407d804e00042c8877d0f021dd40da83cd0efe22b42a389050eed00d6465842b111614f2013c0270b5600d4013407b8ef604dc37581eb00f61fcc4ca82c50efe23243864035806a01f42a882ab0127) (q (ReplayFast.packedGroup 6 0x1c3c39a86cf0f12044c0e58079020e03e4162833514221e12001c0031222004c029803d04c62024077805b1402269c0a4806507e61b4c0c986f0802f001c399806f000e07c40158263082e0004386896b0f021bac095836700ee1dda009c97500b5001e03780070eea004c077824f005607c2009c27f13020b143b980010e1a1ddc0ee850a800f001c12f8007140206443d6806f005a016c0eb80010e42016c03787df0fa209a415d82c5066a0d143e9847509e624f42d4818708ca074a003c06f000e1dcc02a826300021c340f8841703b61ddc04c847300b60c443ed8263082e11ec02e8569058a09a441d87c2800f098c000827f13020b14404800700261c8c50387bc802700041ff87e0800f098c13f88090002016c3d7871f00b21eca000c001000e1dd2007c9a90065001e003800100d5001e000800700fa097a005c03903e10006007806f000200f4001800703e2002c0b88135036625ac1ca400f8026003c015806e801f004c00080070042028c00782b5057a011400b81e1069625ac155856300221d3c0c28579004e034200bc00f0572001c009802101460ac416c821f06960c741c380b6801f001c009802104560d2c05182ad05b202dc02d801700020084009822b014627e41578473044a0a4c003896b004a10ec086837300ce092c02285790556003c2b18027837a06c2012c2ad00260004010822b014627e41578473044a115422380110e9e009c0a3402180260004003805b002e004407788a50e9e0614005825102e2008415c810b004a110c017845505621fc42bc83b9080a037c08280cf000a05044d3402f8802083423d81b90451009600080110e9e008415c8013001605c40c288a5000e016c00b8439044604d40978005004a0ac416c8127001e050416a8458804b0eac1dc83f108ad00860098001000e0abc01283cf001605c42234013800207c2007c0c901a221f40fb808680032754037800f04c6001c010803900560614009880901de00b4017800b09ca110c22f8045006200043bf80350f621d0407387ae806b16cc02d824d0f6e1eec258827d083d00c637f86fb01c21c12005c181030a095c0e8800a805f0604001803d120204d412b81b309ca086449c8443054a13542298147037a0db2010c02104c6202400380ef0e6602043bf877d0502039c3b985cb0dd50086010802f05460f743bb402f86aa1dda010c06f001e098c017835511260ab415486d30006002402983a7120204c44048911088a111c0a48153017613942368257081a07541b180cd01a61bc401e805b0122101c010402f80de003c00380310006082c157802f114900c60988911088a054c46c402f8756132a009c3ad08f2028c1aa88590642083c16c82cd13ea20e4224400f93ba003c001800700de009c488817100161dec3bb805304c6202401e86eb0e661dfc3bc831b055615dc04587730842013a007c263002601bc013800f025a0512013c1d1005d004e0b8800500de00c40a2814705d2060c13180070166013c39986eb01ce262a005c18505d20512003c00b00de020c0508027006a001c0b9892503aa046c06480d3122a05140a4808e800f01bc041805b002e001c0098153026201fc26e40138142095c0ea811b10fd001e00580070142016c00b8253015213941028443088e0bfc0094035801601bc00380830142016c00b818503022494348825701521394221844708c6004e00980150585004e09a822100260b0a013c25f0017009c003806f0142176407780830766260400580c71286046408e811b006a0b9c04e88a10176110c2f084cd01f900d60c0869104ae1394221845109a9009e050806f000e03bc02d81f1007200ac3b9824f004e1ddc03d856900ba0b140d2402780b600e43b980ef0056093c0708001060e1dfc4bc851d13ae0cd405c805d12e9004e062806880170054050816d02e2004c492400780220154031807300a200f40058083014200042c88007008228043a9876106160cd40c8880900b6005c2308417006a009c1198997019901064098072800f004402a806300b601cc01e80030106028400b81a103660db41ca81bd03fe0104003894103ca03d40644041834201040dd816911e9018e01e800300c606f4018813503660db2031c08902a6000c488805100aa00f404180a100b6005c04981a901920cd407a811d01e6046c49282e9026a088c223844311be118c0a3845302a2135409188ff00c61e2a049c089009a015400180830142016c00b80df05e60e04068811b061d023e02d81e912c20244010851f0821022600189a68107020c0aa806e8107004442b874e80e7030c3a8406f80221d3a032c6d903261bda02dc01100b5017601c80ef022e22940ac85d30a7a07cc1c484bb051e127c166886480530564014405b8e9e012e07686bc805b28dc23a802c806322fc017c1d5124900b651b815908e200a629e81f304b900964b282ae802301cc0084019814a036a008c019002205cc00a845a803300a43ca802504c2209c00c4029802224dc0d9802504c2006440980291376113c3c082150e1900963ba8011002a0064012802d005e13840038173088e0f4c500845b12da1dfc27b8108805f005442e816b006204d40b0819c805b00640088025026e00bc02584e1126e08c40b9802d088606dc0d3404b803211c400a84e1000e) (ReplayFast.packedGroup 5 0x1af4016877e804701e40ba802305d2060c49b8021001a0c2400980ed002e01240598041081a23fc1628258804700341848005026a05bc0098017004203b402480b30082103447f800301c6093c16b87748043004c1c880170026008c01c80bb001a0c241978049016603b402680790292007c35e877d0a8e035401081b50d32106c03540238026274c011800d00ba1df2011c18d00190086006804901aa23b429680f680271dcc01080130e9d0086076800d009200842a9896f0d7a09f400fc779002f28d403740138092071c009813f027a00840a481750092003419f81c7000a00242a9853904d609b412380bf04f20b14088807501a6007c046803b0d69004e3eb8026801b00443bb82030e9e0034009800512221de2009c04b002e06cc009401780920014099814900e5004e02480d50016013c299856501ca02b2006c77704061d3c02480a5000a003400b8133036601ec00986b901aa09f4027802100b6148c29985650aa607040e288ed004602bc05681af109615640a782ed0786084c1a183390ad9004e00b8005026606cc052873d009200141a28495130a004a03dc005122201243a68345092a004c13c80d301aa22c435d4017800a244402480a502ae01ec35d874d0e72005a03dc1570292012405286b900e701cc477400d8eee00344554079800a269a03bc1b300b5012638680a100061ccc024808101de1dd2039c51f004d016607180028003000436387cb02421caa000c0010d8a016439440719386000a00dc1ff01fa03fc080811106f206ac0c540018002006a035c001050901a600083c680cf00042a04065800207f2031c0010665017600084a480b70004150405380020bda027c00105f9013610d80dd0b160d3201fc001007d01064a5888503bd00d646785bf04e900ce49388ff05ca101446b894a806310c437e402f82b2003c0a1815d02b623ca016c0d50682004a013c001059d009600082f4804300041774017868a072c0bc4013839614d2007c0ed012d002e00088b4800701c4000c00b00060a5c0008265003a065c3c540018002003c037800b000610dc3cf87850f3216ac4e9802d0f361e7401981cb13560e72000c00f00160004387801d0e25003e037800b00060a5c3b9825f0322274c00784310025002e0058003000228043bb82990e19002e2278003802e000c00585ab003a274c000805b0e221e543c6879303960d0414340178016000c00e80ef0b96274c12787770027000402d877f00b21c32005c0030016097a003c04d103d000e3ba800700de005c3b9800301de0204000870d03b628043bb400384c62024077803d00a6000c02d80010dda))) (q (q (ReplayFast.packedGroup 4 0x12140d9800906da089c1d7804480030004132800d00261bac07783fb0015003600e80c1007a003403780010e1a03b43c0824f0d7a00ac3bd801b012a1dfa00ec00b0003007400086cf01de0004001801d04ca1b3c3c18013008e1bb200cc17f0306095a000c0010006007401e8043001a1e0a000c00100ae007403887828003007402b8001006e006404c878880330074386848f0396006403184730f0d000600e806f0e1a0aac2b1801f00aa0ebc07686bf01321e240008872803f007415585630e1a08e44398789003711dc45240018002006a003c001000d005e00080b880270004418400d800223a2004c0010641001602880c4800300443a78017001a008400980010046051c0de830900f20124059883f01da0104206823f001202144fb8077126d00060118147037a01dc009800d061203b402480b30042005c020840d000200cc03c8155125600d40028009026a007c246843f055e24dc1c7824f0605007e0118147037a018c3be4001809202cc009800d061203b40108017008224ac01c802d007600041fd80308003008400680ed003e012405980008077001409a80490166004c0108023107e051c120807902aa005c01a848d08761162016c0130072008c0a381bd036606b42b186eb07f60aaa011c0230366012400680ed0042) (ReplayFast.packedGroup 3 0x72c1a08313050e017c060877d13aa1e02002c44b02b205740a18009003205c400081590286057400c8911002a1b3447981bd025e13a40d982190442151c0d680050ac620a4399400991e606f40ac8143047a244400a824f031e0db40cc8008801700040ac877f12e61c34005877d122623cc0de8547036a149435e400b939e209a000c001040500260d9812e800301bc00586eb00020024077803e801303b400640018002003c00483d50051003635e8775058e01a43bc400b84ca004c00580c10005002e13280010026018404080028013000447981d5037a244400a815910c201b40c7802f033e0664239842d025e)) (q (ReplayFast.packedGroup 2 0xc3b9800504fa00443a78025004e019c28e87db0efe09ac4b78335002e1c32001c0110e9e001420c80ed000e1dd407780530fee000c01e824f13920b5c19a88fd11f1001e130805900ca001c39940058ef201bc002877b02b216e44888015007d001600580050d9a00544884005800a1c3448986bd00ae) (ReplayFast.packedGroup 0 0x10eee00443a780ed0d7a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14491 : (runProg 6 (evenMask 217) (s14491,get4 s14491 0) p14491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h34 h50 h51 h57 h67 h74 h82 h85 h89 h98 h115 h117 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u118 (R u113 (R u82 Z2555 82) 113) 118)
  have u54 := (R u118 Z2734 118)
  have u16 := (R (R (R (R Z6453 u21 21) u34 34) u85 85) u98 98)
  have u80 := (R (R (R (R Z6454 u21 21) u34 34) u85 85) u98 98)
  have u64 := (R (R (R (R Z6455 u21 21) u34 34) u85 85) u98 98)
  have u128 := (R (R (R (R Z6456 u21 21) u34 34) u85 85) u98 98)
  have u10 := (R (R (R (R (R Z7228 u21 21) u34 34) u74 74) u85 85) u98 98)
  have u25 := (R (R (R (R (R Z7633 u21 21) u34 34) u85 85) u89 89) u98 98)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s14491 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R u25 Z1473 25),(R (R u48 (R Z2471 u16 16) 48) u64 64),Z4119⟩,⟨Z342,(R Z1840 u34 34),(R (R Z2970 u50 50) u57 57),Z4737⟩,⟨Z671,(R u112 Z2071 112),(R Z3260 u128 128),(R (R Z7133 u34 34) u98 98)⟩,⟨Z1181,(R u112 Z2275 112),Z3666,(R (R (R (R Z7651 u21 21) u34 34) u85 85) u98 98)⟩⟩,⟨⟨(R (R Z162 u2 2) u3 3),(R u96 Z1557 96),(R (R Z2650 u50 50) u51 51),Z4232⟩,⟨(R u65 Z443 65),Z1899,Z3031,Z5176⟩,⟨Z768,Z2134,Z3357,(R (R Z7354 u34 34) u98 98)⟩,⟨(R u96 Z1238 96),Z2330,Z3764,(R (R Z7677 u21 21) u85 85)⟩⟩,⟨⟨(R u1 Z199 1),(R u96 Z1605 96),(R u118 (R (R Z2781 u114 114) u117 117) 118),Z4516⟩,⟨(R (R Z538 u3 3) u9 9),(R u118 Z1970 118),Z3105,(R (R Z6842 u34 34) u98 98)⟩,⟨Z967,Z2205,Z3445,(R (R Z7444 u34 34) u98 98)⟩,⟨(R u25 Z1363 25),(R u48 Z2360 48),Z3855,(R (R Z7755 u34 34) u98 98)⟩⟩,⟨⟨Z291,(R u113 (R u65 Z1701 65) 113),(R u118 Z2867 118),Z4587⟩,⟨Z618,Z2022,(R u118 Z3189 118),(R (R Z6999 u34 34) u98 98)⟩,⟨(R u82 Z1028 82),Z2235,Z3559,(R (R Z7590 u34 34) u98 98)⟩,⟨(R Z1409 u89 89),(R u48 Z2406 48),Z3881,(R Z1409 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1513 u85 85) u89 89),(R u112 Z2477 112),Z4152⟩,⟨(R Z349 u67 67),Z1853,(R Z2994 u114 114),Z4923⟩,⟨(R (R Z718 u74 74) u80 80),Z2083,Z3319,(R (R Z7295 u21 21) u85 85)⟩,⟨Z1194,(R u112 Z2285 112),Z3699,(R (R Z7658 u21 21) u85 85)⟩⟩,⟨⟨Z178,Z1570,Z2673,Z4276⟩,⟨(R u10 Z472 10),(R Z1918 u117 117),(R Z3046 u115 115),Z5521⟩,⟨(R Z775 u80 80),(R u10 Z2146 10),Z3399,(R (R Z7359 u34 34) u98 98)⟩,⟨(R u96 Z1247 96),Z2336,Z3771,(R (R Z7686 u21 21) u85 85)⟩⟩,⟨⟨(R u1 Z212 1),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R u118 (R Z2786 u114 114) 118),Z4527⟩,⟨(R Z559 u67 67),Z1996,Z3132,(R (R Z6889 u21 21) u85 85)⟩,⟨Z989,Z2217,Z3460,(R (R Z7451 u34 34) u98 98)⟩,⟨(R u25 Z1375 25),(R u48 Z2364 48),Z3866,(R (R Z7764 u34 34) u98 98)⟩⟩,⟨⟨Z298,(R (R Z1788 u3 3) u51 51),(R u118 Z2878 118),Z4628⟩,⟨(R Z643 u9 9),(R u48 Z2032 48),(R Z3207 u128 128),(R (R Z7095 u21 21) u85 85)⟩,⟨Z1040,Z2239,Z3613,(R (R Z7595 u34 34) u98 98)⟩,⟨(R u32 Z1424 32),(R u48 Z2410 48),Z3980,(R u32 Z1424 32)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u32 Z1520 32),(R u49 Z2500 49),Z4168⟩,⟨Z354,(R Z1867 u98 98),Z3005,Z4971⟩,⟨Z724,Z2110,Z3323,(R (R Z7335 u21 21) u85 85)⟩,⟨(R Z1200 u85 85),Z2311,Z3706,(R (R Z7663 u21 21) u85 85)⟩⟩,⟨⟨Z185,(R u32 Z1581 32),(R (R Z2678 u114 114) u115 115),Z4396⟩,⟨(R u10 (R (R Z484 u2 2) u9 9) 10),(R Z1923 u117 117),Z3054,Z5751⟩,⟨(R (R u82 (R Z932 u81 81) 82) u114 114),(R (R Z2187 u74 74) u98 98),Z3418,(R (R Z7413 u34 34) u98 98)⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z2340,Z3799,(R (R Z7738 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1648 96),Z2821,Z4539⟩,⟨(R Z564 u67 67),Z2010,(R Z3152 u117 117),(R (R Z6974 u21 21) u85 85)⟩,⟨(R Z1015 u18 18),Z2225,Z3505,(R (R Z7570 u21 21) u85 85)⟩,⟨Z1394,(R u112 Z2378 112),Z3871,Z7797⟩⟩,⟨⟨Z309,(R Z1812 u115 115),(R u113 Z2924 113),Z4671⟩,⟨Z657,(R u48 Z2044 48),(R Z3236 u64 64),(R (R Z7111 u21 21) u85 85)⟩,⟨(R u118 (R u82 Z1139 82) 118),(R u48 Z2247 48),Z3642,Z7629⟩,⟨(R u96 Z1445 96),(R u112 Z2430 112),Z4028,(R u96 Z1445 96)⟩⟩⟩,⟨⟨⟨Z158,(R u96 Z1546 96),Z2628,Z4192⟩,⟨(R Z401 u80 80),Z1885,(R (R Z3021 u51 51) u57 57),Z5038⟩,⟨Z761,Z2128,Z3328,(R (R Z7340 u21 21) u85 85)⟩,⟨(R u96 Z1229 96),Z2315,Z3759,(R (R Z7669 u21 21) u85 85)⟩⟩,⟨⟨(R Z190 u67 67),(R u96 Z1601 96),(R u118 Z2774 118),Z4488⟩,⟨Z522,(R u118 Z1958 118),(R Z3099 u128 128),(R (R Z6783 u34 34) u98 98)⟩,⟨Z941,Z2198,Z3428,(R (R Z7428 u21 21) u85 85)⟩,⟨(R u82 Z1351 82),Z2344,Z3842,(R (R Z7750 u34 34) u98 98)⟩⟩,⟨⟨Z262,Z1659,(R (R Z2835 u115 115) u117 117),Z4551⟩,⟨Z599,Z2017,Z3158,(R (R Z6980 u21 21) u85 85)⟩,⟨(R u82 Z1019 82),Z2230,Z3542,(R (R Z7575 u21 21) u85 85)⟩,⟨Z1405,(R u112 Z2388 112),Z3875,Z1405⟩⟩,⟨⟨(R Z322 u3 3),Z1818,(R u113 Z2936 113),Z4707⟩,⟨Z665,(R u112 Z2061 112),Z3251,(R (R Z7117 u21 21) u85 85)⟩,⟨Z1167,(R u48 Z2260 48),Z3654,(R (R (R (R Z7646 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R u96 Z1452 96),(R u112 Z2434 112),Z4084,(R u96 Z1452 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u25 Z1485 25),(R u112 Z2472 112),Z4123⟩,⟨Z346,Z1850,(R (R Z2971 u50 50) u57 57),Z4743⟩,⟨(R u10 Z676 10),(R u112 Z2073 112),(R Z3261 u128 128),(R (R Z7134 u34 34) u98 98)⟩,⟨Z1191,(R u112 Z2279 112),Z3668,(R (R Z7652 u21 21) u85 85)⟩⟩,⟨⟨(R (R Z163 u2 2) u3 3),(R u96 Z1558 96),(R (R Z2652 u50 50) u51 51),Z4243⟩,⟨(R u65 Z447 65),Z1901,Z3032,Z5248⟩,⟨(R Z772 u80 80),Z2135,Z3359,(R (R Z7355 u34 34) u98 98)⟩,⟨(R u96 Z1242 96),Z2331,Z3765,(R (R Z7683 u21 21) u85 85)⟩⟩,⟨⟨(R u1 Z201 1),(R u96 Z1606 96),(R u118 (R (R Z2782 u114 114) u117 117) 118),Z4519⟩,⟨Z542,(R Z1972 u98 98),Z3108,(R (R Z6844 u34 34) u98 98)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z2207,Z3446,(R (R Z7446 u34 34) u98 98)⟩,⟨(R u25 Z1371 25),(R u48 Z2361 48),Z3856,(R (R Z7757 u34 34) u98 98)⟩⟩,⟨⟨Z294,(R u113 (R u65 Z1704 65) 113),(R u118 Z2869 118),Z4600⟩,⟨Z621,Z2024,Z3190,(R (R Z7000 u34 34) u98 98)⟩,⟨(R u82 Z1029 82),Z2236,Z3560,(R (R Z7591 u34 34) u98 98)⟩,⟨(R Z1410 u89 89),(R u48 Z2407 48),Z3886,(R Z1410 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1514 u85 85) u89 89),(R u112 Z2478 112),Z4156⟩,⟨(R Z351 u67 67),Z1854,(R Z2997 u114 114),Z4927⟩,⟨(R (R Z719 u74 74) u80 80),(R (R Z2107 u9 9) u57 57),Z3320,(R (R Z7320 u21 21) u85 85)⟩,⟨(R Z1195 u85 85),(R u112 Z2286 112),Z3701,(R (R Z7659 u21 21) u85 85)⟩⟩,⟨⟨Z179,Z1572,(R (R Z2675 u114 114) u115 115),Z4288⟩,⟨(R u10 Z475 10),Z1919,(R Z3047 u115 115),Z5662⟩,⟨(R u82 Z920 82),Z2168,Z3412,(R (R Z7360 u34 34) u98 98)⟩,⟨(R u25 Z1255 25),Z2337,Z3773,(R (R Z7687 u21 21) u85 85)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1643 96),Z2787,Z4531⟩,⟨(R Z560 u67 67),Z2004,Z3137,(R (R Z6934 u21 21) u85 85)⟩,⟨Z995,Z2219,Z3465,(R (R Z7452 u34 34) u98 98)⟩,⟨(R u25 Z1376 25),(R u112 Z2375 112),Z3868,(R (R Z7766 u34 34) u98 98)⟩⟩,⟨⟨Z299,(R (R Z1789 u3 3) u51 51),(R u118 Z2879 118),Z4647⟩,⟨(R Z644 u9 9),(R u48 Z2035 48),Z3211,(R (R (R (R Z7108 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R u82 Z1133 82),Z2240,Z3617,(R (R Z7596 u34 34) u98 98)⟩,⟨(R u32 Z1430 32),(R u48 Z2411 48),Z3988,(R u32 Z1430 32)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R u32 Z1522 32),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z4184⟩,⟨(R Z379 u16 16),(R Z1868 u98 98),Z3009,Z4992⟩,⟨Z735,Z2112,Z3325,(R (R Z7336 u21 21) u85 85)⟩,⟨(R u32 Z1206 32),Z2312,Z3719,(R (R Z7664 u21 21) u85 85)⟩⟩,⟨⟨Z186,(R u32 Z1582 32),(R u49 Z2692 49),Z4400⟩,⟨Z512,(R (R Z1945 u34 34) u54 54),Z3055,Z5800⟩,⟨(R (R u82 (R Z933 u81 81) 82) u114 114),(R (R Z2188 u74 74) u98 98),Z3420,(R (R (R (R Z7424 u21 21) u34 34) u85 85) u98 98)⟩,⟨Z1307,Z2341,Z3800,(R (R Z7739 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1649 96),Z2822,Z4543⟩,⟨Z565,Z2014,(R Z3153 u117 117),(R (R Z6975 u21 21) u85 85)⟩,⟨(R u82 Z1016 82),Z2226,Z3506,(R (R Z7571 u21 21) u85 85)⟩,⟨Z1395,(R u112 Z2385 112),Z3872,Z7801⟩⟩,⟨⟨Z310,(R (R Z1814 u67 67) u115 115),(R u113 Z2927 113),Z4672⟩,⟨Z658,(R u48 Z2045 48),Z3248,(R (R Z7114 u21 21) u85 85)⟩,⟨(R u118 (R u82 Z1140 82) 118),(R u48 Z2249 48),Z3644,(R (R (R (R Z7643 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R u96 Z1446 96),(R u112 Z2431 112),Z4047,(R u96 Z1446 96)⟩⟩⟩,⟨⟨⟨Z159,(R u96 Z1547 96),Z2645,Z4211⟩,⟨(R Z403 u80 80),Z1887,(R (R Z3023 u51 51) u57 57),Z5061⟩,⟨Z762,Z2130,Z3339,(R (R Z7341 u21 21) u85 85)⟩,⟨(R u96 Z1232 96),Z2326,Z3760,(R (R Z7670 u21 21) u85 85)⟩⟩,⟨⟨(R Z191 u67 67),(R u96 Z1602 96),(R u118 Z2775 118),Z4492⟩,⟨Z531,Z1959,(R Z3101 u128 128),Z6787⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z2200,Z3430,(R (R Z7430 u21 21) u85 85)⟩,⟨(R (R Z1356 u74 74) u89 89),Z2345,Z3849,(R (R Z7751 u34 34) u98 98)⟩⟩,⟨⟨Z276,(R u49 (R u1 Z1675 1) 49),(R (R Z2836 u115 115) u117 117),Z4564⟩,⟨(R (R Z614 u74 74) u80 80),Z2019,(R (R Z3179 u54 54) u64 64),(R (R Z6981 u21 21) u85 85)⟩,⟨Z1022,Z2231,Z3543,(R (R Z7576 u21 21) u85 85)⟩,⟨Z1406,(R u112 Z2389 112),Z3876,Z1406⟩⟩,⟨⟨(R Z323 u3 3),Z1824,(R Z2942 u89 89),Z4727⟩,⟨Z666,(R u112 Z2064 112),Z3252,(R (R Z7128 u34 34) u98 98)⟩,⟨(R Z1172 u21 21),(R u112 Z2269 112),Z3656,(R (R (R (R Z7648 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R u96 Z1456 96),(R u112 Z2435 112),Z4100,(R u96 Z1456 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1502,(R u112 Z2473 112),Z4124⟩,⟨(R Z347 u67 67),Z1851,Z2988,Z4904⟩,⟨(R Z695 u16 16),(R u112 Z2074 112),(R Z3262 u128 128),(R (R Z7135 u34 34) u98 98)⟩,⟨Z1192,(R u112 Z2280 112),Z3670,(R (R Z7653 u21 21) u85 85)⟩⟩,⟨⟨(R (R Z164 u2 2) u3 3),(R u96 Z1560 96),Z2671,Z4251⟩,⟨(R u65 Z450 65),Z1906,Z3037,Z5250⟩,⟨(R Z773 u80 80),Z2136,Z3384,(R (R Z7356 u34 34) u98 98)⟩,⟨(R u96 Z1244 96),Z2332,Z3767,(R (R Z7684 u21 21) u85 85)⟩⟩,⟨⟨(R u1 Z205 1),(R u96 Z1607 96),(R u118 (R (R Z2783 u114 114) u117 117) 118),Z4520⟩,⟨Z550,Z1977,(R Z3130 u57 57),(R (R Z6845 u34 34) u98 98)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z2209,Z3452,(R (R Z7449 u34 34) u98 98)⟩,⟨(R u25 Z1372 25),(R u48 Z2362 48),Z3857,(R (R Z7758 u34 34) u98 98)⟩⟩,⟨⟨Z296,(R u113 (R u65 Z1705 65) 113),(R u118 Z2870 118),Z4616⟩,⟨Z626,Z2027,(R u118 Z3193 118),(R (R Z7056 u21 21) u85 85)⟩,⟨(R u82 Z1030 82),Z2237,Z3561,(R (R Z7593 u34 34) u98 98)⟩,⟨(R Z1412 u89 89),(R u48 Z2408 48),Z3975,(R Z1412 u89 89)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1517 u85 85) u89 89),(R u112 Z2481 112),Z4160⟩,⟨(R Z352 u67 67),(R Z1865 u98 98),(R Z2998 u114 114),Z4929⟩,⟨(R (R Z720 u74 74) u80 80),(R (R Z2108 u9 9) u57 57),Z3321,(R (R (R (R Z7333 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R Z1197 u85 85),(R u112 Z2287 112),Z3703,(R (R Z7660 u21 21) u85 85)⟩⟩,⟨⟨Z182,(R u32 Z1575 32),(R (R Z2676 u114 114) u115 115),Z4308⟩,⟨(R u10 (R (R Z480 u2 2) u9 9) 10),(R Z1920 u117 117),(R Z3049 u115 115),Z5684⟩,⟨(R u82 Z921 82),(R (R Z2184 u74 74) u98 98),Z3413,(R (R Z7361 u34 34) u98 98)⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z2338,Z3774,(R (R Z7733 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1644 96),Z2789,Z4532⟩,⟨(R Z562 u67 67),Z2006,Z3138,(R (R (R (R Z6972 u21 21) u34 34) u85 85) u98 98)⟩,⟨Z999,Z2223,Z3500,Z7477⟩,⟨Z1380,(R u112 Z2376 112),Z3869,(R (R Z7767 u34 34) u98 98)⟩⟩,⟨⟨Z300,(R (R Z1791 u3 3) u51 51),(R Z2891 u128 128),Z4652⟩,⟨Z648,(R u48 Z2039 48),Z3222,(R (R Z7109 u21 21) u85 85)⟩,⟨(R u118 (R u82 Z1134 82) 118),Z2241,Z3619,Z7608⟩,⟨(R u96 Z1440 96),(R u112 Z2428 112),Z4007,(R u96 Z1440 96)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R u32 Z1523 32),(R u113 Z2518 113),Z4187⟩,⟨Z380,(R Z1870 u98 98),Z3018,Z4994⟩,⟨(R Z748 u16 16),Z2121,Z3326,(R (R Z7337 u21 21) u85 85)⟩,⟨(R u32 Z1209 32),Z2313,Z3756,(R (R Z7665 u21 21) u85 85)⟩⟩,⟨⟨Z187,(R u96 Z1599 96),(R u49 Z2693 49),Z4416⟩,⟨Z518,(R u118 Z1953 118),Z3080,(R (R Z6738 u34 34) u98 98)⟩,⟨(R (R u82 (R Z934 u81 81) 82) u114 114),Z2189,Z3424,(R (R Z7425 u21 21) u85 85)⟩,⟨(R u25 (R u10 Z1317 10) 25),Z2342,Z3823,(R (R Z7742 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1652 96),Z2823,Z4547⟩,⟨(R u10 Z567 10),Z2015,(R Z3155 u117 117),(R (R Z6978 u21 21) u85 85)⟩,⟨(R u82 Z1017 82),Z2228,Z3512,(R (R Z7572 u21 21) u85 85)⟩,⟨Z1403,(R u112 Z2386 112),Z3873,Z7816⟩⟩,⟨⟨Z320,(R (R Z1815 u67 67) u115 115),(R u113 Z2930 113),Z4688⟩,⟨Z659,(R u48 Z2048 48),Z3249,(R (R Z7115 u21 21) u85 85)⟩,⟨Z1148,(R u48 Z2253 48),Z3649,(R (R (R (R Z7644 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R u96 Z1450 96),(R u112 Z2432 112),Z4079,(R u96 Z1450 96)⟩⟩⟩,⟨⟨⟨Z160,(R u96 Z1548 96),Z2648,Z4224⟩,⟨(R Z404 u80 80),Z1891,(R (R Z3025 u51 51) u57 57),Z5158⟩,⟨Z763,Z2131,Z3351,(R (R Z7342 u21 21) u85 85)⟩,⟨(R u96 Z1235 96),Z2328,Z3761,(R (R Z7671 u21 21) u85 85)⟩⟩,⟨⟨Z194,(R u96 Z1603 96),(R u118 Z2776 118),Z4508⟩,⟨(R (R Z533 u3 3) u9 9),(R u118 Z1960 118),(R Z3103 u128 128),(R (R (R (R Z6819 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z2203,Z3432,(R (R Z7432 u21 21) u85 85)⟩,⟨Z1360,Z2348,Z3852,(R (R Z7752 u34 34) u98 98)⟩⟩,⟨⟨Z284,(R u49 (R u1 Z1678 1) 49),(R (R Z2839 u115 115) u117 117),Z4568⟩,⟨(R Z616 u80 80),Z2020,(R Z3181 u64 64),(R (R Z6993 u34 34) u98 98)⟩,⟨Z1024,Z2232,Z3553,(R (R Z7577 u21 21) u85 85)⟩,⟨(R Z1407 u89 89),(R u112 Z2390 112),Z3878,(R Z1407 u89 89)⟩⟩,⟨⟨Z330,Z1828,Z2946,Z4732⟩,⟨Z669,(R u112 Z2067 112),Z3253,(R (R Z7129 u34 34) u98 98)⟩,⟨Z1173,(R u112 Z2273 112),Z3663,(R (R (R (R Z7649 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R u96 Z1458 96),(R u112 Z2436 112),Z4111,(R u96 Z1458 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1508,(R u112 Z2474 112),Z4148⟩,⟨(R Z348 u67 67),Z1852,(R Z2993 u114 114),Z4909⟩,⟨Z707,(R u112 Z2076 112),Z3317,(R (R Z7136 u34 34) u98 98)⟩,⟨Z1193,(R u112 Z2281 112),Z3675,(R (R Z7657 u21 21) u85 85)⟩⟩,⟨⟨(R (R Z165 u2 2) u3 3),(R u96 Z1561 96),Z2672,Z4260⟩,⟨(R (R Z455 u74 74) u89 89),Z1912,Z3038,Z5256⟩,⟨(R Z774 u80 80),(R u10 Z2143 10),Z3385,(R (R Z7358 u34 34) u98 98)⟩,⟨(R u96 Z1245 96),Z2335,Z3769,(R (R Z7685 u21 21) u85 85)⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1608 96),(R u118 (R (R Z2785 u114 114) u117 117) 118),Z4524⟩,⟨Z557,Z1990,(R Z3131 u57 57),(R (R Z6846 u34 34) u98 98)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z2212,Z3456,(R (R Z7450 u34 34) u98 98)⟩,⟨(R u25 Z1374 25),(R u48 Z2363 48),Z3861,(R (R Z7763 u34 34) u98 98)⟩⟩,⟨⟨Z297,Z1770,Z2873,Z4619⟩,⟨Z628,Z2028,(R u118 Z3202 118),(R (R Z7070 u21 21) u85 85)⟩,⟨(R u82 Z1031 82),Z2238,Z3572,(R (R Z7594 u34 34) u98 98)⟩,⟨(R u32 Z1418 32),(R u48 Z2409 48),Z3976,(R u32 Z1418 32)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),(R (R Z1518 u85 85) u89 89),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z4164⟩,⟨Z353,(R Z1866 u98 98),Z2999,Z4935⟩,⟨(R (R Z723 u74 74) u80 80),(R (R Z2109 u9 9) u57 57),Z3322,(R (R Z7334 u21 21) u85 85)⟩,⟨(R Z1198 u85 85),Z2295,Z3704,(R (R Z7661 u21 21) u85 85)⟩⟩,⟨⟨Z183,(R u32 Z1580 32),(R (R Z2677 u114 114) u115 115),Z4379⟩,⟨(R u10 (R (R Z483 u2 2) u9 9) 10),(R Z1922 u117 117),(R Z3051 u115 115),Z5742⟩,⟨(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R Z2186 u74 74) u98 98),Z3417,(R (R Z7411 u21 21) u85 85)⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z2339,Z3794,(R (R Z7734 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z227 65),(R u96 Z1645 96),Z2796,Z4535⟩,⟨(R Z563 u67 67),Z2009,Z3143,(R (R Z6973 u21 21) u85 85)⟩,⟨Z1008,Z2224,Z3503,(R (R (R (R Z7568 u21 21) u34 34) u85 85) u98 98)⟩,⟨Z1385,(R u112 Z2377 112),Z3870,(R (R Z7768 u34 34) u98 98)⟩⟩,⟨⟨Z308,Z1796,(R u113 Z2921 113),Z4668⟩,⟨Z651,(R u48 Z2041 48),(R Z3234 u64 64),(R (R Z7110 u21 21) u85 85)⟩,⟨(R u82 Z1138 82),Z2242,Z3620,Z7611⟩,⟨(R u96 Z1444 96),(R u112 Z2429 112),Z4024,(R u96 Z1444 96)⟩⟩⟩,⟨⟨⟨Z141,(R u32 Z1535 32),(R (R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115) u117 117),Z4188⟩,⟨Z382,Z1871,(R (R Z3020 u51 51) u57 57),Z5000⟩,⟨(R Z749 u16 16),Z2125,Z3327,(R (R Z7339 u21 21) u85 85)⟩,⟨(R u32 Z1218 32),Z2314,Z3758,(R (R Z7666 u21 21) u85 85)⟩⟩,⟨⟨(R Z188 u67 67),(R u96 Z1600 96),(R u49 Z2698 49),Z4467⟩,⟨Z519,Z1954,Z3092,(R (R Z6767 u21 21) u85 85)⟩,⟨Z936,Z2191,Z3427,(R (R Z7426 u21 21) u85 85)⟩,⟨(R u82 Z1348 82),Z2343,Z3830,(R (R Z7748 u34 34) u98 98)⟩⟩,⟨⟨Z247,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z2834 u115 115) u117 117),Z4548⟩,⟨(R Z590 u16 16),Z2016,(R Z3156 u117 117),(R (R Z6979 u21 21) u85 85)⟩,⟨(R u82 Z1018 82),Z2229,Z3540,(R (R Z7574 u21 21) u85 85)⟩,⟨Z1404,(R u112 Z2387 112),Z3874,Z1404⟩⟩,⟨⟨(R Z321 u3 3),(R (R Z1817 u67 67) u115 115),(R u113 Z2933 113),Z4692⟩,⟨Z660,(R u112 Z2058 112),Z3250,(R (R Z7116 u21 21) u85 85)⟩,⟨Z1154,(R u48 Z2259 48),Z3651,(R (R (R (R Z7645 u21 21) u34 34) u85 85) u98 98)⟩,⟨(R u96 Z1451 96),(R u112 Z2433 112),Z4080,(R u96 Z1451 96)⟩⟩⟩,⟨⟨⟨Z161,(R u96 Z1556 96),(R (R Z2649 u50 50) u51 51),Z4228⟩,⟨(R Z405 u80 80),Z1897,Z3026,Z5163⟩,⟨Z764,Z2133,Z3352,(R (R Z7353 u34 34) u98 98)⟩,⟨(R u96 Z1236 96),Z2329,Z3763,(R (R Z7672 u21 21) u85 85)⟩⟩,⟨⟨(R u1 Z195 1),(R u96 Z1604 96),(R u118 Z2780 118),Z4515⟩,⟨(R (R Z536 u3 3) u9 9),(R u118 Z1966 118),(R Z3104 u128 128),(R (R Z6820 u21 21) u85 85)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z2204,Z3434,(R (R Z7433 u21 21) u85 85)⟩,⟨(R u25 Z1362 25),(R u48 Z2359 48),Z3854,(R (R Z7753 u34 34) u98 98)⟩⟩,⟨⟨Z286,(R u49 (R u1 Z1679 1) 49),Z2840,Z4584⟩,⟨(R (R Z617 u74 74) u80 80),Z2021,(R (R Z3182 u54 54) u64 64),(R (R Z6994 u34 34) u98 98)⟩,⟨(R u82 Z1027 82),Z2233,Z3555,(R (R Z7589 u34 34) u98 98)⟩,⟨(R Z1408 u89 89),Z2401,Z3880,(R Z1408 u89 89)⟩⟩,⟨⟨Z341,(R Z1839 u34 34),Z2965,Z4734⟩,⟨Z670,(R u112 Z2070 112),(R Z3258 u128 128),(R (R Z7130 u34 34) u98 98)⟩,⟨Z1180,(R u112 Z2274 112),Z3665,(R (R (R (R Z7650 u21 21) u34 34) u85 85) u98 98)⟩,⟨Z1466,(R u112 Z2437 112),Z4116,Z1466⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14491 ok14491)
